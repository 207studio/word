use super::*;

struct Reverse(usize);

impl UnitScheduler for Reverse {
    fn map<T: Send>(&self, weights: &[usize], run: impl Fn(usize) -> T + Sync) -> Vec<T> {
        assert_eq!(weights.len(), self.0);
        assert!(weights.iter().all(|&weight| weight > 0));
        (0..weights.len()).rev().map(run).collect()
    }
}

fn counts(report: &VerifyReport) -> [usize; 3] {
    [
        report.proven_obligations,
        report.eliminated_bounds_checks,
        report.eliminated_div_checks,
    ]
}

fn same_semantics(left: &VerifyReport, right: &VerifyReport) {
    assert_eq!(left.total_functions, right.total_functions);
    assert_eq!(left.proof_hashes, right.proof_hashes);
    assert_eq!(counts(left), counts(right));
    let diagnostics = |r: &VerifyReport| {
        r.diagnostics
            .iter()
            .map(Diagnostic::to_json)
            .collect::<Vec<_>>()
    };
    assert_eq!(diagnostics(left), diagnostics(right));
}

fn changed(old: &VerifyReport, new: &VerifyReport) -> Vec<String> {
    old.proof_hashes
        .iter()
        .filter(|(key, val)| new.proof_hashes.get(*key) != Some(*val))
        .map(|(key, _)| key.clone())
        .collect()
}

#[test]
fn leaf_reuse_and_failure_preserve_cold_results() {
    let dir = unique_tmp_dir("leaf_v3");
    let run = |value: i32, contract: &str| {
        let source = format!(
            "fn a() -> i64 {contract} {{ ret {value} }}
             fn b() -> i64 ens ret > 0 {{ ret a() }}
             fn c(i: i64) -> i64 req i >= 0 && i < 2 {{ let xs: [i64; 2] = [8, 6]; ret xs[i] / 2 }}"
        );
        let p = parse(&source);
        let mut cache = ProofCache::load(dir.to_str().unwrap());
        let result = Verifier::new(&p).verify_scheduled(Some(&mut cache), &Reverse(3));
        same_semantics(&result, &Verifier::new(&p).verify_uncached());
        result
    };
    let cold = run(1, "ens ret > 0");
    assert!(cold.diagnostics.is_empty(), "{:?}", cold.diagnostics);
    assert!(counts(&cold).iter().all(|n| *n > 0), "{:?}", counts(&cold));
    assert_eq!(cold.cached_hits, 0);
    assert!(cold.fresh_queries > 0);
    let warm = run(1, "ens ret > 0");
    assert_eq!((warm.cached_hits, warm.fresh_queries), (3, 0));
    let body = run(2, "ens ret > 0");
    assert_eq!(changed(&warm, &body), ["a"]);
    assert_eq!(body.cached_hits, 2);
    let leaf = Verifier::new(&parse("fn a() -> i64 ens ret > 0 { ret 2 }")).verify_uncached();
    assert_eq!(body.fresh_queries, leaf.fresh_queries);
    let contract = run(2, "ens ret >= 1");
    assert_eq!(changed(&body, &contract), ["a", "b"]);
    assert_eq!(contract.cached_hits, 1);
    for expected_hits in [1, 2] {
        let failed = run(0, "ens ret > 0");
        assert_eq!(failed.cached_hits, 2);
        assert!(!failed.diagnostics.is_empty());
        assert!(failed.diagnostics.iter().all(|d| d.function == "a"));
        let removed = run(0, "");
        assert_eq!(removed.cached_hits, expected_hits);
        assert!(removed.fresh_queries > 0);
        assert!(removed.diagnostics.iter().any(|d| d.function == "b"));
    }
    let inferred = run(2, "");
    assert!(
        inferred.diagnostics.is_empty(),
        "{:?}",
        inferred.diagnostics
    );
    assert_eq!(inferred.cached_hits, 1);
    let reverted = run(1, "ens ret > 0");
    assert_eq!(reverted.cached_hits, 3);
    same_semantics(&reverted, &cold);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn recursive_members_are_one_scheduled_and_validated_group() {
    let dir = unique_tmp_dir("cycles_v3");
    let cache = CrateProofCache::new(&dir, "app");
    let run = |value: i32| {
        let p = parse(&format!(
            "fn left(n:i64) -> i64 req n >= 0 dec n {{ if n > 0 {{ ret right(n-1) }} ret {value} }}
             fn right(n:i64) -> i64 req n >= 0 dec n {{ if n > 0 {{ ret left(n-1) }} ret 1 }}
             fn other() -> i64 {{ ret left(3) }}"
        ));
        let result = Verifier::new(&p).verify_crate_scheduled(&cache, true, &Reverse(2));
        assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
        same_semantics(
            &result,
            &Verifier::new(&p).verify_program_with_crate_cache(&cache, false),
        );
        result
    };
    let cold = run(0);
    assert_eq!(cold.cached_hits, 0);
    assert_eq!(run(0).cached_hits, 3);
    let edit = run(2);
    assert_eq!(changed(&cold, &edit), ["left", "right"]);
    assert_eq!(edit.cached_hits, 1);
    let path = dir
        .join(word_hash::DOMAIN_PROOF)
        .join(format!("{}.v3", edit.proof_hashes["right"]));
    fs::write(path, b"short").unwrap();
    assert_eq!(run(2).cached_hits, 1);
    assert_eq!(run(2).cached_hits, 3);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn only_caller_visible_memory_mutations_invalidate_cached_callers() {
    for (callee, caller, original, mutation, visible) in [
        (
            "fn a(x: [i64; 2]) { }",
            "fn b() -> i64 ens ret == 1 { let xs: [i64; 2] = [1, 2]; a(xs); ret xs[0] }",
            "",
            "x[0] = 9",
            false,
        ),
        (
            "fn a(p: i64) eff { mem, raw_mem } { }",
            "fn b(p: i64) eff { mem, raw_mem } { a(p); mem.free(p, 8) }",
            "",
            "mem.free(p, 8)",
            true,
        ),
        (
            "fn a(x: Slice<u8>) -> Slice<u8> { }",
            "fn b(x: Slice<u8>) eff { mem } { let y = a(x); if y.len > 0 { y[0] = 1 } }",
            "ret x",
            r#"ret slice.from_str("x")"#,
            true,
        ),
    ] {
        let dir = unique_tmp_dir("memory_v3");
        let mut cache = ProofCache::load(dir.to_str().unwrap());
        let mut run = |body: &str| {
            let p = parse(&format!(
                "{} {caller} fn c() {{}}",
                callee.replace("{ }", &format!("{{ {body} }}"))
            ));
            let result = Verifier::new(&p).verify_program(&mut cache, true);
            same_semantics(&result, &Verifier::new(&p).verify_uncached());
            result
        };
        let cold = run(original);
        assert!(cold.diagnostics.is_empty(), "{:?}", cold.diagnostics);
        assert_eq!(run(original).cached_hits, 3);
        let edited = run(mutation);
        if visible {
            assert_eq!(changed(&cold, &edited), ["a", "b"]);
            assert_eq!(edited.cached_hits, 1);
            assert!(
                edited.diagnostics.iter().any(|d| d.function == "b"),
                "{mutation}"
            );
        } else {
            assert_eq!(changed(&cold, &edited), ["a"]);
            assert_eq!(edited.cached_hits, 2);
            assert!(edited.diagnostics.is_empty(), "{mutation}");
        }
        fs::remove_dir_all(dir).unwrap();
    }
}

#[test]
fn alpha_renaming_and_reordering_keep_keys_and_queries_stable() {
    let dir = unique_tmp_dir("lexical_v3");
    let mut cache = ProofCache::load(dir.to_str().unwrap());
    let mut run = |src: &str| {
        let result = Verifier::new(&parse(src)).verify_program(&mut cache, true);
        assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
        result
    };
    let first = run("fn a(n:i64) -> i64 req n > 0 { let t = n; ret t } fn b() -> i64 { ret a(1) }");
    let second =
        run("\n\n fn b() -> i64 { ret a(1) }\n fn a(x:i64) -> i64 req x > 0 { let y = x; ret y }");
    same_semantics(&first, &second);
    assert_eq!((second.cached_hits, second.fresh_queries), (2, 0));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn cache_bypass_and_corruption_are_misses() {
    let dir = unique_tmp_dir("integrity_v3");
    let p = parse("fn f() -> i64 ens ret == 1 { ret 1 }");
    let cold = Verifier::new(&p).verify_uncached();
    let digest = &cold.proof_hashes["f"];
    let path = dir
        .join(word_hash::DOMAIN_PROOF)
        .join(format!("{digest}.v3"));
    fs::write(dir.join("proofs.db"), digest).unwrap();
    let mut cache = ProofCache::load(dir.to_str().unwrap());
    cache.mark_verified(digest.clone());
    cache.save().unwrap();
    let mut run = |enabled| Verifier::new(&p).verify_program(&mut cache, enabled);
    assert_eq!(run(true).cached_hits, 0);
    assert_eq!(run(true).cached_hits, 1);
    let mut bytes = fs::read(&path).unwrap();
    let mid = bytes.len() / 2;
    bytes[mid] ^= 1;
    fs::write(&path, &bytes).unwrap();
    let bypass = run(false);
    assert_eq!(bypass.cached_hits, 0);
    assert_eq!(fs::read(&path).unwrap(), bytes);
    let repaired = run(true);
    assert_eq!(repaired.cached_hits, 0);
    assert_eq!(run(true).cached_hits, 1);
    same_semantics(&cold, &repaired);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn changed_model_constant_default_and_shadowing_recheck_only_readers() {
    for (before, old, new) in [
        (
            "opaque struct V { x: i64, y: i64 } model value: i64 = x
          fn b(view v: V) -> i64 ens ret == v.value { ret v.x }",
            "= x",
            "= y",
        ),
        (
            "const N: i64 = 3; struct S { v: i64 = N }
          fn b() -> i64 ens ret == 3 { let s = S { }; ret s.v }",
            "N: i64 = 3",
            "N: i64 = 4",
        ),
        (
            "struct S { v: i64 = 3 } fn b() -> i64 ens ret == 3 { let s = S { }; ret s.v }",
            "= 3 } fn",
            "= 4 } fn",
        ),
        (
            "fn b() -> i64 { ret min(5, 3) }",
            "fn b",
            "fn min(x:i64, y:i64) -> i64 req x < y { ret x } fn b",
        ),
        (
            "fn b(x:i64{0..4}) -> i64 ens ret < 4 { ret x }",
            "0..4",
            "0..=4",
        ),
    ] {
        let dir = unique_tmp_dir("reads_v3");
        let mut cache = ProofCache::load(dir.to_str().unwrap());
        let mut run = |src: &str| {
            let p = parse(&format!("{src} fn c() {{}}"));
            let report = Verifier::new(&p).verify_program(&mut cache, true);
            same_semantics(&report, &Verifier::new(&p).verify_uncached());
            report
        };
        let cold = run(before);
        assert!(
            cold.diagnostics.is_empty(),
            "{before}: {:?}",
            cold.diagnostics
        );
        assert_eq!(run(before).cached_hits, 2);
        let after = run(&before.replace(old, new));
        assert_eq!(changed(&cold, &after), ["b"], "{before}");
        assert_eq!(after.cached_hits, 1);
        assert!(
            after.diagnostics.iter().any(|d| d.function == "b"),
            "{before}"
        );
        fs::remove_dir_all(dir).unwrap();
    }
}

#[test]
fn new_impl_candidate_invalidates_bound_even_without_a_dispatch() {
    let dir = unique_tmp_dir("impl_v3");
    let mut cache = ProofCache::load(dir.to_str().unwrap());
    let mut run = |extra: &str| {
        let p = parse(&format!(
            "pub iface Tag {{ fn tag(view self) -> i64; }}
             pub fn use_tag<T: Tag>(view x:T) -> i64 {{ ret 1 }}
             pub fn independent<T: Copy>(x:T) -> i64 {{ ret 1 }} {extra}"
        ));
        let (names, report) = Verifier::new(&p).verify_modular_generics(&mut cache, true);
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        assert_eq!(names, ["use_tag", "independent"]);
        same_semantics(
            &report,
            &Verifier::new(&p).verify_modular_generics_uncached().1,
        );
        report
    };
    let before = run("");
    assert_eq!(run("").cached_hits, 2);
    let after = run("impl Tag for i64 { fn tag(view self) -> i64 { ret 0 } }");
    assert_eq!(changed(&before, &after), ["use_tag"]);
    assert_eq!(after.cached_hits, 1);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn changes_to_implicit_drop_effects_are_observable() {
    let dir = unique_tmp_dir("drop_v3");
    let mut cache = ProofCache::load(dir.to_str().unwrap());
    let mut run = |drop: &str| {
        let p = parse(&format!(
            "struct V {{ x:i64 }} drop V(self) {drop} fn b(own v: V) {{}} fn c() {{}}"
        ));
        let result = Verifier::new(&p).verify_program(&mut cache, true);
        same_semantics(&result, &Verifier::new(&p).verify_uncached());
        result
    };
    let before = run("{}");
    assert!(before.diagnostics.is_empty(), "{:?}", before.diagnostics);
    assert_eq!(run("{}").cached_hits, 3);
    let after = run("eff { io } { io.println(self.x) }");
    assert_eq!(changed(&before, &after), ["b", "drop$V"]);
    assert_eq!(after.cached_hits, 1);
    assert!(after.diagnostics.iter().any(|d| d.function == "b"));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn target_source_seal_and_exact_target_are_distinct_proof_inputs() {
    let dir = unique_tmp_dir("policy_v3");
    let cache = CrateProofCache::new(&dir, "app");
    let p = parse("fn f() -> i64 { ret 1 }");
    let run = |target: &str, selection: &str, sealed| {
        let mut policy = CrateCapPolicy::for_crate("app", BTreeSet::new());
        if sealed {
            policy
                .sealed
                .insert("app".into(), BTreeSet::from(["io".into()]));
        }
        let mut verifier = Verifier::new_for_target(&p, target)
            .with_cap_policy(policy)
            .with_dep_abi_hashes(BTreeMap::from([(
                "target-source:app".into(),
                selection.into(),
            )]));
        let first = verifier.verify_program_with_crate_cache(&cache, true);
        assert!(first.diagnostics.is_empty(), "{:?}", first.diagnostics);
        assert_eq!(first.cached_hits, 0);
        assert_eq!(
            verifier
                .verify_program_with_crate_cache(&cache, true)
                .cached_hits,
            1
        );
    };
    run("linux-x64", "one", false);
    run("linux-x64", "one", true);
    run("linux-x64", "two", false);
    run("macos-arm64", "one", false);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn synthesized_loops_reuse_accepted_checks_without_discovery_queries() {
    let dir = unique_tmp_dir("synthesis_v3");
    let mut cache = ProofCache::load(dir.to_str().unwrap());
    let p = parse("fn f(n:i64) -> i64 req n >= 0 { let i = 0; while i < n { i = i + 1 } ret i }");
    let cold = Verifier::new(&p).verify_program(&mut cache, true);
    assert!(cold.diagnostics.is_empty(), "{:?}", cold.diagnostics);
    assert!(cold.fresh_queries > 0);
    let warm = Verifier::new(&p).verify_program(&mut cache, true);
    assert_eq!((warm.cached_hits, warm.fresh_queries), (1, 0));
    same_semantics(&cold, &warm);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn dependency_abi_changes_recheck_consumers_without_flushing_local_units() {
    let dir = unique_tmp_dir("dep_v3");
    let cache = CrateProofCache::new(&dir, "app");
    let mut p = parse_with_file(
        "pub fn positive() -> i64 ens ret > 0 { ret 1 }
         fn b() -> i64 ens ret > 0 { ret lib::positive() }
         fn c() -> i64 { ret 7 }",
        1,
        "app",
    );
    p.functions[0].body.clear();
    p.functions[0].crate_name = "lib".into();
    let run = |abi: &str| {
        let mut verifier =
            Verifier::new(&p).with_dep_abi_hashes(BTreeMap::from([("lib".into(), abi.into())]));
        let result = verifier.verify_crate_scheduled(&cache, true, &Reverse(2));
        assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
        same_semantics(
            &result,
            &verifier.verify_program_with_crate_cache(&cache, false),
        );
        result
    };
    let before = run("v1");
    assert_eq!(run("v1").cached_hits, 2);
    let after = run("v2");
    assert_eq!(after.cached_hits, 1);
    assert_ne!(before.proof_hashes["b"], after.proof_hashes["b"]);
    assert_eq!(before.proof_hashes["c"], after.proof_hashes["c"]);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn projection_parameter_shadowing_is_distinct_from_alpha_renaming() {
    let dir = unique_tmp_dir("projection_shadow_v3");
    let mut cache = ProofCache::load(dir.to_str().unwrap());
    let mut run = |name: &str| {
        let source = format!(
            "struct P {{ x: i64 }}
             fn p(view s: P, flag: bool) -> view i64 {{ let {name} = false; ret s.x }}
             fn other() -> i64 {{ ret 7 }}"
        );
        let program = parse(&source);
        let actual = Verifier::new(&program).verify_program(&mut cache, true);
        same_semantics(&actual, &Verifier::new(&program).verify_uncached());
        actual
    };
    let first = run("t");
    assert!(first.diagnostics.is_empty());
    assert_eq!(run("another").cached_hits, 2);
    let shadow = run("flag");
    assert_eq!(changed(&first, &shadow), ["p"]);
    assert_eq!(shadow.cached_hits, 1);
    assert!(shadow
        .diagnostics
        .iter()
        .any(|d| d.code == "E_STACK_ESCAPE"));
    assert_eq!(run("t").cached_hits, 2);
    fs::remove_dir_all(dir).unwrap();
}
