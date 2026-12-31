use std::io::IsTerminal;
use std::path::Path;
use std::process::{self, Command};

use word_ir_interp::{interpret_entry_with_hosts, HostRegistry, InterpVal};

use crate::json::{
    diagnostics_json, emit_error, emit_human_diag, emit_pkg_error, wants_agent_format,
};
use crate::link::{
    host_target, link_object_with_flags, linked_target_program, take_link_flags, take_std_flag,
    LinkError, TempDir, LINK_HINT,
};
use crate::load;
use crate::pipeline::CheckedUnit;
use crate::ws::{compile_module_bytes, default_jobs, lower_unit, verify_workspace_crates};

pub const DEFAULT_STEP_LIMIT: u64 = 500_000_000;

fn fail(agent_fmt: bool, code: &str, message: &str, hint: Option<&str>, exit: i32) -> ! {
    emit_error(agent_fmt, code, None, None, None, None, None, message, hint);
    process::exit(exit);
}

pub fn exit_code_of(status: process::ExitStatus) -> i32 {
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        if let Some(signal) = status.signal() {
            return 128 + signal;
        }
    }
    status.code().unwrap_or(1)
}

fn set_process_stdout(hosts: &mut HostRegistry) {
    let stdout = std::io::stdout();
    let line_buffered = stdout.is_terminal();
    #[cfg(unix)]
    let descriptor = std::os::fd::AsFd::as_fd(&stdout);
    #[cfg(windows)]
    let descriptor = std::os::windows::io::AsHandle::as_handle(&stdout);
    #[cfg(any(unix, windows))]
    if let Ok(owned) = descriptor.try_clone_to_owned() {
        hosts.set_stdout(std::fs::File::from(owned), line_buffered);
        return;
    }
    hosts.set_stdout(stdout, line_buffered);
}

pub fn interpret(
    unit: &CheckedUnit,
    steps: u64,
    call_depth: Option<usize>,
    leak_check: bool,
    agent_fmt: bool,
) -> ! {
    let module = match unit.to_ir(
        word_ir_lower::LowerOptions {
            keep_pub_exports: false,
        },
        word_ir_lower::OptLevel::Release,
    ) {
        Ok(m) => m,
        Err(e) => fail(agent_fmt, "E_CODEGEN", &e, None, 4),
    };
    let mut hosts = HostRegistry::new();
    hosts.set_step_limit(steps);
    if let Some(depth) = call_depth {
        hosts.set_call_depth(depth);
    }
    hosts.set_stdin(std::io::stdin());
    set_process_stdout(&mut hosts);
    if let Ok(cwd) = std::env::current_dir() {
        hosts.set_cwd(cwd.as_os_str().as_encoded_bytes());
    }
    for (key, value) in std::env::vars_os() {
        hosts.set_env(key.as_encoded_bytes(), value.as_encoded_bytes());
    }
    let result = match interpret_entry_with_hosts(&module, &hosts) {
        Ok(r) => r,
        Err(e) if e.starts_with("interpreter: stdout:") => fail(agent_fmt, "E_IO", &e, None, 4),
        Err(e) => fail(agent_fmt, "E_INTERP", &e, None, 4),
    };
    let code = match result.ret {
        InterpVal::Scalar(v) => (v & 255) as i32,
        InterpVal::Unit => 0,
        other => fail(
            agent_fmt,
            "E_INTERP",
            &format!("`main` returned a non-scalar value: {:?}", other),
            None,
            4,
        ),
    };
    if leak_check {
        eprintln!("live_heap_blocks={}", result.live_heap_blocks);
        if result.live_heap_blocks > 0 {
            process::exit(97);
        }
    }
    process::exit(code);
}

pub fn cmd_ws_run(args: &[String]) {
    let mut proof = word_verify::ProofOptions::default();
    let split = args.iter().position(|a| a == "--").unwrap_or(args.len());
    let (own, rest) = args.split_at(split);
    let program_args = rest.get(1..).unwrap_or_default();
    let agent_fmt = wants_agent_format(own, false);
    let (own, std_dir) = take_std_flag(own);
    let (own, cli_link_flags) = take_link_flags(&own);

    let mut dir: Option<&str> = None;
    let mut crate_filter: Option<&str> = None;
    let mut use_cache = true;
    let mut jobs = default_jobs();
    let mut iter = own.iter().map(String::as_str);
    const USAGE: &str = "usage: wordc ws run [dir] --crate=<bin> [-- args]";
    while let Some(arg) = iter.next() {
        if let Some(c) = arg.strip_prefix("--crate=") {
            crate_filter = Some(c);
        } else if arg == "--crate" {
            match iter.next() {
                Some(c) => crate_filter = Some(c),
                None => fail(
                    agent_fmt,
                    "E_CLI_USAGE",
                    "missing value for `--crate`",
                    Some(USAGE),
                    2,
                ),
            }
        } else if let Some(j) = arg.strip_prefix("--jobs=") {
            jobs = crate::ws::parse_jobs(j, agent_fmt);
        } else if arg == "--jobs" {
            jobs = crate::ws::parse_jobs(iter.next().unwrap_or_default(), agent_fmt);
        } else if arg == "--no-cache" || crate::trust::proof_flag(arg, &mut proof) {
            use_cache &= arg != "--no-cache";
        } else if arg == "--format=agent" || arg == "--json" || arg == "--format=human" {
        } else if arg.starts_with('-') || dir.is_some() {
            fail(
                agent_fmt,
                "E_CLI_USAGE",
                &format!("unexpected argument '{}' for `ws run`", arg),
                Some(USAGE),
                2,
            );
        } else {
            dir = Some(arg);
        }
    }

    let Some(target) = host_target() else {
        fail(
            agent_fmt,
            "E_TARGET_UNSUPPORTED",
            "`ws run` is not supported on this host",
            None,
            2,
        );
    };
    let dir = Path::new(dir.unwrap_or("."));
    let load::LoadedWorkspace { mut ws, std_used } =
        match load::workspace(dir, target, std_dir.as_deref()) {
            Ok(l) => l,
            Err(e) => {
                emit_pkg_error(&e, agent_fmt);
                process::exit(2);
            }
        };

    let bins: Vec<&str> = ws
        .graph
        .crates
        .values()
        .filter(|s| s.kind == word_pkg::manifest::CrateKind::Bin)
        .map(|s| s.name.as_str())
        .collect();
    let bin = match crate_filter {
        Some(name) => match ws.graph.resolve_crate_name(name) {
            Some(c) if bins.contains(&c) => c.to_string(),
            _ => fail(
                agent_fmt,
                "E_UNKNOWN_CRATE",
                &format!("'{}' is not a `bin` crate of this workspace", name),
                Some(USAGE),
                2,
            ),
        },
        None if bins.len() == 1 => bins[0].to_string(),
        None => fail(
            agent_fmt,
            "E_CLI_USAGE",
            "`ws run` needs `--crate=<bin>`",
            Some(USAGE),
            2,
        ),
    };

    let closure = match ws.graph.transitive_closure(&bin) {
        Ok(c) => c,
        Err(e) => {
            emit_pkg_error(&e.into(), agent_fmt);
            process::exit(2);
        }
    };
    if let Some(dep) = closure
        .iter()
        .find(|c| !ws.graph.crate_supports_target(c, target))
    {
        fail(
            agent_fmt,
            "E_TARGET_UNSUPPORTED",
            &format!(
                "crate '{}' does not support the host target '{}'",
                dep, target
            ),
            None,
            2,
        );
    }
    crate::ws::prepare_verification(&mut ws);
    let (layers, proof) =
        crate::ws::ProofLayers::prepare(&mut ws, &closure, use_cache, std_used.as_deref(), &proof);
    let scheduler = crate::scheduler::Scheduler::new(jobs).with_proof(&proof);
    let summary = verify_workspace_crates(&ws, &closure, target, &scheduler, &layers);
    if !summary.is_ok() {
        let diags = summary.results.iter().flat_map(|r| &r.diagnostics);
        if agent_fmt {
            let json: Vec<String> = diagnostics_json(diags);
            println!(
                "{{{}\"ok\": false, \"status\": \"rejected\", \"diagnostics\": [{}], {}}}",
                crate::trust::solver_stats_field(&proof),
                json.join(", "),
                summary.rejection_fields(&ws, std_used.as_deref(), &proof),
            );
        } else {
            diags.for_each(emit_human_diag);
        }
        process::exit(summary.failure_exit_code());
    }

    crate::ws::release_verification(&mut ws);
    let unit = match linked_target_program(
        &ws,
        &bin,
        target,
        crate::pipeline::ArtifactKind::Executable,
        &scheduler,
        &layers,
    ) {
        Ok((p, _)) => p,
        Err(LinkError::Pkg(e)) => {
            emit_pkg_error(&e, agent_fmt);
            process::exit(2);
        }
        Err(LinkError::Rejected(diagnostics)) => {
            crate::link::reject_link(&diagnostics, agent_fmt, &proof)
        }
    };
    let link_flags = cli_link_flags.for_binary(&ws, &bin);
    let (module, _) = match lower_unit(&unit, word_ir_lower::OptLevel::Release) {
        Ok(m) => m,
        Err(e) => fail(agent_fmt, "E_CODEGEN", &e, None, 4),
    };
    let link_native = target == "macos-arm64"
        || (target == "linux-x64" && (!module.externs.is_empty() || !link_flags.is_empty()));
    let bytes = match if link_native && target == "linux-x64" {
        word_codegen::x64::CodegenX64::compile_ir_to_elf_object_bytes(&module)
    } else {
        compile_module_bytes(&unit, &module)
    } {
        Ok(b) => b,
        Err(e) => fail(agent_fmt, "E_CODEGEN", &e, None, 4),
    };
    let temp = match TempDir::create() {
        Ok(d) => d,
        Err(e) => fail(agent_fmt, "E_IO", &e, None, 4),
    };
    let file_name = match target {
        "macos-arm64" => "prog.o",
        "linux-x64" if link_native => "prog.o",
        "windows-x64" => "prog.exe",
        _ => "prog",
    };
    let written = temp.write_executable(file_name, &bytes);
    let mut exe = match written {
        Ok(p) => p,
        Err(e) => fail(agent_fmt, "E_IO", &e, None, 4),
    };
    if link_native {
        let linked = temp.path.join("prog");
        if let Err(e) = link_object_with_flags(&exe, &linked, &link_flags) {
            drop(temp);
            fail(agent_fmt, "E_LINK", &e, Some(LINK_HINT), 4);
        }
        exe = linked;
    }
    if !proof.is_default() {
        crate::trust::Trust::of_crates(&ws, &closure)
            .for_unit(&unit)
            .with_unverified(&summary.unverified_generics())
            .with_crate_checks(summary.results.iter().map(|r| r.runtime_checks).sum())
            .with_proof(&proof, unit.runtime_checks.len())
            .print_proof(&proof, agent_fmt);
    }
    let status = Command::new(&exe).args(program_args).status();
    drop(temp);
    match status {
        Ok(st) => process::exit(exit_code_of(st)),
        Err(e) => fail(
            agent_fmt,
            "E_EXEC",
            &format!("failed to execute: {}", e),
            None,
            4,
        ),
    }
}
