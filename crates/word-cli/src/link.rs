use std::env;
use std::fs;
use std::io::Write;
#[cfg(unix)]
use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::process::{self, Command};
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use word_ast::ast;
use word_codegen::macho64::MachODebugObject;
use word_hash::ProofCache;
use word_manifest::manifest::{valid_link_lib, valid_link_search};
use word_pkg::resolve::ResolvedWorkspace;
use word_pkg::PkgError;
use word_verify::Diagnostic;

use crate::json::{diag_to_json, emit_error, emit_human_diag};
use crate::pipeline::{self, ArtifactKind};
use crate::scheduler::Scheduler;
use crate::ws::{is_elf_exec_target, is_valid_target, target_list};

pub const OBJ_WORKFLOW_HINT: &str =
    "use `--emit=obj` (or `--linker=none`) and link the object with your own toolchain";
pub const LINK_HINT: &str =
    "check that cc is installed and supply required libraries with --link-lib and --link-search";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Linker {
    System,
    None,
}

pub fn host_target() -> Option<&'static str> {
    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        Some("macos-arm64")
    } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        Some("linux-x64")
    } else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
        Some("linux-arm64")
    } else if cfg!(all(target_os = "windows", target_arch = "x86_64")) {
        Some("windows-x64")
    } else {
        None
    }
}

pub fn default_target() -> &'static str {
    host_target().unwrap_or("linux-x64")
}

pub fn can_link_apple(target: &str) -> bool {
    target == "macos-arm64" && host_target() == Some("macos-arm64")
}

pub fn check_system_linker(target: &str, has_externs: bool) -> Result<(), String> {
    if can_link_apple(target)
        || (target == "linux-x64" && host_target() == Some(target))
        || (is_elf_exec_target(target) && !has_externs)
    {
        Ok(())
    } else if is_elf_exec_target(target) {
        Err(format!(
            "`--linker=system` cannot link extern symbols for target '{}'",
            target
        ))
    } else {
        Err(format!(
            "`--linker=system` is not available for target '{}' on this host",
            target
        ))
    }
}

pub struct TempDir {
    pub path: PathBuf,
}

impl TempDir {
    pub fn create() -> Result<Self, String> {
        Self::create_in(&env::temp_dir())
    }

    fn create_in(base: &Path) -> Result<Self, String> {
        let pid = process::id();
        for attempt in 0..64u32 {
            let nanos = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map(|d| d.as_nanos())
                .unwrap_or(0)
                .wrapping_add(attempt as u128);
            let dir = base.join(format!("word_run_{}_{}", pid, nanos));
            let builder = &mut fs::DirBuilder::new();
            #[cfg(unix)]
            builder.mode(0o700);
            match builder.create(&dir) {
                Ok(()) => return Ok(Self { path: dir }),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => {
                    return Err(format!(
                        "failed to create private temp directory '{}': {}",
                        dir.display(),
                        e
                    ));
                }
            }
        }
        Err("failed to create unique private temp directory after 64 attempts".to_string())
    }

    pub fn write_executable(&self, name: &str, bytes: &[u8]) -> Result<PathBuf, String> {
        let path = self.path.join(name);
        let mut options = fs::OpenOptions::new();
        #[cfg(unix)]
        options.mode(0o700);
        options
            .write(true)
            .create_new(true)
            .open(&path)
            .and_then(|mut f| f.write_all(bytes))
            .map_err(|e| format!("failed to write '{}': {}", path.display(), e))?;
        Ok(path)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

#[derive(Clone, Debug, Default)]
pub struct LinkFlags {
    pub libs: Vec<String>,
    pub search: Vec<PathBuf>,
}

impl LinkFlags {
    pub fn for_binary(&self, ws: &ResolvedWorkspace, bin: &str) -> Self {
        let mut flags = self.clone();
        for name in ws
            .graph
            .transitive_closure(bin)
            .expect("validated closure")
            .iter()
            .rev()
        {
            if let Some(link) = &ws.graph.crates[name].link {
                flags.libs.extend_from_slice(&link.libs);
                flags.search.extend_from_slice(&link.search);
            }
        }
        flags.dedup();
        flags
    }

    fn dedup(&mut self) {
        let mut libs = std::collections::HashSet::new();
        self.libs.retain(|lib| libs.insert(lib.clone()));
        let mut search = std::collections::HashSet::new();
        self.search.retain(|path| search.insert(path.clone()));
    }

    pub fn is_empty(&self) -> bool {
        self.libs.is_empty() && self.search.is_empty()
    }

    fn apply(&self, cc: &mut Command) {
        for path in &self.search {
            cc.arg("-L").arg(path);
        }
        for lib in &self.libs {
            cc.arg("-l").arg(lib);
        }
    }
}

pub fn link_object(object: &Path, exe: &Path) -> Result<(), String> {
    link_object_with_flags(object, exe, &LinkFlags::default())
}

pub fn link_object_with_flags(object: &Path, exe: &Path, flags: &LinkFlags) -> Result<(), String> {
    let mut cc = Command::new("cc");
    cc.arg(object).arg("-o").arg(exe);
    flags.apply(&mut cc);
    run_linker(&mut cc)
}

fn run_linker(cc: &mut Command) -> Result<(), String> {
    let out = cc
        .output()
        .map_err(|e| format!("failed to invoke the system linker `cc`: {}", e))?;
    if out.status.success() {
        Ok(())
    } else {
        Err(format!(
            "`cc` failed to link: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ))
    }
}

fn main_address(exe: &Path) -> Result<u64, String> {
    let out = Command::new("/usr/bin/nm")
        .arg("-n")
        .arg(exe)
        .output()
        .map_err(|e| format!("failed to invoke nm: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "nm failed: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        ));
    }
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .find_map(|line| {
            let mut fields = line.split_whitespace();
            let address = fields.next()?;
            if fields.next()? == "T" && fields.next()? == "_main" && fields.next().is_none() {
                u64::from_str_radix(address, 16).ok()
            } else {
                None
            }
        })
        .ok_or_else(|| "nm did not report the linked _main address".into())
}

pub fn link_debug_executable_with_flags(
    object: &MachODebugObject,
    exe: &Path,
    flags: &LinkFlags,
) -> Result<Vec<u8>, String> {
    let parent = exe
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let dir = TempDir::create_in(parent)?;
    let obj = dir.write_executable("prog.o", &object.bytes)?;
    let prog = dir.path.join("prog");
    let mut cc = Command::new("cc");
    cc.arg(obj)
        .arg("-o")
        .arg(&prog)
        .args(["-Wl,-S", "-Wl,-segprot,__DWARF,r--,r--"]);
    flags.apply(&mut cc);
    let write_section = |name: &str, bytes: &[u8]| {
        let path = dir.path.join(name);
        fs::write(&path, bytes).map_err(|e| format!("failed to stage {name}: {e}"))?;
        Ok::<_, String>(path)
    };
    for section in &object.sections {
        let path = write_section(section.name, &section.bytes)?;
        cc.args(["-Xlinker", "-sectcreate", "-Xlinker", "__DWARF", "-Xlinker"])
            .arg(format!("__{}", section.name))
            .arg("-Xlinker")
            .arg(path);
    }
    run_linker(&mut cc)?;
    let entry = main_address(&prog)?;
    let base = entry
        .checked_sub(object.entry_offset as u64)
        .ok_or("linked _main address precedes the object entry offset")?;
    for section in &object.sections {
        write_section(section.name, &section.relocated_bytes(base)?)?;
    }
    run_linker(&mut cc)?;
    if main_address(&prog)? != entry {
        return Err("linked _main address changed after DWARF relocation".into());
    }
    let bytes = fs::read(&prog).map_err(|e| format!("failed to read linked executable: {e}"))?;
    fs::rename(&prog, exe).map_err(|e| format!("failed to publish '{}': {e}", exe.display()))?;
    Ok(bytes)
}

pub fn link_executable_with_flags(
    object: &[u8],
    exe: &Path,
    flags: &LinkFlags,
) -> Result<Vec<u8>, String> {
    let dir = TempDir::create()?;
    let obj = dir.write_executable("prog.o", object)?;
    let parent = exe.parent().filter(|p| !p.as_os_str().is_empty());
    if let Some(parent) = parent {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed to create output directory: {}", e))?;
    }
    link_object_with_flags(&obj, exe, flags)?;
    fs::read(exe).map_err(|e| format!("failed to read '{}': {}", exe.display(), e))
}

pub enum LinkError {
    Pkg(PkgError),
    Rejected(Vec<Diagnostic>),
}

pub struct LinkStats {
    pub fresh_queries: usize,
    pub functions_removed: usize,
    pub verify_us: u128,
}

impl LinkStats {
    pub fn timings(&self, crate_verify_us: u128, link_and_codegen_us: u128) -> (u128, u128) {
        (
            crate_verify_us + self.verify_us,
            link_and_codegen_us.saturating_sub(self.verify_us),
        )
    }
}

pub fn linked_target_program(
    ws: &ResolvedWorkspace,
    bin_crate: &str,
    target: &str,
    kind: ArtifactKind,
    scheduler: &Scheduler,
    use_cache: bool,
) -> Result<(pipeline::CheckedUnit, LinkStats), LinkError> {
    let (linked, dce) = ws
        .linked_program_for(bin_crate, target, |program| {
            kind.for_program(target, program).declarations(program)
        })
        .map_err(LinkError::Pkg)?;
    let start = Instant::now();
    let (unit, fresh_queries) = check_linked(ws, linked, bin_crate, target, scheduler, use_cache)?;
    let unit = unit
        .select(kind, &ws.source_map)
        .map_err(LinkError::Rejected)?;
    let verify_us = start.elapsed().as_micros();
    Ok((
        unit,
        LinkStats {
            fresh_queries,
            functions_removed: dce.functions_removed,
            verify_us,
        },
    ))
}

pub fn check_linked(
    ws: &ResolvedWorkspace,
    linked: ast::Program,
    bin_crate: &str,
    target: &str,
    scheduler: &Scheduler,
    use_cache: bool,
) -> Result<(pipeline::CheckedUnit, usize), LinkError> {
    let policy = crate::audit::workspace_policy(ws, crate::ws::collect_all_budgets(ws));
    let program = pipeline::monomorphize(
        &linked,
        "",
        bin_crate,
        &ws.source_map,
        &policy,
        &scheduler.proof,
    )
    .map_err(LinkError::Rejected)?;
    drop(linked);
    let mut cache =
        crate::single::cache_root(use_cache).and_then(|path| path.to_str().map(ProofCache::load));
    let (unit, report) = pipeline::CheckedUnit::verify(
        program,
        target,
        &ws.source_map,
        policy,
        cache.as_mut(),
        scheduler,
    )
    .map_err(LinkError::Rejected)?;
    Ok((unit, report.fresh_queries))
}

pub fn reject_link(
    diagnostics: &[Diagnostic],
    agent_fmt: bool,
    proof: &word_verify::ProofOptions,
) -> ! {
    if agent_fmt {
        let json: Vec<_> = diagnostics.iter().map(diag_to_json).collect();
        println!(
            r#"{{{}"ok": false, "status": "rejected", "diagnostics": [{}], {}}}"#,
            crate::trust::solver_stats_field(proof),
            json.join(", "),
            crate::trust::Trust::default().report_fields(&[]),
        );
    } else {
        diagnostics.iter().for_each(emit_human_diag);
    }
    process::exit(
        if diagnostics
            .iter()
            .any(|d| d.code == "E_CAP_BUDGET_EXCEEDED")
        {
            3
        } else {
            1
        },
    );
}

pub(crate) fn usage_exit(agent_fmt: bool, message: &str, hint: &str) -> ! {
    emit_error(
        agent_fmt,
        "E_CLI_USAGE",
        None,
        None,
        None,
        None,
        None,
        message,
        Some(hint),
    );
    process::exit(2);
}

fn take_flag(args: &[String], name: &str, agent_fmt: bool) -> (Vec<String>, Option<String>) {
    let (rest, mut values) = take_values(args, name, agent_fmt);
    (rest, values.pop())
}

fn take_values(args: &[String], name: &str, agent_fmt: bool) -> (Vec<String>, Vec<String>) {
    let mut rest = Vec::with_capacity(args.len());
    let mut values = Vec::new();
    let mut iter = args.iter();
    while let Some(arg) = iter.next() {
        if arg == "--" {
            rest.push(arg.clone());
            rest.extend(iter.cloned());
            break;
        }
        match arg.strip_prefix(name) {
            Some("") => match iter.next() {
                Some(v) => values.push(v.clone()),
                None => usage_exit(
                    agent_fmt,
                    &format!("missing value for `{}`", name),
                    "run `wordc --help` for usage",
                ),
            },
            Some(tail) if tail.starts_with('=') => values.push(tail[1..].to_string()),
            _ => rest.push(arg.clone()),
        }
    }
    (rest, values)
}

pub fn take_link_flags(args: &[String]) -> (Vec<String>, LinkFlags) {
    let agent_fmt = crate::json::wants_agent_format(args, false);
    let (rest, libs) = take_values(args, "--link-lib", agent_fmt);
    if libs.iter().any(|s| !valid_link_lib(s)) {
        usage_exit(
            agent_fmt,
            "invalid --link-lib value",
            "pass a library name such as sqlite3",
        );
    }
    let (rest, search) = take_values(&rest, "--link-search", agent_fmt);
    if search.iter().any(|s| !valid_link_search(s)) {
        usage_exit(
            agent_fmt,
            "invalid --link-search value",
            "pass a non-empty directory path",
        );
    }
    let mut flags = LinkFlags {
        libs,
        search: search.into_iter().map(PathBuf::from).collect(),
    };
    flags.dedup();
    (rest, flags)
}

pub fn take_std_flag(args: &[String]) -> (Vec<String>, Option<PathBuf>) {
    let agent_fmt = crate::json::wants_agent_format(args, false);
    let (rest, value) = take_flag(args, "--std", agent_fmt);
    (rest, value.map(PathBuf::from))
}

pub fn take_linker_flag(args: &[String]) -> (Vec<String>, Option<Linker>) {
    let agent_fmt = crate::json::wants_agent_format(args, false);
    let (rest, value) = take_flag(args, "--linker", agent_fmt);
    let linker = value.map(|v| match v.as_str() {
        "system" => Linker::System,
        "none" => Linker::None,
        other => usage_exit(
            agent_fmt,
            &format!("unknown --linker value '{}'", other),
            "use `--linker=system` or `--linker=none`",
        ),
    });
    (rest, linker)
}

pub fn take_target_flag(args: &[String], agent_fmt: bool) -> (Vec<String>, String) {
    let (rest, value) = take_flag(args, "--target", agent_fmt);
    let target = value.unwrap_or_else(|| default_target().to_string());
    if !is_valid_target(&target) {
        usage_exit(
            agent_fmt,
            &format!(
                "unknown target '{}' (supported targets: {})",
                target,
                target_list()
            ),
            "pass a supported `--target=<t>`",
        );
    }
    (rest, target)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extern_linking_requires_a_supported_native_host() {
        for target in ["linux-x64", "macos-arm64"] {
            assert_eq!(
                check_system_linker(target, true).is_ok(),
                host_target() == Some(target)
            );
        }
        assert!(check_system_linker("linux-arm64", true).is_err());
    }

    #[test]
    fn changed_dependency_body_is_rechecked_after_successful_crate_proofs() {
        let scratch = TempDir::create().unwrap();
        let root = &scratch.path;
        for (name, source, manifest) in [
            (
                "dep",
                "pub fn answer() -> i64 ens ret == 42 { ret 42; }",
                "kind = \"lib\"",
            ),
            (
                "app",
                "use dep::answer\nfn main() -> i64 { ret answer(); }",
                "kind = \"bin\"\ndeps = [\"dep\"]",
            ),
        ] {
            let dir = root.join("crates").join(name);
            fs::create_dir_all(&dir).unwrap();
            fs::write(
                dir.join("Word.toml"),
                format!("[package]\nname = \"{name}\"\nentry = \"entry.word\"\n{manifest}\n"),
            )
            .unwrap();
            fs::write(dir.join("entry.word"), source).unwrap();
        }
        fs::write(
            root.join("Word.toml"),
            "[workspace]\nmembers = [\"crates/*\"]\n",
        )
        .unwrap();
        let target = "linux-x64";
        let mut ws = ResolvedWorkspace::load_for_target(root, target, None).unwrap();
        let summary = crate::ws::verify_workspace_crates(
            &ws,
            &ws.graph.topo_order,
            target,
            &Scheduler::new(1),
            true,
            None,
        );
        assert!(summary.is_ok());
        let Ok((_, stats)) = linked_target_program(
            &ws,
            "app",
            target,
            ArtifactKind::Executable,
            &Scheduler::new(2),
            true,
        ) else {
            panic!("valid linked program rejected");
        };
        assert!(stats.verify_us > 0);
        assert_eq!(
            stats.timings(17, stats.verify_us + 23),
            (17 + stats.verify_us, 23)
        );
        let dep = &mut ws.crates.get_mut("dep").unwrap().resolved_program;
        let ast::StmtKind::Return(value) = &mut dep.functions[0].body[0].kind else {
            panic!()
        };
        value.kind = ast::ExprKind::Int(41);
        let Err(LinkError::Rejected(diagnostics)) = linked_target_program(
            &ws,
            "app",
            target,
            ArtifactKind::Executable,
            &Scheduler::new(2),
            true,
        ) else {
            panic!("changed body accepted after linking");
        };
        assert!(
            diagnostics
                .iter()
                .any(|d| d.owner_crate == "dep" && d.function.ends_with("answer")),
            "{diagnostics:?}"
        );
    }
}
