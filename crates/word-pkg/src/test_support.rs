use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

static TEST_DIR_SEQ: AtomicU64 = AtomicU64::new(0);

pub(crate) struct TempDir {
    path: PathBuf,
}

impl TempDir {
    pub(crate) fn new(label: &str) -> Self {
        let id = TEST_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("word_pkg_test_{}_{}_{}", label, pid, id));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }

    pub(crate) fn path(&self) -> &Path {
        &self.path
    }

    pub(crate) fn write(&self, rel: &str, content: &str) {
        let full = self.path.join(rel);
        if let Some(parent) = full.parent() {
            fs::create_dir_all(parent).expect("create parent dirs");
        }
        fs::write(&full, content).expect("write test file");
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

pub(crate) fn two_crate_ws(td: &TempDir, lib: &str, app: &str) {
    td.write("Word.toml", "[workspace]\nmembers = [\"dep\", \"app\"]\n");
    td.write(
        "dep/Word.toml",
        "[package]\nname = \"dep\"\nkind = \"lib\"\n",
    );
    td.write("dep/src/lib.word", lib);
    td.write(
        "app/Word.toml",
        "[package]\nname = \"app\"\nkind = \"bin\"\n[dependencies]\ndep = { path = \"../dep\" }\n",
    );
    td.write("app/src/main.word", app);
}

pub(crate) fn fn_names(prog: &word_ast::ast::Program) -> Vec<&str> {
    prog.functions.iter().map(|f| f.name.as_str()).collect()
}
