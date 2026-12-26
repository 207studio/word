#[derive(Debug, Clone, Default)]
pub struct SourceMap {
    files: Vec<(String, String)>, // (crate_name, file_path)
}

impl SourceMap {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn add_file(&mut self, crate_name: impl Into<String>, path: impl Into<String>) -> u32 {
        let id = self.files.len() as u32;
        self.files.push((crate_name.into(), path.into()));
        id
    }

    pub fn get(&self, file_id: u32) -> Option<(&str, &str)> {
        self.files
            .get(file_id as usize)
            .map(|(c, p)| (c.as_str(), p.as_str()))
    }

    pub fn remap_path(&mut self, from: &str, to: &str) {
        for (_, path) in &mut self.files {
            if path == from {
                *path = to.to_string();
            }
        }
    }
}
