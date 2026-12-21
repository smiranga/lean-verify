use crate::core::VerificationObligation;
use anyhow::Result;
use blake3::Hasher;
use std::fs;
use std::path::{Path, PathBuf};

pub struct Cache {
    root: PathBuf,
}

impl Cache {
    pub fn new(root: impl Into<PathBuf>) -> Result<Self> {
        let root = root.into();
        fs::create_dir_all(&root)?;
        Ok(Self { root })
    }

    pub fn key(obligation: &VerificationObligation) -> Result<String> {
        let mut hasher = Hasher::new();
        hasher.update(obligation.proposition.as_bytes());
        if let Some(preamble) = &obligation.lean_preamble {
            hasher.update(preamble.as_bytes());
        }
        for dependency in &obligation.dependencies {
            hasher.update(dependency.as_bytes());
            let bytes = fs::read(dependency)?;
            hasher.update(&bytes);
        }
        Ok(hasher.finalize().to_hex().to_string())
    }

    pub fn contains(&self, obligation: &VerificationObligation) -> Result<bool> {
        Ok(self.path(obligation)?.exists())
    }

    pub fn insert(&self, obligation: &VerificationObligation) -> Result<()> {
        fs::write(self.path(obligation)?, b"proved\n")?;
        Ok(())
    }

    fn path(&self, obligation: &VerificationObligation) -> Result<PathBuf> {
        Ok(self.root.join(Self::key(obligation)?))
    }
}

pub fn default_cache_path(root: &Path) -> PathBuf {
    root.join("target").join("lean-verify").join("proof-cache")
}
