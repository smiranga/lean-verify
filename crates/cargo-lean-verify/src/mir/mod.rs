mod abstract_interpreter;
mod analyzer;
pub mod ir;
pub mod rustc_mir;

pub use analyzer::{
    Analysis, AnalyzeOptions, analyze, analyze_source, analyze_source_with_options,
    analyze_with_options, discover_contracts,
};
