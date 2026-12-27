use word_ir::IrModule;
use word_ir_interp::{interpret_entry, InterpVal};
use word_ir_lower::{compile_to_ir_with_opt, LowerOptions, OptLevel};

pub fn module() -> IrModule {
    let program = super::parse(include_str!("popcount.word"));
    let module = compile_to_ir_with_opt(&program, LowerOptions::default(), OptLevel::Fast).unwrap();
    assert_eq!(interpret_entry(&module).unwrap().ret, InterpVal::Scalar(42));
    module
}

pub fn without_popcnt(image: &[u8]) -> Vec<u8> {
    let probe = [
        0x53, 0xb8, 1, 0, 0, 0, 0x0f, 0xa2, 0x5b, 0x48, 0x81, 0xe1, 0, 0, 0x80, 0,
    ];
    let guarded = [
        0x48, 0x85, 0xc9, 0x0f, 0x84, 6, 0, 0, 0, 0xf3, 0x48, 0x0f, 0xb8, 0xc0, 0xc3,
    ];
    assert_eq!(image.windows(2).filter(|w| *w == [0x0f, 0xa2]).count(), 1);
    assert_eq!(
        image
            .windows(guarded.len())
            .filter(|w| *w == guarded)
            .count(),
        1
    );
    let start = image.windows(probe.len()).position(|w| w == probe).unwrap();
    let mut baseline = image.to_vec();
    baseline[start + probe.len() - 4..start + probe.len()].fill(0);
    baseline
}
