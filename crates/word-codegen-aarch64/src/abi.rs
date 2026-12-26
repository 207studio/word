use word_ir::{IrParam, IrType, MemWidth, ValueId};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ArgLoc {
    Gpr(u32),
    Fpr(u32),
    Stack { off: u32, width: MemWidth },
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct AbiArg {
    pub val: ValueId,
    pub ty: IrType,
    pub loc: ArgLoc,
}

pub(crate) struct AbiAssigner {
    apple: bool,
    ngrn: u32,
    nsrn: u32,
    nsaa: u32,
}

fn stack_width(ty: IrType) -> MemWidth {
    match ty {
        IrType::Bool | IrType::U8 => MemWidth::U8,
        IrType::I8 => MemWidth::I8,
        IrType::U16 => MemWidth::U16,
        IrType::I16 => MemWidth::I16,
        IrType::U32 => MemWidth::U32,
        IrType::I32 => MemWidth::I32,
        IrType::F32 => MemWidth::F32,
        IrType::F64 => MemWidth::F64,
        _ => MemWidth::I64,
    }
}

impl AbiAssigner {
    pub(crate) fn new(apple: bool, has_sret: bool) -> Self {
        Self {
            apple,
            ngrn: u32::from(has_sret),
            nsrn: 0,
            nsaa: 0,
        }
    }

    fn stack(&mut self, ty: IrType) -> ArgLoc {
        let width = stack_width(ty);
        let size = if self.apple { width.bytes() as u32 } else { 8 };
        let off = (self.nsaa + size - 1) & !(size - 1);
        self.nsaa = off + size;
        ArgLoc::Stack { off, width }
    }

    pub(crate) fn scalar(&mut self, ty: IrType) -> ArgLoc {
        if ty.is_float() {
            if self.nsrn < 8 {
                self.nsrn += 1;
                return ArgLoc::Fpr(self.nsrn - 1);
            }
        } else if self.ngrn < 8 {
            self.ngrn += 1;
            return ArgLoc::Gpr(self.ngrn - 1);
        }
        self.stack(ty)
    }

    fn pair(&mut self) -> (ArgLoc, ArgLoc) {
        if self.ngrn + 2 <= 8 {
            self.ngrn += 2;
            return (ArgLoc::Gpr(self.ngrn - 2), ArgLoc::Gpr(self.ngrn - 1));
        }
        self.ngrn = 8;
        self.nsaa = (self.nsaa + 7) & !7;
        let off = self.nsaa;
        self.nsaa += 16;
        let width = MemWidth::I64;
        (
            ArgLoc::Stack { off, width },
            ArgLoc::Stack {
                off: off + 8,
                width,
            },
        )
    }

    pub(crate) fn stack_bytes(&self) -> u32 {
        (self.nsaa + 15) & !15
    }

    pub(crate) fn params(&mut self, params: &[IrParam], split_slices: bool) -> Vec<AbiArg> {
        let mut out = Vec::with_capacity(params.len());
        for p in params {
            match *p {
                IrParam::Slice { ptr, len, .. } => {
                    let (a, b) = if split_slices {
                        let a = self.scalar(IrType::Ptr);
                        (a, self.scalar(IrType::Usize))
                    } else {
                        self.pair()
                    };
                    out.push(AbiArg {
                        val: ptr,
                        ty: IrType::Ptr,
                        loc: a,
                    });
                    out.push(AbiArg {
                        val: len,
                        ty: IrType::I64,
                        loc: b,
                    });
                }
                IrParam::Scalar { val, ty, .. } => {
                    let loc = self.scalar(ty);
                    out.push(AbiArg { val, ty, loc });
                }
                IrParam::AggPtr { ptr, .. } => {
                    let loc = self.scalar(IrType::Ptr);
                    out.push(AbiArg {
                        val: ptr,
                        ty: IrType::Ptr,
                        loc,
                    });
                }
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn overflow(apple: bool, ty: IrType) -> Vec<ArgLoc> {
        let mut abi = AbiAssigner::new(apple, false);
        for _ in 0..8 {
            abi.scalar(ty);
        }
        [
            IrType::I8,
            IrType::Bool,
            IrType::I16,
            IrType::I32,
            IrType::I64,
        ]
        .into_iter()
        .map(|t| abi.scalar(t))
        .collect()
    }

    #[test]
    fn apple_packs_stack_arguments_and_aapcs64_uses_eight_byte_slots() {
        let offsets = |locs: Vec<ArgLoc>| -> Vec<u32> {
            locs.into_iter()
                .map(|l| match l {
                    ArgLoc::Stack { off, .. } => off,
                    other => panic!("expected stack, got {other:?}"),
                })
                .collect()
        };
        assert_eq!(offsets(overflow(true, IrType::I64)), [0, 1, 2, 4, 8]);
        assert_eq!(offsets(overflow(false, IrType::I64)), [0, 8, 16, 24, 32]);
    }

    #[test]
    fn integer_and_float_registers_are_counted_separately() {
        let mut abi = AbiAssigner::new(true, true);
        assert_eq!(abi.scalar(IrType::I32), ArgLoc::Gpr(1));
        assert_eq!(abi.scalar(IrType::F32), ArgLoc::Fpr(0));
        assert_eq!(abi.scalar(IrType::Ptr), ArgLoc::Gpr(2));
        assert_eq!(abi.scalar(IrType::F64), ArgLoc::Fpr(1));
        assert_eq!(abi.stack_bytes(), 0);
    }
}
