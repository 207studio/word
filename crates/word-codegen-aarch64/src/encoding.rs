use super::*;

#[inline]
pub(super) fn enc_movz(rd: u32, imm16: u16, hw: u32) -> u32 {
    0xD280_0000 | ((hw & 3) << 21) | ((imm16 as u32) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_movk(rd: u32, imm16: u16, hw: u32) -> u32 {
    0xF280_0000 | ((hw & 3) << 21) | ((imm16 as u32) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_movn(rd: u32, imm16: u16, hw: u32) -> u32 {
    0x9280_0000 | ((hw & 3) << 21) | ((imm16 as u32) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_mov_reg(rd: u32, rm: u32) -> u32 {
    debug_assert!(rd != SP || rm != SP);
    enc_orr(rd, XZR, rm)
}

#[inline]
pub(super) fn enc_mov_sp(rd: u32, rn: u32) -> u32 {
    enc_add_imm(rd, rn, 0, false)
}

#[inline]
pub(super) fn enc_add_imm(rd: u32, rn: u32, imm12: u32, shift12: bool) -> u32 {
    0x9100_0000 | ((shift12 as u32) << 22) | ((imm12 & 0xFFF) << 10) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_sub_imm(rd: u32, rn: u32, imm12: u32, shift12: bool) -> u32 {
    0xD100_0000 | ((shift12 as u32) << 22) | ((imm12 & 0xFFF) << 10) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_adds_imm(rd: u32, rn: u32, imm12: u32, shift12: bool) -> u32 {
    0xB100_0000 | ((shift12 as u32) << 22) | ((imm12 & 0xFFF) << 10) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
fn enc_subs_imm(rd: u32, rn: u32, imm12: u32, shift12: bool) -> u32 {
    0xF100_0000 | ((shift12 as u32) << 22) | ((imm12 & 0xFFF) << 10) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_add_reg(rd: u32, rn: u32, rm: u32) -> u32 {
    0x8B00_0000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_sub_reg(rd: u32, rn: u32, rm: u32) -> u32 {
    0xCB00_0000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_subs_reg(rd: u32, rn: u32, rm: u32) -> u32 {
    0xEB00_0000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_add_ext_uxtx(rd: u32, rn: u32, rm: u32) -> u32 {
    0x8B20_6000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_sub_ext_uxtx(rd: u32, rn: u32, rm: u32) -> u32 {
    0xCB20_6000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_cmp_reg(rn: u32, rm: u32) -> u32 {
    enc_subs_reg(XZR, rn, rm)
}

#[inline]
pub(super) fn enc_cmp_imm(rn: u32, imm12: u32) -> u32 {
    enc_subs_imm(XZR, rn, imm12, false)
}

#[inline]
pub(super) fn enc_mul(rd: u32, rn: u32, rm: u32) -> u32 {
    enc_madd(rd, rn, rm, XZR)
}

#[inline]
pub(super) fn enc_madd(rd: u32, rn: u32, rm: u32, ra: u32) -> u32 {
    0x9B00_0000 | ((rm & 31) << 16) | ((ra & 31) << 10) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_msub(rd: u32, rn: u32, rm: u32, ra: u32) -> u32 {
    0x9B00_8000 | ((rm & 31) << 16) | ((ra & 31) << 10) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_sdiv(rd: u32, rn: u32, rm: u32) -> u32 {
    0x9AC0_0C00 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_udiv(rd: u32, rn: u32, rm: u32) -> u32 {
    0x9AC0_0800 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_and(rd: u32, rn: u32, rm: u32) -> u32 {
    0x8A00_0000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_and_u8(rd: u32, rn: u32) -> u32 {
    0x9240_1C00 | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_and_0x7f(rd: u32, rn: u32) -> u32 {
    0x9240_1800 | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_orr(rd: u32, rn: u32, rm: u32) -> u32 {
    0xAA00_0000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_eor(rd: u32, rn: u32, rm: u32) -> u32 {
    0xCA00_0000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_lslv(rd: u32, rn: u32, rm: u32) -> u32 {
    0x9AC0_2000 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_lsrv(rd: u32, rn: u32, rm: u32) -> u32 {
    0x9AC0_2400 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_asrv(rd: u32, rn: u32, rm: u32) -> u32 {
    0x9AC0_2800 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_lsl_imm(rd: u32, rn: u32, shift: u32) -> u32 {
    debug_assert!((1..64).contains(&shift));
    let immr = (64 - shift) & 63;
    let imms = (63 - shift) & 63;
    0xD340_0000 | (immr << 16) | (imms << 10) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_asr_imm(rd: u32, rn: u32, shift: u32) -> u32 {
    debug_assert!((1..64).contains(&shift));
    0x9340_FC00 | ((shift & 63) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_lsr_imm(rd: u32, rn: u32, shift: u32) -> u32 {
    debug_assert!((1..64).contains(&shift));
    0xD340_FC00 | ((shift & 63) << 16) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_rev16_32(rd: u32, rn: u32) -> u32 {
    0x5AC0_0400 | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_rev_32(rd: u32, rn: u32) -> u32 {
    0x5AC0_0800 | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_strh_uimm(rt: u32, rn: u32, uimm_halfwords: u32) -> u32 {
    0x7900_0000 | ((uimm_halfwords & 0xFFF) << 10) | ((rn & 31) << 5) | (rt & 31)
}

#[inline]
pub(super) fn enc_str_w_uimm(rt: u32, rn: u32, uimm_words: u32) -> u32 {
    0xB900_0000 | ((uimm_words & 0xFFF) << 10) | ((rn & 31) << 5) | (rt & 31)
}

#[inline]
pub(super) fn enc_ldr_w_uimm(rt: u32, rn: u32, uimm_words: u32) -> u32 {
    0xB940_0000 | ((uimm_words & 0xFFF) << 10) | ((rn & 31) << 5) | (rt & 31)
}

#[inline]
pub(super) fn enc_cset(rd: u32, cond: u32) -> u32 {
    0x9A9F_07E0 | (((cond ^ 1) & 15) << 12) | (rd & 31)
}

#[inline]
pub(super) fn enc_csel(rd: u32, rn: u32, rm: u32, cond: u32) -> u32 {
    0x9A80_0000 | ((rm & 31) << 16) | ((cond & 15) << 12) | ((rn & 31) << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_b(imm26: i32) -> u32 {
    0x1400_0000 | ((imm26 as u32) & 0x03FF_FFFF)
}

#[inline]
pub(super) fn enc_bl(imm26: i32) -> u32 {
    0x9400_0000 | ((imm26 as u32) & 0x03FF_FFFF)
}

#[inline]
pub(super) fn enc_b_cond(cond: u32, imm19: i32) -> u32 {
    0x5400_0000 | (((imm19 as u32) & 0x7FFFF) << 5) | (cond & 15)
}

#[inline]
pub(super) fn enc_cbz(rt: u32, imm19: i32) -> u32 {
    0xB400_0000 | (((imm19 as u32) & 0x7FFFF) << 5) | (rt & 31)
}

#[inline]
pub(super) fn enc_cbnz(rt: u32, imm19: i32) -> u32 {
    0xB500_0000 | (((imm19 as u32) & 0x7FFFF) << 5) | (rt & 31)
}

#[inline]
pub(super) fn enc_ret() -> u32 {
    0xD65F_03C0
}

#[inline]
pub(super) fn enc_brk(imm16: u16) -> u32 {
    0xD420_0000 | ((imm16 as u32) << 5)
}

#[inline]
pub(super) fn enc_stp_pre(rt1: u32, rt2: u32, rn: u32, imm7_words: i32) -> u32 {
    0xA980_0000
        | (((imm7_words as u32) & 0x7F) << 15)
        | ((rt2 & 31) << 10)
        | ((rn & 31) << 5)
        | (rt1 & 31)
}

#[inline]
pub(super) fn enc_ldp_post(rt1: u32, rt2: u32, rn: u32, imm7_words: i32) -> u32 {
    0xA8C0_0000
        | (((imm7_words as u32) & 0x7F) << 15)
        | ((rt2 & 31) << 10)
        | ((rn & 31) << 5)
        | (rt1 & 31)
}

#[inline]
pub(super) fn enc_ldr_uimm(rt: u32, rn: u32, scaled_imm12: u32) -> u32 {
    0xF940_0000 | ((scaled_imm12 & 0xFFF) << 10) | ((rn & 31) << 5) | (rt & 31)
}

#[inline]
pub(super) fn enc_str_uimm(rt: u32, rn: u32, scaled_imm12: u32) -> u32 {
    0xF900_0000 | ((scaled_imm12 & 0xFFF) << 10) | ((rn & 31) << 5) | (rt & 31)
}

#[inline]
pub(super) fn enc_strb_uimm(rt: u32, rn: u32, imm12: u32) -> u32 {
    0x3900_0000 | ((imm12 & 0xFFF) << 10) | ((rn & 31) << 5) | (rt & 31)
}

#[inline]
pub(super) fn enc_ldr_reg(rt: u32, rn: u32, rm: u32, scale_lsl3: bool) -> u32 {
    let s_bit = if scale_lsl3 { 0x1000 } else { 0 };
    0xF860_6800 | s_bit | ((rm & 31) << 16) | ((rn & 31) << 5) | (rt & 31)
}

#[inline]
#[allow(dead_code)]
pub(super) fn enc_str_reg(rt: u32, rn: u32, rm: u32, scale_lsl3: bool) -> u32 {
    let s_bit = if scale_lsl3 { 0x1000 } else { 0 };
    0xF820_6800 | s_bit | ((rm & 31) << 16) | ((rn & 31) << 5) | (rt & 31)
}

#[inline]
pub(super) fn enc_ldrb_reg(rt: u32, rn: u32, rm: u32) -> u32 {
    0x3860_6800 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rt & 31)
}

#[inline]
pub(super) fn enc_strb_reg(rt: u32, rn: u32, rm: u32) -> u32 {
    0x3820_6800 | ((rm & 31) << 16) | ((rn & 31) << 5) | (rt & 31)
}

#[inline]
#[allow(dead_code)]
pub(super) fn enc_push_16(rt: u32) -> u32 {
    0xF81F_0FE0 | (rt & 31)
}

#[inline]
#[allow(dead_code)]
pub(super) fn enc_pop_16(rt: u32) -> u32 {
    0xF841_07E0 | (rt & 31)
}

#[inline]
#[allow(dead_code)]
pub(super) fn enc_adr(rd: u32, simm21: i32) -> u32 {
    let u = simm21 as u32;
    let immlo = u & 3;
    let immhi = (u >> 2) & 0x7FFFF;
    0x1000_0000 | (immlo << 29) | (immhi << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_adrp(rd: u32, simm21_pages: i32) -> u32 {
    let u = simm21_pages as u32;
    let immlo = u & 3;
    let immhi = (u >> 2) & 0x7FFFF;
    0x9000_0000 | (immlo << 29) | (immhi << 5) | (rd & 31)
}

#[inline]
pub(super) fn enc_svc0() -> u32 {
    0xD400_0001
}

#[inline]
#[allow(dead_code)]
pub(super) fn enc_mrs_cntvct_el0(rd: u32) -> u32 {
    0xD53B_E040 | (rd & 31)
}
