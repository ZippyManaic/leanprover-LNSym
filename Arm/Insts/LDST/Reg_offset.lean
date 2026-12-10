/-
Copyright (c) 2023 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- LDR/STR (register offset, GPR and SIMD&FP)
-- LDRB/STRB/LDRH/STRH (register offset, GPR)
-- LDRSB/LDRSH/LDRSW and PRFM (register offset)

import Arm.Decode
import Arm.Insts.Common
import Arm.Insts.LDST.Reg_imm

----------------------------------------------------------------------

namespace LDST

open BitVec

/-- Extend and shift the index register of a register-offset load or store -/
@[state_simp_rules]
def reg_offset_amount (option : BitVec 3) (S : BitVec 1) (scale : Nat) (m : BitVec 64) :
    BitVec 64 :=
  let ext : BitVec 64 :=
    match option with
    | 0b010#3 => zeroExtend 64 (extractLsb' 0 32 m) -- UXTW
    | 0b110#3 => signExtend 64 (extractLsb' 0 32 m) -- SXTW
    | _ => m                                        -- LSL (UXTX) and SXTX
  if S = 1#1 then ext <<< scale else ext

/-- Whether the register-offset load or store is modelled

Covers `STRB`/`LDRB`/`STRH`/`LDRH`/`STR`/`LDR` on GPRs (zero-extending loads) and
`STR`/`LDR` on 8-bit to 128-bit SIMD&FP registers, the signed loads `LDRSB`, `LDRSH` and
`LDRSW` and `PRFM` (a no-op). -/
@[state_simp_rules]
def supported_reg_offset (size : BitVec 2) (V : BitVec 1) (opc : BitVec 2)
    (option : BitVec 3) : Bool :=
  let option_ok := option = 0b010#3 ∨ option = 0b011#3 ∨ option = 0b110#3 ∨ option = 0b111#3
  let opc_ok :=
    if V = 1#1 then opc = 0b00#2 ∨ opc = 0b01#2 ∨ (size = 0b00#2 ∧ (opc = 0b10#2 ∨ opc = 0b11#2))
    else opc = 0b00#2 ∨ opc = 0b01#2 ∨ opc = 0b10#2 ∨ (opc = 0b11#2 ∧ size ≠ 0b10#2 ∧ size ≠ 0b11#2)
  decide (option_ok ∧ opc_ok)

/-- Execute `LDR`/`STR (register)` (GPR and SIMD&FP) and the byte and half-word forms -/
@[state_simp_rules]
def exec_reg_offset (inst : Reg_offset_cls) (s : ArmState) : ArmState :=
  if inst.V = 0#1 ∧ inst.size = 0b11#2 ∧ inst.opc = 0b10#2 ∧
      (inst.option = 0b010#3 ∨ inst.option = 0b011#3 ∨ inst.option = 0b110#3 ∨ inst.option = 0b111#3) then
    write_pc ((read_pc s) + 4#64) s -- PRFM has no architectural effect in this model
  else if ¬ supported_reg_offset inst.size inst.V inst.opc inst.option then
    write_err (StateError.Unimplemented s!"Unsupported instruction {inst} encountered!") s
  else
    let SIMD? := inst.V = 1#1
    let scale :=
      if SIMD? then ((lsb inst.opc 1) ++ inst.size).toNat else inst.size.toNat
    let datasize := 8 <<< scale
    let regsize : Option Nat := ldst_regsize SIMD? inst.size inst.opc
    have H : 8 ∣ datasize := by
      simp_all! only [Nat.shiftLeft_eq, Nat.dvd_mul_right, datasize]
    let offset := reg_offset_amount inst.option inst.S scale (read_gpr_zr 64 inst.Rm s)
    let s' := reg_imm_operation s!"{inst}" (ldst_op_bit SIMD? inst.opc) false false SIMD?
                datasize regsize inst.Rn inst.Rt offset s H (ldst_signed SIMD? inst.opc)
    write_pc ((read_pc s) + 4#64) s'

end LDST
