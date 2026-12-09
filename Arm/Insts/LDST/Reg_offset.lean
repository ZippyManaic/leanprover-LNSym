/-
Copyright (c) 2023 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- LDR/STR (register offset, 32-bit and 64-bit GPR only)

import Arm.Decode
import Arm.Insts.Common
import Arm.Insts.LDST.Reg_imm

----------------------------------------------------------------------

namespace LDST

open BitVec

/-- Extend and shift the index register of a register-offset load or store -/
@[state_simp_rules]
def reg_offset_amount (option : BitVec 3) (S : BitVec 1) (size : BitVec 2) (m : BitVec 64) :
    BitVec 64 :=
  let ext : BitVec 64 :=
    match option with
    | 0b010#3 => zeroExtend 64 (extractLsb' 0 32 m) -- UXTW
    | 0b110#3 => signExtend 64 (extractLsb' 0 32 m) -- SXTW
    | _ => m                                        -- LSL (UXTX) and SXTX
  if S = 1#1 then ext <<< size.toNat else ext

/-- Execute `LDR`/`STR (register)` for 32-bit and 64-bit general-purpose registers -/
@[state_simp_rules]
def exec_reg_offset (inst : Reg_offset_cls) (s : ArmState) : ArmState :=
  if inst.V = 1#1 ∨ (inst.size ≠ 0b10#2 ∧ inst.size ≠ 0b11#2) ∨
      (inst.opc ≠ 0b00#2 ∧ inst.opc ≠ 0b01#2) ∨
      (inst.option ≠ 0b010#3 ∧ inst.option ≠ 0b011#3 ∧
        inst.option ≠ 0b110#3 ∧ inst.option ≠ 0b111#3) then
    write_err (StateError.Unimplemented s!"Unsupported instruction {inst} encountered!") s
  else
    let scale := inst.size.toNat
    let datasize := 8 <<< scale
    let regsize := if inst.size = 0b11#2 then 64 else 32
    have H : 8 ∣ datasize := by
      simp_all! only [Nat.shiftLeft_eq, Nat.dvd_mul_right, datasize]
    let offset := reg_offset_amount inst.option inst.S inst.size (read_gpr_zr 64 inst.Rm s)
    let s' := reg_imm_operation s!"{inst}" (lsb inst.opc 0) false false false
                datasize (some regsize) inst.Rn inst.Rt offset s H
    write_pc ((read_pc s) + 4#64) s'

end LDST
