/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- MRS and MSR (register) for TPIDR_EL0 and NZCV only

import Arm.Decode
import Arm.Insts.Common

----------------------------------------------------------------------

namespace BR

open BitVec

/-- Tell whether the encoding names `TPIDR_EL0` (`S3_3_C13_C0_2`) -/
def is_tpidr_el0 (inst : System_reg_move_cls) : Bool :=
  inst.op0 = 0b11#2 && inst.op1 = 0b011#3 && inst.CRn = 0b1101#4 &&
    inst.CRm = 0b0000#4 && inst.op2 = 0b010#3

/-- Tell whether the encoding names `NZCV` (`S3_3_C4_C2_0`) -/
def is_nzcv (inst : System_reg_move_cls) : Bool :=
  inst.op0 = 0b11#2 && inst.op1 = 0b011#3 && inst.CRn = 0b0100#4 &&
    inst.CRm = 0b0010#4 && inst.op2 = 0b000#3

/-- Pack the condition flags into bits 31 to 28 of the `NZCV` system register -/
@[state_simp_rules]
def read_nzcv (s : ArmState) : BitVec 64 :=
  (zeroExtend 64 (read_flag PFlag.N s) <<< 31) ||| (zeroExtend 64 (read_flag PFlag.Z s) <<< 30) |||
    (zeroExtend 64 (read_flag PFlag.C s) <<< 29) ||| (zeroExtend 64 (read_flag PFlag.V s) <<< 28)

/-- Unpack bits 31 to 28 of `v` into the condition flags -/
@[state_simp_rules]
def write_nzcv (v : BitVec 64) (s : ArmState) : ArmState :=
  write_flag PFlag.V (extractLsb' 28 1 v) <|
    write_flag PFlag.C (extractLsb' 29 1 v) <|
      write_flag PFlag.Z (extractLsb' 30 1 v) <|
        write_flag PFlag.N (extractLsb' 31 1 v) s

@[state_simp_rules]
def exec_system_reg_move (inst : System_reg_move_cls) (s : ArmState) : ArmState :=
  if is_tpidr_el0 inst then
    let s := write_pc ((read_pc s) + 4#64) s
    if inst.L = 1#1 then
      -- MRS: read the thread ID register into Rt, discarding the result for XZR
      write_gpr_zr 64 inst.Rt (read_tpidr_el0 s) s
    else
      -- MSR: write Rt to the thread ID register
      write_tpidr_el0 (read_gpr_zr 64 inst.Rt s) s
  else if is_nzcv inst then
    let s := write_pc ((read_pc s) + 4#64) s
    if inst.L = 1#1 then
      -- MRS: read the condition flags into Rt, discarding the result for XZR
      write_gpr_zr 64 inst.Rt (read_nzcv s) s
    else
      -- MSR: write bits 31 to 28 of Rt to the condition flags
      write_nzcv (read_gpr_zr 64 inst.Rt s) s
  else
    write_err (StateError.Unimplemented s!"Unsupported {inst} encountered!") s

end BR
