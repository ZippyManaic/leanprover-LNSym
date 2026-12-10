/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- MRS and MSR (register) for TPIDR_EL0 only

import Arm.Decode
import Arm.Insts.Common

----------------------------------------------------------------------

namespace BR

open BitVec

/-- Tell whether the encoding names `TPIDR_EL0` (`S3_3_C13_C0_2`) -/
def is_tpidr_el0 (inst : System_reg_move_cls) : Bool :=
  inst.op0 = 0b11#2 && inst.op1 = 0b011#3 && inst.CRn = 0b1101#4 &&
    inst.CRm = 0b0000#4 && inst.op2 = 0b010#3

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
  else
    write_err (StateError.Unimplemented s!"Unsupported {inst} encountered!") s

end BR
