/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Arm.Exec

section TPIDRTest

open BitVec

-- Unit tests for MRS and MSR on TPIDR_EL0

def tp_init (prog : List (BitVec 64 × BitVec 32)) : ArmState :=
  let s : ArmState :=
    { gpr := (fun _ => 0#64), sfp := (fun _ => 0#128), pc := 0#64,
      pstate := PState.zero, mem := (fun _ => 0#8),
      program := def_program prog,
      error := StateError.None }
  write_gpr 64 1#5 0x1234#64 s

-- mrs x0, tpidr_el0 reads the register
example : read_gpr 64 0#5 (run 1 (write_tpidr_el0 0xabcd#64 (tp_init [(0x0#64, 0xd53bd040#32)]))) = 0xabcd#64 := by
  native_decide

-- msr tpidr_el0, x1 then mrs x0, tpidr_el0 round-trips
example : read_gpr 64 0#5 (run 2 (tp_init [(0x0#64, 0xd51bd041#32), (0x4#64, 0xd53bd040#32)])) = 0x1234#64 := by
  native_decide

example : read_tpidr_el0 (run 1 (tp_init [(0x0#64, 0xd51bd041#32)])) = 0x1234#64 := by
  native_decide

-- mrs xzr, tpidr_el0 discards the result but advances the PC
example : read_pc (run 1 (tp_init [(0x0#64, 0xd53bd05f#32)])) = 4#64 := by native_decide

example : read_err (run 1 (tp_init [(0x0#64, 0xd53bd05f#32)])) = StateError.None := by native_decide

-- mrs x0, cntvct_el0 is not modelled
example : (match read_err (run 1 (tp_init [(0x0#64, 0xd53be040#32)])) with
    | StateError.Unimplemented _ => true | _ => false) = true := by native_decide

-- nop keeps decoding as a hint
example : read_pc (run 1 (tp_init [(0x0#64, 0xd503201f#32)])) = 4#64 := by native_decide

-- msr nzcv, x1 sets the flags from bits 31 to 28 (0xa0000000 is N and C)
example : (read_flag PFlag.N (run 1 (write_gpr 64 1#5 0xa0000000#64 (tp_init [(0x0#64, 0xd51b4201#32)]))),
           read_flag PFlag.Z (run 1 (write_gpr 64 1#5 0xa0000000#64 (tp_init [(0x0#64, 0xd51b4201#32)]))),
           read_flag PFlag.C (run 1 (write_gpr 64 1#5 0xa0000000#64 (tp_init [(0x0#64, 0xd51b4201#32)]))),
           read_flag PFlag.V (run 1 (write_gpr 64 1#5 0xa0000000#64 (tp_init [(0x0#64, 0xd51b4201#32)])))) =
    (1#1, 0#1, 1#1, 0#1) := by native_decide

-- mrs x0, nzcv reads the flags back, and msr then mrs round-trips bits 31 to 28 only
example : read_gpr 64 0#5 (run 2 (write_gpr 64 1#5 0xf0000000ffffffff#64
    (tp_init [(0x0#64, 0xd51b4201#32), (0x4#64, 0xd53b4200#32)]))) = 0xf0000000#64 := by native_decide
example : read_gpr 64 0#5 (run 1 (tp_init [(0x0#64, 0xd53b4200#32)])) = 0#64 := by native_decide
example : read_pc (run 1 (tp_init [(0x0#64, 0xd53b4200#32)])) = 4#64 := by native_decide

end TPIDRTest
