/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Arm.Exec

section CondSelTest

open BitVec

-- Unit tests for CSEL, CSINC, CSINV and CSNEG (and the CSET alias)

def cs_init (inst : BitVec 32) : ArmState :=
  let s : ArmState :=
    { gpr := (fun _ => 0#64), sfp := (fun _ => 0#128), pc := 0#64,
      pstate := PState.zero, mem := (fun _ => 0#8),
      program := def_program [ (0x0#64, 0xeb03007f#32), (0x4#64, inst) ], -- cmp x3, x3 then inst
      error := StateError.None }
  let s := write_gpr 64 1#5 5#64 s
  write_gpr 64 2#5 7#64 s

def cs_run (inst : BitVec 32) : ArmState := run 2 (cs_init inst)

-- Z is set, so `eq` holds and the first source is selected
example : read_gpr 64 0#5 (cs_run 0x9a820020#32) = 5#64 := by native_decide -- csel x0, x1, x2, eq
example : read_gpr 64 0#5 (cs_run 0x9a820420#32) = 5#64 := by native_decide -- csinc x0, x1, x2, eq
example : read_gpr 64 0#5 (cs_run 0xda820020#32) = 5#64 := by native_decide -- csinv x0, x1, x2, eq
example : read_gpr 64 0#5 (cs_run 0xda820420#32) = 5#64 := by native_decide -- csneg x0, x1, x2, eq

-- `ne` fails, so the transformed second source is selected
example : read_gpr 64 0#5 (cs_run 0x9a821020#32) = 7#64 := by native_decide -- csel x0, x1, x2, ne
example : read_gpr 64 0#5 (cs_run 0x9a821420#32) = 8#64 := by native_decide -- csinc x0, x1, x2, ne
example : read_gpr 64 0#5 (cs_run 0xda821020#32) = ~~~7#64 := by native_decide -- csinv x0, x1, x2, ne
example : read_gpr 64 0#5 (cs_run 0xda821420#32) = -7#64 := by native_decide -- csneg x0, x1, x2, ne

-- cset w0, eq is csinc w0, wzr, wzr, ne
example : read_gpr 32 0#5 (cs_run 0x1a9f17e0#32) = 1#32 := by native_decide

-- the 32-bit form zero-extends its result
example : read_gpr 64 0#5 (cs_run 0x1a821420#32) = 8#64 := by native_decide -- csinc w0, w1, w2, ne

example : read_err (cs_run 0x1a9f17e0#32) = StateError.None := by native_decide

end CondSelTest
