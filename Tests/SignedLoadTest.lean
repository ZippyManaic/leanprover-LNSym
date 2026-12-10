/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Arm.Exec

section SignedLoadTest

open BitVec

-- Unit tests for LDRSB, LDRSH and LDRSW and for PRFM

def sl_init (w : BitVec 32) : ArmState :=
  let s : ArmState :=
    { gpr := (fun _ => 0#64), sfp := (fun _ => 0#128), pc := 0#64,
      pstate := PState.zero, mem := (fun _ => 0#8),
      program := def_program [(0x0#64, w)],
      error := StateError.None }
  let s := write_gpr 64 1#5 0x1000#64 s
  let s := write_gpr 64 2#5 2#64 s
  let s := write_mem_bytes 4 0x1004#64 0x80000000#32 s
  let s := write_mem_bytes 1 0x1000#64 0x80#8 s
  let s := write_mem_bytes 1 0x1001#64 0x80#8 s
  let s := write_mem_bytes 1 0x1002#64 0x7f#8 s
  let s := write_mem_bytes 2 0x1002#64 0x8001#16 s
  let s := write_mem_bytes 4 0x1008#64 0x7fffffff#32 s
  s

def sl_run (w : BitVec 32) : ArmState := run 1 (sl_init w)

-- ldrsw x0, [x1, #4] sign-extends to 64 bits
example : read_gpr 64 0#5 (sl_run 0xb9800420#32) = 0xffffffff80000000#64 := by native_decide
-- ldrsb x0, [x1, #1] sign-extends to 64 bits
example : read_gpr 64 0#5 (sl_run 0x39800420#32) = 0xffffffffffffff80#64 := by native_decide
-- ldrsb w0, [x1, #1] sign-extends to 32 bits and clears the top word
example : read_gpr 64 0#5 (sl_run 0x39c00420#32) = 0xffffff80#64 := by native_decide
-- ldrsh x0, [x1, #2] sign-extends to 64 bits
example : read_gpr 64 0#5 (sl_run 0x79800420#32) = 0xffffffffffff8001#64 := by native_decide
-- ldrsh w0, [x1, #2] sign-extends to 32 bits and clears the top word
example : read_gpr 64 0#5 (sl_run 0x79c00420#32) = 0xffff8001#64 := by native_decide
-- ldrsw x0, [x1, x2, lsl #2] keeps a positive word positive
example : read_gpr 64 0#5 (sl_run 0xb8a27820#32) = 0x7fffffff#64 := by native_decide
-- ldrsb x0, [x1, x2] reads byte 0x1002 and keeps it positive after the 16-bit overwrite
example : read_gpr 64 0#5 (sl_run 0x38a26820#32) = 0x1#64 := by native_decide
-- ldrsh w0, [x1, x2, lsl #1] reads the half-word at 0x1004
example : read_gpr 64 0#5 (sl_run 0x78e27820#32) = 0x0#64 := by native_decide
-- ldrsb x0, [x1], #1 loads then post-increments the base
example : read_gpr 64 0#5 (sl_run 0x38801420#32) = 0xffffffffffffff80#64 := by native_decide
example : read_gpr 64 1#5 (sl_run 0x38801420#32) = 0x1001#64 := by native_decide

-- prfm advances the PC and changes no register
example : read_pc (sl_run 0xf9800420#32) = 4#64 := by native_decide
example : read_err (sl_run 0xf9800420#32) = StateError.None := by native_decide
example : read_gpr 64 0#5 (sl_run 0xf9800420#32) = 0#64 := by native_decide
example : read_pc (sl_run 0xf8a26820#32) = 4#64 := by native_decide
example : read_err (sl_run 0xf8a26820#32) = StateError.None := by native_decide

end SignedLoadTest
