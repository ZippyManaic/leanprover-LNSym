/-
Copyright (c) 2026 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Arm.Exec

section UnscaledPreIndexTest

open BitVec

-- Unit tests for LDUR/STUR (GPR), the signed and PRFUM forms and pre-indexed LDR/STR

def up_init (w : BitVec 32) : ArmState :=
  let s : ArmState :=
    { gpr := (fun _ => 0#64), sfp := (fun _ => 0#128), pc := 0#64,
      pstate := PState.zero, mem := (fun _ => 0#8),
      program := def_program [(0x0#64, w)],
      error := StateError.None }
  let s := write_gpr 64 0#5 0xdeadbeefcafebabe#64 s
  let s := write_gpr 64 1#5 0x1000#64 s
  let s := write_mem_bytes 8 0x0ff8#64 0x1122334455667788#64 s
  let s := write_mem_bytes 4 0x1004#64 0x80000000#32 s
  let s := write_mem_bytes 1 0x1001#64 0x80#8 s
  let s := write_mem_bytes 2 0x1002#64 0x8001#16 s
  let s := write_mem_bytes 8 0x1010#64 0x42#64 s
  s

def up_run (w : BitVec 32) : ArmState := run 1 (up_init w)

-- ldur x0, [x1, #-8]
example : read_gpr 64 0#5 (up_run 0xf85f8020#32) = 0x1122334455667788#64 := by native_decide
-- stur x0, [x1, #3] stores at an unaligned address
example : read_mem_bytes 8 0x1003#64 (up_run 0xf8003020#32) = 0xdeadbeefcafebabe#64 := by native_decide
-- ldursw x0, [x1, #4] sign-extends
example : read_gpr 64 0#5 (up_run 0xb8804020#32) = 0xffffffff80000000#64 := by native_decide
-- ldursb w0, [x1, #1] sign-extends to 32 bits
example : read_gpr 64 0#5 (up_run 0x38c01020#32) = 0xffffff80#64 := by native_decide
-- ldurh w0, [x1, #2] zero-extends
example : read_gpr 64 0#5 (up_run 0x78402020#32) = 0x8001#64 := by native_decide
-- prfum has no architectural effect
example : read_pc (up_run 0xf8808020#32) = 4#64 := by native_decide
example : read_gpr 64 0#5 (up_run 0xf8808020#32) = 0xdeadbeefcafebabe#64 := by native_decide
example : read_err (up_run 0xf8808020#32) = StateError.None := by native_decide

-- ldrh w0, [x1, #4] and strh w0, [x1, #6] on the unsigned-offset form
example : read_gpr 64 0#5 (up_run 0x79400820#32) = 0x0#64 := by native_decide
example : read_gpr 64 0#5 (up_run 0x79400420#32) = 0x8001#64 := by native_decide
example : read_mem_bytes 2 0x1006#64 (up_run 0x79000c20#32) = 0xbabe#16 := by native_decide

-- str x0, [x1, #-16]! stores at the updated address and writes it back
example : read_gpr 64 1#5 (up_run 0xf81f0c20#32) = 0x0ff0#64 := by native_decide
example : read_mem_bytes 8 0x0ff0#64 (up_run 0xf81f0c20#32) = 0xdeadbeefcafebabe#64 := by native_decide
-- ldr x0, [x1, #16]! loads from the updated address and writes it back
example : read_gpr 64 0#5 (up_run 0xf8410c20#32) = 0x42#64 := by native_decide
example : read_gpr 64 1#5 (up_run 0xf8410c20#32) = 0x1010#64 := by native_decide
-- ldrsw x0, [x1, #4]! sign-extends and writes back
example : read_gpr 64 0#5 (up_run 0xb8804c20#32) = 0xffffffff80000000#64 := by native_decide
example : read_gpr 64 1#5 (up_run 0xb8804c20#32) = 0x1004#64 := by native_decide
example : read_pc (up_run 0xb8804c20#32) = 4#64 := by native_decide

-- the pre-indexed form decodes and reports its data and base registers
example : LDST.mayModifiedRegs 0xf8410c20#32 = .ok [.GPR 0#5, .GPR 1#5] := by rfl
example : LDST.mayModifiedRegs 0xf81f0c20#32 = .ok [.GPR 1#5] := by rfl
-- signed loads and the unscaled forms report their destinations, PRFM none
example : LDST.mayModifiedRegs 0xb9800420#32 = .ok [.GPR 0#5] := by rfl -- ldrsw x0, [x1, #4]
example : LDST.mayModifiedRegs 0xb8804020#32 = .ok [.GPR 0#5] := by rfl -- ldursw x0, [x1, #4]
example : LDST.mayModifiedRegs 0xf8003020#32 = .ok [] := by rfl         -- stur x0, [x1, #3]
example : LDST.mayModifiedRegs 0xf9800420#32 = .ok [] := by rfl         -- prfm pldl1keep, [x1, #8]
example : LDST.mayModifiedRegs 0xf8a26820#32 = .ok [] := by rfl         -- prfm pldl1keep, [x1, x2]

end UnscaledPreIndexTest
