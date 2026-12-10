/-
Copyright (c) 2023 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author(s): Shilpi Goel, Yan Peng
-/
-- LDR/STR (immediate, pre-indexed, post-indexed and unsigned offset, GPR and SIMD&FP)
-- LDUR/STUR on GPRs (unscaled offset)
-- LDRB/STRB/LDRH/STRH (immediate, pre-indexed, post-indexed and unsigned offset, GPR)
-- LDRSB/LDRSH/LDRSW (immediate, post-indexed and unsigned offset) and PRFM (unsigned offset)

import Arm.Decode
import Arm.Insts.Common

----------------------------------------------------------------------

namespace LDST

open BitVec

structure Reg_imm_cls where
  size      : BitVec 2
  opc       : BitVec 2
  Rn        : BitVec 5
  Rt        : BitVec 5
  SIMD?     : Bool
  wback     : Bool
  postindex : Bool
  imm       : BitVec 12 ⊕ (BitVec 9)
deriving DecidableEq, Repr

instance : ToString Reg_imm_cls where toString a := toString (repr a)

/-- Select the load or store bit of a GPR or SIMD&FP load or store, where `opc<1>` marks a GPR signed load -/
@[state_simp_rules]
def ldst_op_bit (SIMD? : Bool) (opc : BitVec 2) : BitVec 1 :=
  if ¬SIMD? ∧ 2 ≤ opc.toNat then 1#1 else lsb opc 0

/-- Whether a GPR load sign-extends its result (`LDRSB`, `LDRSH` and `LDRSW`) -/
@[state_simp_rules]
def ldst_signed (SIMD? : Bool) (opc : BitVec 2) : Bool :=
  ¬SIMD? ∧ 2 ≤ opc.toNat

/-- Select the destination register width of a GPR load or store -/
@[state_simp_rules]
def ldst_regsize (SIMD? : Bool) (size opc : BitVec 2) : Option Nat :=
  if SIMD? then none
  else if 2 ≤ opc.toNat then (if opc.toNat % 2 = 0 then some 64 else some 32)
  else if size = 0b11#2 then some 64 else some 32

@[state_simp_rules]
def reg_imm_operation (inst_str : String) (op : BitVec 1)
  (wback : Bool) (postindex : Bool) (SIMD? : Bool)
  (datasize : Nat) (regsize : Option Nat) (Rn : BitVec 5)
  (Rt : BitVec 5) (offset : BitVec 64) (s : ArmState)
  (H : 8 ∣ datasize) (signed : Bool := false) : ArmState :=
  let address := read_gpr 64 Rn s
  if Rn = 31#5 ∧ ¬(CheckSPAlignment s) then
      write_err (StateError.Fault s!"[Inst: {inst_str}] SP {address} is not aligned!") s
      -- Note: we do not need to model the ASL function
      -- "CreateAccDescGPR" here, given the simplicity of our memory
      -- model
  else
    let address := if postindex then address else address + offset
    have h : datasize / 8 * 8 = datasize := by
      exact Nat.div_mul_cancel H
    let s :=
      match op with
      | 0#1 => -- STORE
        let data := ldst_read SIMD? datasize Rt s
        write_mem_bytes (datasize / 8) address (BitVec.cast h.symm data) s
      | _ => -- LOAD
        let data := read_mem_bytes (datasize / 8) address s
        if SIMD? then write_sfp datasize Rt (BitVec.cast h data) s
        else if signed then write_gpr_zr regsize.get! Rt (signExtend regsize.get! data) s
        else write_gpr_zr regsize.get! Rt (zeroExtend regsize.get! data) s
    if wback then
      let address := if postindex then address + offset else address
      write_gpr 64 Rn address s
    else
      s

@[state_simp_rules]
def reg_imm_constrain_unpredictable (wback : Bool) (SIMD? : Bool) (Rn : BitVec 5)
  (Rt : BitVec 5) : Bool :=
  if SIMD? then false else wback ∧ Rn = Rt ∧ Rn ≠ 31#5

@[state_simp_rules]
def supported_reg_imm (size : BitVec 2) (opc : BitVec 2) (SIMD? : Bool) : Bool :=
  match size, opc, SIMD? with
  | 0b00#2, 0b00#2, false => true -- STRB, 32-bit, GPR
  | 0b00#2, 0b01#2, false => true -- LDRB, 32-bit, GPR
  | 0b01#2, 0b00#2, false => true -- STRH, 32-bit, GPR
  | 0b01#2, 0b01#2, false => true -- LDRH, 32-bit, GPR
  | 0b10#2, 0b00#2, false => true -- STR, 32-bit, GPR
  | 0b10#2, 0b01#2, false => true -- LDR, 32-bit, GPR
  | 0b11#2, 0b00#2, false => true -- STR, 64-bit, GPR
  | 0b11#2, 0b01#2, false => true -- LDR, 64-bit, GPR
  | 0b00#2, 0b10#2, false => true -- LDRSB, 64-bit, GPR
  | 0b01#2, 0b10#2, false => true -- LDRSH, 64-bit, GPR
  | 0b10#2, 0b10#2, false => true -- LDRSW, GPR
  | 0b00#2, 0b11#2, false => true -- LDRSB, 32-bit, GPR
  | 0b01#2, 0b11#2, false => true -- LDRSH, 32-bit, GPR
  | _, 0b00#2, true => true      -- STR, 8-bit, 16-bit, 32-bit, 64-bit, SIMD&FP
  | _, 0b01#2, true => true      -- LDR, 8-bit, 16-bit, 32-bit, 64-bit, SIMD&FP
  | 0b00#2, 0b10#2, true => true -- STR, 128-bit, SIMD&FP
  | 0b00#2, 0b11#2, true => true -- LDR, 128-bit, SIMD&FP
  | _, _, _ => false -- other instructions that are not supported or illegal

@[state_simp_rules]
def exec_reg_imm_common
  (inst : Reg_imm_cls) (inst_str : String) (s : ArmState) : ArmState :=
  let scale :=
    if inst.SIMD? then ((lsb inst.opc 1) ++ inst.size).toNat
    else inst.size.toNat
  -- PRFM (immediate) has no architectural effect in this model
  if inst.size = 0b11#2 ∧ inst.opc = 0b10#2 ∧ ¬inst.SIMD? ∧ ¬inst.wback then
    write_pc ((read_pc s) + 4#64) s
  -- Only allow supported LDST Reg immediate instructions
  else if not $ supported_reg_imm inst.size inst.opc inst.SIMD? then
    write_err (StateError.Unimplemented "Unsupported instruction {inst_str} encountered!") s
  -- UNDEFINED case in LDR/STR SIMD/FP instructions
  -- FIXME: prove that this branch condition is trivially false
  else if inst.SIMD? ∧ scale > 4 then
    write_err (StateError.Illegal "Illegal instruction {inst_str} encountered!") s
  -- constrain unpredictable when GPR
  else if reg_imm_constrain_unpredictable inst.wback inst.SIMD? inst.Rn inst.Rt then
    write_err (StateError.Illegal "Illegal instruction {inst_str} encountered!") s
  else
    let offset := match inst.imm with
      | Sum.inl imm12 => (BitVec.zeroExtend 64 imm12) <<< scale
      | Sum.inr imm9 => signExtend 64 imm9
    let datasize := 8 <<< scale
    let regsize := ldst_regsize inst.SIMD? inst.size inst.opc
    have H : 8 ∣ datasize := by
      simp_all! only [Nat.shiftLeft_eq, Nat.dvd_mul_right, datasize]
    -- State Updates
    let s' := reg_imm_operation inst_str
              (ldst_op_bit inst.SIMD? inst.opc) inst.wback inst.postindex
              inst.SIMD? datasize regsize inst.Rn inst.Rt offset s (H)
              (ldst_signed inst.SIMD? inst.opc)
    let s' := write_pc ((read_pc s) + 4#64) s'
    s'

@[state_simp_rules]
def exec_reg_imm_unsigned_offset
  (inst : Reg_unsigned_imm_cls) (s : ArmState) : ArmState :=
  let extracted_inst : Reg_imm_cls :=
    { size      := inst.size,
      opc       := inst.opc,
      Rn        := inst.Rn,
      Rt        := inst.Rt,
      SIMD?     := inst.V = 1#1,
      wback     := false,
      postindex := false,
      imm       := Sum.inl inst.imm12 }
  exec_reg_imm_common extracted_inst s!"{inst}" s

@[state_simp_rules]
def exec_reg_imm_post_indexed
  (inst : Reg_imm_post_indexed_cls) (s : ArmState) : ArmState :=
  let extracted_inst : Reg_imm_cls :=
    { size      := inst.size,
      opc       := inst.opc,
      Rn        := inst.Rn,
      Rt        := inst.Rt,
      SIMD?     := inst.V = 1#1,
      wback     := true,
      postindex := true,
      imm       := Sum.inr inst.imm9 }
  exec_reg_imm_common extracted_inst s!"{inst}" s

@[state_simp_rules]
def exec_reg_imm_pre_indexed
  (inst : Reg_imm_pre_indexed_cls) (s : ArmState) : ArmState :=
  let extracted_inst : Reg_imm_cls :=
    { size      := inst.size,
      opc       := inst.opc,
      Rn        := inst.Rn,
      Rt        := inst.Rt,
      SIMD?     := inst.V = 1#1,
      wback     := true,
      postindex := false,
      imm       := Sum.inr inst.imm9 }
  exec_reg_imm_common extracted_inst s!"{inst}" s

/-- Execute `LDUR`/`STUR` and the signed and `PRFUM` forms on GPRs through the immediate-offset model -/
@[state_simp_rules]
def exec_reg_unscaled_gpr
  (inst : Reg_unscaled_imm_cls) (s : ArmState) : ArmState :=
  let extracted_inst : Reg_imm_cls :=
    { size      := inst.size,
      opc       := inst.opc,
      Rn        := inst.Rn,
      Rt        := inst.Rt,
      SIMD?     := false,
      wback     := false,
      postindex := false,
      imm       := Sum.inr inst.imm9 }
  exec_reg_imm_common extracted_inst s!"{inst}" s

end LDST
