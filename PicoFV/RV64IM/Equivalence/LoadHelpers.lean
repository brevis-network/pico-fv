import PicoFV.RV64IM.Equivalence.Common

set_option maxHeartbeats 6_000_000

/-!
The lemmas the seven load column forms (`LoadLB.lean` … `LoadLD.lean`) share.
-/

namespace Equivalence

  open Plonky3

  open RV64IM
  open RV64IM_Interactions
  open CpuChip.ConstraintsAndBuses
  open CpuChip.Interpretations

  section LOADS

    /-- The low 8 bits of a `U64w`'s value are those of its first limb. -/
    lemma toBV_setWidth_8 (w : U64w) :
      (U64w.toBV w).setWidth 8 = (w[0]).setWidth 8
    := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, U64w.toBV_toNat, U64w.toNat]
      omega

    /-- The low 16 bits of a `U64w`'s value are its first limb. -/
    lemma toBV_setWidth_16 (w : U64w) :
      (U64w.toBV w).setWidth 16 = w[0]
    := by
      apply BitVec.eq_of_toNat_eq
      have h0 := (w[0]).isLt
      simp only [BitVec.toNat_setWidth, U64w.toBV_toNat, U64w.toNat]
      omega

    /-- A halfword is its two bytes, high then low. Sail's load specifications take the loaded
        value as single bytes and append them; the chip's Memory message carries it whole, so
        each proof passes the slices and folds them back with one of these. -/
    lemma eq_append_bytes_16 (x : BitVec 16) :
      x = BitVec.extractLsb' 8 8 x ++ BitVec.extractLsb' 0 8 x
    := by
      repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb']
      all_goals simp

    /-- A word is its four bytes. -/
    lemma eq_append_bytes_32 (x : BitVec 32) :
      x = BitVec.extractLsb' 24 8 x ++ BitVec.extractLsb' 16 8 x ++
          BitVec.extractLsb' 8 8 x ++ BitVec.extractLsb' 0 8 x
    := by
      repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb']
      all_goals simp

    /-- A doubleword is its eight bytes. -/
    lemma eq_append_bytes_64 (x : BitVec 64) :
      x = BitVec.extractLsb' 56 8 x ++ BitVec.extractLsb' 48 8 x ++
          BitVec.extractLsb' 40 8 x ++ BitVec.extractLsb' 32 8 x ++
          BitVec.extractLsb' 24 8 x ++ BitVec.extractLsb' 16 8 x ++
          BitVec.extractLsb' 8 8 x ++ BitVec.extractLsb' 0 8 x
    := by
      repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb']
      all_goals simp

    /-- A load row's flags and selectors, as its opcode fixes them (`selector_exclusivity`). -/
    lemma load_row_selectors
      [Field ExtF]
      (air : Valid_CpuChip FKB ExtF) (row : ℕ) {op : FKB}
      (h_is_real : air.cols.is_real row 0 = 1)
      (h_wf : bus_row_wf_asm (bus_row air row))
      (h_opcode : air.cols.instruction.opcode row 0 = op)
      (h_b : imm_b_of_opcode op.val = some 0)
      (h_c : imm_c_of_opcode op.val = some 1)
    :
      air.cols.opcode_selector.imm_b row 0 = 0 ∧
      air.cols.opcode_selector.imm_c row 0 = 1 ∧
      #v[ air.cols.opcode_selector.is_ecall row 0
        , air.cols.opcode_selector.is_memory row 0
        , air.cols.opcode_selector.is_store row 0
        , air.cols.opcode_selector.is_beq row 0
        , air.cols.opcode_selector.is_bne row 0
        , air.cols.opcode_selector.is_blt row 0
        , air.cols.opcode_selector.is_bge row 0
        , air.cols.opcode_selector.is_bltu row 0
        , air.cols.opcode_selector.is_bgeu row 0
        , air.cols.opcode_selector.is_jalr row 0
        , air.cols.opcode_selector.is_jal row 0 ] =
        class_selectors_of_opcode op.val
    := by
      obtain ⟨ h_sel, h_imm_b, h_imm_c ⟩ :=
        selector_exclusivity air row h_is_real (bus_row_reads_asm_of_wf_asm h_wf)
      rw [h_opcode] at h_sel h_imm_b h_imm_c
      exact ⟨ h_imm_b 0 h_b, h_imm_c 1 h_c, h_sel ⟩

  end LOADS

end Equivalence
