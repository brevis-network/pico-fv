import PicoFV.RV64IM.Equivalence.LoadHelpers
import PicoFV.RV64IM.RVSail.Opcodes.lwu

-- Twice the most any declaration here uses (1,041,070 at 003de7e), so a proof that
-- stops terminating fails at its theorem instead of at the CI job's time-out.
set_option maxHeartbeats 2_100_000

/-!
`equivalence_LWU_row`, the column form of `equivalence_LWU` (in `Loads.lean`).
-/

namespace Equivalence

  open Plonky3

  open RV64IM
  open RV64IM_Interactions
  open CpuChip.ConstraintsAndBuses
  open CpuChip.Interpretations

  section LOADS

    /-- `equivalence_LWU` in column form: for a row of opcode 45, Sail's step on the `LOAD` of
        width 4 (zero-extended) whose registers and offset are read off the row's columns equals
        the row's effect. -/
    theorem equivalence_LWU_row
      [Field ExtF]
      (air : Valid_CpuChip FKB ExtF)
      (row : ℕ)
      (h_row : row ≤ air.last_row)
      (h_is_real : air.cols.is_real row 0 = 1)
      (h_all_wf : ∀ row ≤ air.last_row, bus_row_wf_asm (bus_row air row))
      (h_all_constraints : ∀ row ≤ air.last_row, CpuChip.Extraction.allHold air row)
      (pico_assumptions : pico_CpuChip_control_flow_assumptions air)
      (h_opcode : air.cols.instruction.opcode row 0 = 45)
      (h_bus_hypotheses :
        (operation_list_effect (CPU_bus_operations air row) state).hypotheses)
      (risc_v_assumptions : RISC_V_assumptions state mstatus pmaRegion misa mseccfg)
    :
      let rd  : regidx := .Regidx (air.cols.instruction.op_a row 0).val
      let rs1 : regidx := .Regidx (air.cols.instruction.op_b_0 row 0).val
      let imm : BitVec 12 := (U64w.toBV (op_c_value air row)).setWidth 12
      execute_instruction (instruction.LOAD (imm, rs1, rd, true, 4)) state =
        (operation_list_effect (CPU_bus_operations air row) state).state
    := by
      have h_wf := h_all_wf row h_row
      have h_constraints := h_all_constraints row h_row
      have h_pc_facts := pc_facts air row h_is_real h_wf
      obtain ⟨ h_imm_b, h_imm_c, h_s ⟩ :=
        load_row_selectors air row h_is_real h_wf h_opcode (by rfl) (by rfl)
      simp [class_selectors_of_opcode] at h_s
      obtain ⟨ h_ecall, h_memory, h_store, h_beq, h_bne, h_blt, h_bge, h_bltu, h_bgeu,
               h_jalr, h_jal ⟩ := h_s
      obtain ⟨ imm', h_op_c ⟩ :=
        load_store_offset air row h_is_real h_wf h_constraints (by simp [h_opcode]) h_imm_c
      obtain ⟨ h_reg_rd, h_reg_rs1, - ⟩ := register_indices_lt air row h_is_real h_wf
      replace h_reg_rs1 := h_reg_rs1 h_imm_b
      -- The memory chip's promise for the dispatch this row sends.
      have h_mem_spec := memory_message_spec air row h_is_real h_wf h_memory
      simp only [MemoryBus.Spec, h_opcode] at h_mem_spec
      have h_addr_bridge := op_b_value_add_signExtend_eq air row h_op_c
      have h_range : (U64w.toBV (op_b_value air row) + BitVec.signExtend 64 imm').toNat + 4 ≤
          Pico_address_space_size_64 := by
        rw [h_addr_bridge]
        have h_space : Pico_address_space_size_64 = 2 ^ 48 := rfl
        have := h_mem_spec.2.2.1
        omega
      -- The row moves on by four.
      have h_halt : air.cols.is_halt row 0 = 0 :=
        is_halt_eq_zero_of_no_ecall air row h_ecall h_constraints
      have h_next_pc := is_sequential_active_constraints air row h_row h_is_real h_all_wf
        h_all_constraints pico_assumptions
        ⟨ h_beq, h_bne, h_blt, h_bge, h_bltu, h_bgeu ⟩ h_jal h_jalr h_halt
      extract_lets rd rs1 imm
      rw [show imm = imm' by
            simp only [imm, h_op_c]; exact setWidth_signExtend_self imm' (by norm_num)]
      by_cases h_rd0 : (air.cols.instruction.op_a row 0).val = 0
      · -- The destination is `x0`: the chip asks for any word and writes it nowhere.
        have h_a_is_x0 : air.cols.instruction.op_a_is_x0 row 0 = 1 := by
          rw [op_a_is_x0_eq air row h_is_real (bus_row_reads_asm_of_wf_asm h_wf)]
          simp [Fin.ext_iff, h_rd0]
        have h_bus := h_bus_hypotheses
        rw [CPU_bus_operations, RV64IM_Interactions.bus_operations,
            deserialise_raw_bus_row_Program, deserialise_raw_bus_row_State,
            deserialise_raw_bus_row_Memory] at h_bus
        simp +decide [MemoryBusEntry.deserialise, mem_width_of_opcode,
              h_is_real, h_opcode, h_imm_b, h_imm_c, h_memory, h_store, h_a_is_x0,
              h_reg_rd, h_reg_rs1] at h_bus
        obtain ⟨ h_pc_read, h_read_b, h_rest ⟩ := h_bus
        rw [operation_list_effect_hypotheses_writeReg_same (by simpa using h_read_b)] at h_rest
        simp at h_rest
        have h_rd_x0 : rd = regidx.Regidx 0#5 := by
          simp only [rd, h_rd0]
          rfl
        rw [OpcodeSpec.RV64.execute_LWU_equiv (r1 := rs1) (rd := rd) (imm := imm')
              (pc_val := U64w.toBV (pc air row))
              (r1_val := U64w.toBV (op_b_value air row))
              (data0 := 0#8) (data1 := 0#8) (data2 := 0#8) (data3 := 0#8)
              (risc_v_assumptions := risc_v_assumptions) (h_range := h_range)]
        · rw [h_rd_x0]
          rw [CPU_bus_operations, RV64IM_Interactions.bus_operations,
              deserialise_raw_bus_row_Program, deserialise_raw_bus_row_State,
              deserialise_raw_bus_row_Memory]
          simp +decide [OpcodeSpec.RV64.spec_LWU,
                MemoryBusEntry.deserialise, mem_width_of_opcode,
                h_is_real, h_opcode, h_imm_b, h_imm_c, h_memory, h_store, h_a_is_x0,
                h_reg_rd, h_reg_rs1, rs1, BitVec.ofNatLT_eq_ofNat]
          conv => rhs; rw [operation_list_effect_state_filter]; unfold state_filter; simp
          rw [operation_list_effect_state_writeReg_same
                (by simpa [op_b_value, BitVec.ofNatLT_eq_ofNat] using h_read_b),
              operation_list_effect_state_writeReg_x0 (by simp [regidx_to_fin]; omega)]
          rw [h_next_pc]
        · rw [OpcodeSpec.RV64.spec_LWU_hypotheses, h_rd_x0]
          simp only [beq_self_eq_true, if_true]
          obtain ⟨ h_read_a, h_mem_any ⟩ := h_rest
          -- The row's register write goes to `x0`, where `write_xreg` is the identity, so the
          -- bytes the load needs are mapped in `state` itself. Without this the match on the
          -- write's result stays stuck and the memberships stay about the state after it.
          simp [operation_list_effect, operation_effect, write_xreg, regidx_to_fin,
                BitVec.ofNatLT_eq_ofNat, h_rd0] at h_mem_any
          refine ⟨ ?_, ?_, ?_, ?_, ?_, ?_ ⟩
          · rw [h_pc_read]
            congr 1
            simp [pc, ← BitVec.toNat_inj, U64w.toNat]
            omega
          · simpa [op_b_value, rs1, BitVec.ofNatLT_eq_ofNat] using h_read_b
          · rw [h_addr_bridge]; simpa [BitVec.toNat_add] using h_mem_any.1
          · rw [h_addr_bridge]; simpa [BitVec.toNat_add] using h_mem_any.2.1
          · rw [h_addr_bridge]; simpa [BitVec.toNat_add] using h_mem_any.2.2.1
          · rw [h_addr_bridge]; simpa [BitVec.toNat_add] using h_mem_any.2.2.2
      · -- The destination is a real register: the chip reads the word and writes it back.
        have h_a_is_x0 : air.cols.instruction.op_a_is_x0 row 0 = 0 := by
          rw [op_a_is_x0_eq air row h_is_real (bus_row_reads_asm_of_wf_asm h_wf)]
          simp [Fin.ext_iff, h_rd0]
        have h_bus := h_bus_hypotheses
        rw [CPU_bus_operations, RV64IM_Interactions.bus_operations,
            deserialise_raw_bus_row_Program, deserialise_raw_bus_row_State,
            deserialise_raw_bus_row_Memory] at h_bus
        simp +decide [MemoryBusEntry.deserialise, mem_width_of_opcode,
              h_is_real, h_opcode, h_imm_b, h_imm_c, h_memory, h_store, h_a_is_x0,
              h_reg_rd, h_reg_rs1] at h_bus
        obtain ⟨ h_pc_read, h_read_b, h_rest ⟩ := h_bus
        rw [operation_list_effect_hypotheses_writeReg_same (by simpa using h_read_b)] at h_rest
        simp at h_rest
        obtain ⟨ h_read_a, h_mem ⟩ := h_rest
        -- The 32 bits the row loaded, in the form the memory message carries them.
        let v32 := (BitVec.ofNat 16 ↑(air.cols.op_a_access.access.value_1 row 0)) ++
                   (BitVec.ofNat 16 ↑(air.cols.op_a_access.access.value_0 row 0))
        -- The memory chip's promise for a `LWU` row: the word it writes back is the zero
        -- extension of those 32 bits, which is what the specification writes.
        have h_a_ext : U64w.toBV (op_a_value air row) = BitVec.zeroExtend 64 v32 := by
          have h : U64w.toBV (op_a_value air row) =
              BitVec.zeroExtend 64 (BitVec.truncate 32 (U64w.toBV (op_a_value air row))) :=
            h_mem_spec.2.2.2.2.2.2.2.2 trivial h_a_is_x0
          have h32 : BitVec.truncate 32 (U64w.toBV (op_a_value air row)) = v32 := by
            rw [BitVec.truncate_eq_setWidth, U64w.setWidth_32_eq_low_U32w]
            simp [v32, op_a_value, U32w.toBV]
          rw [← h32]; exact h
        have h_append_eq := eq_append_bytes_32 v32
        have h_rd_not_zero : ¬ (rd == regidx.Regidx 0#5) = true := by
          simp only [rd]
          simp [← BitVec.toNat_inj]
          clear * - h_rd0 h_reg_rd
          omega
        -- `write_xreg` matches on the destination index; the row's is not `x0`, so give
        -- the match a successor to reduce against.
        obtain ⟨ k, h_k ⟩ : ∃ k, (air.cols.instruction.op_a row 0).val % 32 = k + 1 := by
          clear * - h_rd0 h_reg_rd
          refine ⟨ (air.cols.instruction.op_a row 0).val % 32 - 1, ?_ ⟩
          omega
        rw [OpcodeSpec.RV64.execute_LWU_equiv (r1 := rs1) (rd := rd) (imm := imm')
              (pc_val := U64w.toBV (pc air row))
              (r1_val := U64w.toBV (op_b_value air row))
              (data0 := BitVec.extractLsb' 0 8 v32)
              (data1 := BitVec.extractLsb' 8 8 v32)
              (data2 := BitVec.extractLsb' 16 8 v32)
              (data3 := BitVec.extractLsb' 24 8 v32)
              (state := state)
              (risc_v_assumptions := risc_v_assumptions) (h_range := h_range)]
        · rw [CPU_bus_operations, RV64IM_Interactions.bus_operations,
                deserialise_raw_bus_row_Program, deserialise_raw_bus_row_State,
                deserialise_raw_bus_row_Memory]
          simp +decide [OpcodeSpec.RV64.spec_LWU,
                MemoryBusEntry.deserialise, mem_width_of_opcode,
                h_is_real, h_opcode, h_imm_b, h_imm_c, h_memory, h_store, h_a_is_x0,
                h_reg_rd, h_reg_rs1, rs1, BitVec.ofNatLT_eq_ofNat]
          rw [if_neg h_rd_not_zero]
          conv => rhs; rw [operation_list_effect_state_filter]; unfold state_filter; simp
          rw [operation_list_effect_state_writeReg_same
                (by simpa [op_b_value, BitVec.ofNatLT_eq_ofNat] using h_read_b)]
          -- The goal carries the written value unfolded, so restate the chip's promise
          -- in that form before using it.
          have h_a_ext' : U64w.toBV
                #v[ (air.cols.op_a_access.access.value_0 row 0 : FKB),
                    (air.cols.op_a_access.access.value_1 row 0 : FKB),
                    (air.cols.op_a_access.access.value_2 row 0 : FKB),
                    (air.cols.op_a_access.access.value_3 row 0 : FKB) ] =
              BitVec.zeroExtend 64 v32 := h_a_ext
          simp [h_next_pc, op_b_value, h_a_ext']
          simp [operation_list_effect, operation_effect, regidx_to_fin,
                write_xreg, Sail.writeReg, PreSail.writeReg, rd, h_k]
          rw [ExtDHashMap.insert_comm]
          all_goals (try rw [← h_append_eq])
          all_goals (clear * -; grind [reg_of_fin_neq_nextPC])
        · rw [OpcodeSpec.RV64.spec_LWU_hypotheses]
          rw [if_neg (by simpa using h_rd_not_zero)]
          simp [operation_list_effect, operation_effect, write_xreg, regidx_to_fin,
                Sail.writeReg, PreSail.writeReg, BitVec.ofNatLT_eq_ofNat, h_k] at h_mem
          refine ⟨ ?_, ?_, ?_, ?_, ?_, ?_ ⟩
          · rw [h_pc_read]
            congr 1
            simp [pc, ← BitVec.toNat_inj, U64w.toNat]
            omega
          · simpa [op_b_value, rs1, BitVec.ofNatLT_eq_ofNat] using h_read_b
          · rw [h_addr_bridge]; simpa [BitVec.toNat_add, v32] using h_mem.1
          · rw [h_addr_bridge]; simpa [BitVec.toNat_add, v32] using h_mem.2.1
          · rw [h_addr_bridge]; simpa [BitVec.toNat_add, v32] using h_mem.2.2.1
          · rw [h_addr_bridge]; simpa [BitVec.toNat_add, v32] using h_mem.2.2.2

  end LOADS

end Equivalence
