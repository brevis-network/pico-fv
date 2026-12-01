import PicoFV.RV64IM.Equivalence.LoadLB
import PicoFV.RV64IM.Equivalence.LoadLBU
import PicoFV.RV64IM.Equivalence.LoadLD
import PicoFV.RV64IM.Equivalence.LoadLH
import PicoFV.RV64IM.Equivalence.LoadLHU
import PicoFV.RV64IM.Equivalence.LoadLW
import PicoFV.RV64IM.Equivalence.LoadLWU

set_option maxHeartbeats 6_000_000

/-!
Citations read at Pico v3.2.0.
-/

namespace Equivalence

  open Plonky3

  open RV64IM
  open RV64IM_Interactions
  open CpuChip.ConstraintsAndBuses
  open CpuChip.Interpretations

  section LOADS

    -- ========================================================================
    -- LOADS — the seven load opcodes: LB = 10, LH = 11, LW = 12, LBU = 13,
    -- LHU = 14, LWU = 45, LD = 46. None is shared
    -- (`ProgramBusEntry.decoded_from`), so the decoder fixes both immediate
    -- flags and the row's class selectors, and no statement takes them.
    --
    -- A load row reads `rs1` into `op_b`, carries the 12-bit offset in `op_c`
    -- (`imm_c = 1`), and writes the loaded word into `op_a`. It sends one
    -- Memory message (`riscv_cpu/constraints.rs:117-133`), whose
    -- promise (`memory_message_spec`) puts the address `op_b + op_c` below
    -- `2 ^ 32`, inside the memory region `RISC_V_assumptions` gives Sail, and
    -- gives the loaded word the opcode's extension — sign for `LB`, `LH` and
    -- `LW`, zero for `LBU`, `LHU` and `LWU`, none for `LD`. The extension is
    -- what Sail writes to `rd`. The promise says nothing about alignment: at
    -- an address that is not a multiple of the width Sail splits the load
    -- into aligned pieces, which the Sail lemmas of `LH`, `LHU`, `LW`, `LWU`
    -- and `LD` cover (`RVSail/Misaligned.lean`). The row sets no branch or
    -- jump selector, so its next pc is `pc + 4`
    -- (`is_sequential_active_constraints`;
    -- `riscv_cpu/constraints.rs:318-326`).
    --
    -- Each `_row` theorem splits on whether the destination is `x0`. There the row
    -- writes zero to `x0` (`riscv_cpu/register/constraints.rs:73-76`)
    -- and sends `ReadMemAny`, and Sail's write to `x0` changes nothing;
    -- elsewhere both read the same bytes and write the same extension.
    --
    -- The `_row` theorems are in `LoadLB.lean` … `LoadLD.lean`, one per file so
    -- that they build side by side, and share the lemmas of `LoadHelpers.lean`.
    -- ========================================================================

    -- ========================================================================
    -- The checked load theorems, in decoded form: each takes the load and an
    -- address whose decoding (`Transpiler.transpile_op`, at multiplicity 1)
    -- is the row's Program message, and is proved from its column form.
    --
    -- The proofs pass hypotheses as `@h`. On the store and load sections,
    -- passing them as `@h` elaborated about 2.3 times faster than passing them
    -- bare. It does not avoid every unfolding: checking `@h_bus_hypotheses`
    -- against its expected type still unfolds `operation_list_effect`.
    -- ========================================================================

    /-- What a load's decoding says about the row: it is real, its opcode is the signedness's and
        width's, its `op_a` and `op_b` columns name `rd` and `rs1`, and the low 12 bits of its
        `op_c` value are the offset. -/
    private lemma load_decoded
      [Field ExtF]
      (air : Valid_CpuChip FKB ExtF) (row : ℕ)
      (h_constraints : CpuChip.Extraction.allHold air row)
      {imm : BitVec 12} {rs1 rd : regidx} {u : Bool} {wd : word_width} {addr : ℕ}
      {props : Prop}
      (h_decode : Transpiler.transpile_op (.LOAD (imm, rs1, rd, u, wd)) 1 addr =
        some (program_bus_entry air row, props))
    :
      air.cols.is_real row 0 = 1 ∧
      ((u = false ∧ wd = 1 ∧ air.cols.instruction.opcode row 0 = 10) ∨
       (u = true ∧ wd = 1 ∧ air.cols.instruction.opcode row 0 = 13) ∨
       (u = false ∧ wd = 2 ∧ air.cols.instruction.opcode row 0 = 11) ∨
       (u = true ∧ wd = 2 ∧ air.cols.instruction.opcode row 0 = 14) ∨
       (u = false ∧ wd = 4 ∧ air.cols.instruction.opcode row 0 = 12) ∨
       (u = true ∧ wd = 4 ∧ air.cols.instruction.opcode row 0 = 45) ∨
       (u = false ∧ wd = 8 ∧ air.cols.instruction.opcode row 0 = 46)) ∧
      regidx.Regidx (air.cols.instruction.op_a row 0).val = rd ∧
      regidx.Regidx (air.cols.instruction.op_b_0 row 0).val = rs1 ∧
      (U64w.toBV (op_c_value air row)).setWidth 12 = imm
    := by
      obtain ⟨ opc, h_opc, h_data ⟩ := transpile_op_load_row h_decode
      have h_opcode : air.cols.instruction.opcode row 0 = opc :=
        decoded_field h_data ProgramBusEntry.opcode
      have h_op_a : air.cols.instruction.op_a row 0 = Transpiler.reg_to_KB rd :=
        decoded_field h_data ProgramBusEntry.op_a
      have h_op_b : air.cols.instruction.op_b_0 row 0 = Transpiler.reg_to_KB rs1 :=
        decoded_field h_data ProgramBusEntry.b_0
      have h_op_c := op_c_value_eq_signExtend_of_imm_operand air row imm (by norm_num)
        (by norm_num) (decoded_field h_data ProgramBusEntry.imm_c) h_constraints
        (decoded_field h_data ProgramBusEntry.c_0) (decoded_field h_data ProgramBusEntry.c_1)
        (decoded_field h_data ProgramBusEntry.c_sign)
      refine ⟨ decoded_field h_data ProgramBusEntry.multiplicity, by rw [h_opcode]; exact h_opc,
        by rw [h_op_a]; exact regidx_reg_to_KB rd, by rw [h_op_b]; exact regidx_reg_to_KB rs1,
        by rw [h_op_c]; exact setWidth_signExtend_self imm (by norm_num) ⟩

    /-- Equivalence for LB (opcode 10, `instruction.LOAD` of width 1, sign-extended): for every
        `LB` instruction and address `addr` whose decoding (`Transpiler.transpile_op`, at
        multiplicity 1) is the row's Program message, Sail's step on that instruction equals the
        row's effect. The decoding fixes `addr` only modulo `2 ^ 32`, through the row's two 16-bit
        pc pieces. -/
    theorem equivalence_LB
      [Field ExtF]
      (air : Valid_CpuChip FKB ExtF)
      (row : ℕ)
      (h_row : row ≤ air.last_row)
      (h_all_wf : ∀ row ≤ air.last_row, bus_row_wf_asm (bus_row air row))
      (h_all_constraints : ∀ row ≤ air.last_row, CpuChip.Extraction.allHold air row)
      (pico_assumptions : pico_CpuChip_control_flow_assumptions air)
      {imm : BitVec 12} {rs1 rd : regidx} {addr : ℕ} {props : Prop}
      (h_decode : Transpiler.transpile_op (.LOAD (imm, rs1, rd, false, 1)) 1 addr =
        some (program_bus_entry air row, props))
      (h_bus_hypotheses :
        (operation_list_effect (CPU_bus_operations air row) state).hypotheses)
      (risc_v_assumptions : RISC_V_assumptions state mstatus pmaRegion misa mseccfg)
    :
      execute_instruction (instruction.LOAD (imm, rs1, rd, false, 1)) state =
        (operation_list_effect (CPU_bus_operations air row) state).state
    := by
      obtain ⟨ h_is_real, h_opc, rfl, rfl, rfl ⟩ :=
        load_decoded air row (h_all_constraints row h_row) h_decode
      have h_opcode : air.cols.instruction.opcode row 0 = 10 := by simpa using h_opc
      exact equivalence_LB_row air row @h_row @h_is_real @h_all_wf
        @h_all_constraints @pico_assumptions @h_opcode @h_bus_hypotheses @risc_v_assumptions

    /-- Equivalence for LH (opcode 11, `instruction.LOAD` of width 2, sign-extended): for every
        `LH` instruction and address `addr` whose decoding (`Transpiler.transpile_op`, at
        multiplicity 1) is the row's Program message, Sail's step on that instruction equals the
        row's effect. The decoding fixes `addr` only modulo `2 ^ 32`, through the row's two 16-bit
        pc pieces. -/
    theorem equivalence_LH
      [Field ExtF]
      (air : Valid_CpuChip FKB ExtF)
      (row : ℕ)
      (h_row : row ≤ air.last_row)
      (h_all_wf : ∀ row ≤ air.last_row, bus_row_wf_asm (bus_row air row))
      (h_all_constraints : ∀ row ≤ air.last_row, CpuChip.Extraction.allHold air row)
      (pico_assumptions : pico_CpuChip_control_flow_assumptions air)
      {imm : BitVec 12} {rs1 rd : regidx} {addr : ℕ} {props : Prop}
      (h_decode : Transpiler.transpile_op (.LOAD (imm, rs1, rd, false, 2)) 1 addr =
        some (program_bus_entry air row, props))
      (h_bus_hypotheses :
        (operation_list_effect (CPU_bus_operations air row) state).hypotheses)
      (risc_v_assumptions : RISC_V_assumptions state mstatus pmaRegion misa mseccfg)
    :
      execute_instruction (instruction.LOAD (imm, rs1, rd, false, 2)) state =
        (operation_list_effect (CPU_bus_operations air row) state).state
    := by
      obtain ⟨ h_is_real, h_opc, rfl, rfl, rfl ⟩ :=
        load_decoded air row (h_all_constraints row h_row) h_decode
      have h_opcode : air.cols.instruction.opcode row 0 = 11 := by simpa using h_opc
      exact equivalence_LH_row air row @h_row @h_is_real @h_all_wf
        @h_all_constraints @pico_assumptions @h_opcode @h_bus_hypotheses @risc_v_assumptions

    /-- Equivalence for LW (opcode 12, `instruction.LOAD` of width 4, sign-extended): for every
        `LW` instruction and address `addr` whose decoding (`Transpiler.transpile_op`, at
        multiplicity 1) is the row's Program message, Sail's step on that instruction equals the
        row's effect. The decoding fixes `addr` only modulo `2 ^ 32`, through the row's two 16-bit
        pc pieces. -/
    theorem equivalence_LW
      [Field ExtF]
      (air : Valid_CpuChip FKB ExtF)
      (row : ℕ)
      (h_row : row ≤ air.last_row)
      (h_all_wf : ∀ row ≤ air.last_row, bus_row_wf_asm (bus_row air row))
      (h_all_constraints : ∀ row ≤ air.last_row, CpuChip.Extraction.allHold air row)
      (pico_assumptions : pico_CpuChip_control_flow_assumptions air)
      {imm : BitVec 12} {rs1 rd : regidx} {addr : ℕ} {props : Prop}
      (h_decode : Transpiler.transpile_op (.LOAD (imm, rs1, rd, false, 4)) 1 addr =
        some (program_bus_entry air row, props))
      (h_bus_hypotheses :
        (operation_list_effect (CPU_bus_operations air row) state).hypotheses)
      (risc_v_assumptions : RISC_V_assumptions state mstatus pmaRegion misa mseccfg)
    :
      execute_instruction (instruction.LOAD (imm, rs1, rd, false, 4)) state =
        (operation_list_effect (CPU_bus_operations air row) state).state
    := by
      obtain ⟨ h_is_real, h_opc, rfl, rfl, rfl ⟩ :=
        load_decoded air row (h_all_constraints row h_row) h_decode
      have h_opcode : air.cols.instruction.opcode row 0 = 12 := by simpa using h_opc
      exact equivalence_LW_row air row @h_row @h_is_real @h_all_wf
        @h_all_constraints @pico_assumptions @h_opcode @h_bus_hypotheses @risc_v_assumptions

    /-- Equivalence for LBU (opcode 13, `instruction.LOAD` of width 1, zero-extended): for every
        `LBU` instruction and address `addr` whose decoding (`Transpiler.transpile_op`, at
        multiplicity 1) is the row's Program message, Sail's step on that instruction equals the
        row's effect. The decoding fixes `addr` only modulo `2 ^ 32`, through the row's two 16-bit
        pc pieces. -/
    theorem equivalence_LBU
      [Field ExtF]
      (air : Valid_CpuChip FKB ExtF)
      (row : ℕ)
      (h_row : row ≤ air.last_row)
      (h_all_wf : ∀ row ≤ air.last_row, bus_row_wf_asm (bus_row air row))
      (h_all_constraints : ∀ row ≤ air.last_row, CpuChip.Extraction.allHold air row)
      (pico_assumptions : pico_CpuChip_control_flow_assumptions air)
      {imm : BitVec 12} {rs1 rd : regidx} {addr : ℕ} {props : Prop}
      (h_decode : Transpiler.transpile_op (.LOAD (imm, rs1, rd, true, 1)) 1 addr =
        some (program_bus_entry air row, props))
      (h_bus_hypotheses :
        (operation_list_effect (CPU_bus_operations air row) state).hypotheses)
      (risc_v_assumptions : RISC_V_assumptions state mstatus pmaRegion misa mseccfg)
    :
      execute_instruction (instruction.LOAD (imm, rs1, rd, true, 1)) state =
        (operation_list_effect (CPU_bus_operations air row) state).state
    := by
      obtain ⟨ h_is_real, h_opc, rfl, rfl, rfl ⟩ :=
        load_decoded air row (h_all_constraints row h_row) h_decode
      have h_opcode : air.cols.instruction.opcode row 0 = 13 := by simpa using h_opc
      exact equivalence_LBU_row air row @h_row @h_is_real @h_all_wf
        @h_all_constraints @pico_assumptions @h_opcode @h_bus_hypotheses @risc_v_assumptions

    /-- Equivalence for LHU (opcode 14, `instruction.LOAD` of width 2, zero-extended): for every
        `LHU` instruction and address `addr` whose decoding (`Transpiler.transpile_op`, at
        multiplicity 1) is the row's Program message, Sail's step on that instruction equals the
        row's effect. The decoding fixes `addr` only modulo `2 ^ 32`, through the row's two 16-bit
        pc pieces. -/
    theorem equivalence_LHU
      [Field ExtF]
      (air : Valid_CpuChip FKB ExtF)
      (row : ℕ)
      (h_row : row ≤ air.last_row)
      (h_all_wf : ∀ row ≤ air.last_row, bus_row_wf_asm (bus_row air row))
      (h_all_constraints : ∀ row ≤ air.last_row, CpuChip.Extraction.allHold air row)
      (pico_assumptions : pico_CpuChip_control_flow_assumptions air)
      {imm : BitVec 12} {rs1 rd : regidx} {addr : ℕ} {props : Prop}
      (h_decode : Transpiler.transpile_op (.LOAD (imm, rs1, rd, true, 2)) 1 addr =
        some (program_bus_entry air row, props))
      (h_bus_hypotheses :
        (operation_list_effect (CPU_bus_operations air row) state).hypotheses)
      (risc_v_assumptions : RISC_V_assumptions state mstatus pmaRegion misa mseccfg)
    :
      execute_instruction (instruction.LOAD (imm, rs1, rd, true, 2)) state =
        (operation_list_effect (CPU_bus_operations air row) state).state
    := by
      obtain ⟨ h_is_real, h_opc, rfl, rfl, rfl ⟩ :=
        load_decoded air row (h_all_constraints row h_row) h_decode
      have h_opcode : air.cols.instruction.opcode row 0 = 14 := by simpa using h_opc
      exact equivalence_LHU_row air row @h_row @h_is_real @h_all_wf
        @h_all_constraints @pico_assumptions @h_opcode @h_bus_hypotheses @risc_v_assumptions

    /-- Equivalence for LWU (opcode 45, `instruction.LOAD` of width 4, zero-extended): for every
        `LWU` instruction and address `addr` whose decoding (`Transpiler.transpile_op`, at
        multiplicity 1) is the row's Program message, Sail's step on that instruction equals the
        row's effect. The decoding fixes `addr` only modulo `2 ^ 32`, through the row's two 16-bit
        pc pieces. -/
    theorem equivalence_LWU
      [Field ExtF]
      (air : Valid_CpuChip FKB ExtF)
      (row : ℕ)
      (h_row : row ≤ air.last_row)
      (h_all_wf : ∀ row ≤ air.last_row, bus_row_wf_asm (bus_row air row))
      (h_all_constraints : ∀ row ≤ air.last_row, CpuChip.Extraction.allHold air row)
      (pico_assumptions : pico_CpuChip_control_flow_assumptions air)
      {imm : BitVec 12} {rs1 rd : regidx} {addr : ℕ} {props : Prop}
      (h_decode : Transpiler.transpile_op (.LOAD (imm, rs1, rd, true, 4)) 1 addr =
        some (program_bus_entry air row, props))
      (h_bus_hypotheses :
        (operation_list_effect (CPU_bus_operations air row) state).hypotheses)
      (risc_v_assumptions : RISC_V_assumptions state mstatus pmaRegion misa mseccfg)
    :
      execute_instruction (instruction.LOAD (imm, rs1, rd, true, 4)) state =
        (operation_list_effect (CPU_bus_operations air row) state).state
    := by
      obtain ⟨ h_is_real, h_opc, rfl, rfl, rfl ⟩ :=
        load_decoded air row (h_all_constraints row h_row) h_decode
      have h_opcode : air.cols.instruction.opcode row 0 = 45 := by simpa using h_opc
      exact equivalence_LWU_row air row @h_row @h_is_real @h_all_wf
        @h_all_constraints @pico_assumptions @h_opcode @h_bus_hypotheses @risc_v_assumptions

    /-- Equivalence for LD (opcode 46, `instruction.LOAD` of width 8, no extension): for every
        `LD` instruction and address `addr` whose decoding (`Transpiler.transpile_op`, at
        multiplicity 1) is the row's Program message, Sail's step on that instruction equals the
        row's effect. The decoding fixes `addr` only modulo `2 ^ 32`, through the row's two 16-bit
        pc pieces. -/
    theorem equivalence_LD
      [Field ExtF]
      (air : Valid_CpuChip FKB ExtF)
      (row : ℕ)
      (h_row : row ≤ air.last_row)
      (h_all_wf : ∀ row ≤ air.last_row, bus_row_wf_asm (bus_row air row))
      (h_all_constraints : ∀ row ≤ air.last_row, CpuChip.Extraction.allHold air row)
      (pico_assumptions : pico_CpuChip_control_flow_assumptions air)
      {imm : BitVec 12} {rs1 rd : regidx} {addr : ℕ} {props : Prop}
      (h_decode : Transpiler.transpile_op (.LOAD (imm, rs1, rd, false, 8)) 1 addr =
        some (program_bus_entry air row, props))
      (h_bus_hypotheses :
        (operation_list_effect (CPU_bus_operations air row) state).hypotheses)
      (risc_v_assumptions : RISC_V_assumptions state mstatus pmaRegion misa mseccfg)
    :
      execute_instruction (instruction.LOAD (imm, rs1, rd, false, 8)) state =
        (operation_list_effect (CPU_bus_operations air row) state).state
    := by
      obtain ⟨ h_is_real, h_opc, rfl, rfl, rfl ⟩ :=
        load_decoded air row (h_all_constraints row h_row) h_decode
      have h_opcode : air.cols.instruction.opcode row 0 = 46 := by simpa using h_opc
      exact equivalence_LD_row air row @h_row @h_is_real @h_all_wf
        @h_all_constraints @pico_assumptions @h_opcode @h_bus_hypotheses @risc_v_assumptions

    /-- The load theorems' decoding hypothesis holds on every real row of a load opcode: there
        the Program table's promise (in `bus_row_wf_asm`) gives a load of the opcode's signedness
        and width and a 4-aligned address below `Transpiler.code_address_bound` whose decoding
        is the row's Program message. -/
    theorem load_decode_satisfiable
      [Field ExtF]
      (air : Valid_CpuChip FKB ExtF) (row : ℕ) {u : Bool} {wd : word_width} {opc : FKB}
      (h_is_real : air.cols.is_real row 0 = 1)
      (h_wf : bus_row_wf_asm (bus_row air row))
      (h_opcode : air.cols.instruction.opcode row 0 = opc)
      (h_wd : (u = false ∧ wd = 1 ∧ opc = 10) ∨ (u = true ∧ wd = 1 ∧ opc = 13) ∨
              (u = false ∧ wd = 2 ∧ opc = 11) ∨ (u = true ∧ wd = 2 ∧ opc = 14) ∨
              (u = false ∧ wd = 4 ∧ opc = 12) ∨ (u = true ∧ wd = 4 ∧ opc = 45) ∨
              (u = false ∧ wd = 8 ∧ opc = 46))
    :
      ∃ (imm : BitVec 12) (rs1 rd : regidx) (addr : ℕ) (props : Prop),
        addr % 4 = 0 ∧ addr < Transpiler.code_address_bound ∧
        Transpiler.transpile_op (.LOAD (imm, rs1, rd, u, wd)) 1 addr =
          some (program_bus_entry air row, props)
    := by
      obtain ⟨ instr, addr, props, h_al, h_lt, h_dec, h_from ⟩ :=
        program_bus_decoded air row @h_is_real @h_wf
      rw [h_opcode] at h_from
      rcases h_wd with ⟨ rfl, rfl, rfl ⟩ | ⟨ rfl, rfl, rfl ⟩ | ⟨ rfl, rfl, rfl ⟩ |
        ⟨ rfl, rfl, rfl ⟩ | ⟨ rfl, rfl, rfl ⟩ | ⟨ rfl, rfl, rfl ⟩ | ⟨ rfl, rfl, rfl ⟩ <;>
      · obtain ⟨ imm, rs1, rd, rfl ⟩ := h_from
        exact ⟨ imm, rs1, rd, addr, props, h_al, h_lt, h_dec ⟩

  end LOADS

end Equivalence
