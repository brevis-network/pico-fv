import PicoFV.RV64IM.RVSail.Opcodes.add
import PicoFV.RV64IM.RVSail.Opcodes.addi
import PicoFV.RV64IM.RVSail.Opcodes.auipc
import PicoFV.RV64IM.RVSail.Opcodes.beq
import PicoFV.RV64IM.RVSail.Opcodes.bge
import PicoFV.RV64IM.RVSail.Opcodes.bgeu
import PicoFV.RV64IM.RVSail.Opcodes.blt
import PicoFV.RV64IM.RVSail.Opcodes.bltu
import PicoFV.RV64IM.RVSail.Opcodes.bne
import PicoFV.RV64IM.RVSail.Opcodes.addiw
import PicoFV.RV64IM.RVSail.Opcodes.addw
import PicoFV.RV64IM.RVSail.Opcodes.and
import PicoFV.RV64IM.RVSail.Opcodes.andi
import PicoFV.RV64IM.RVSail.Opcodes.div
import PicoFV.RV64IM.RVSail.Opcodes.divu
import PicoFV.RV64IM.RVSail.Opcodes.divuw
import PicoFV.RV64IM.RVSail.Opcodes.divw
import PicoFV.RV64IM.RVSail.Opcodes.fence
import PicoFV.RV64IM.RVSail.Opcodes.jal
import PicoFV.RV64IM.RVSail.Opcodes.jalr
import PicoFV.RV64IM.RVSail.Opcodes.lui
import PicoFV.RV64IM.RVSail.Opcodes.mul
import PicoFV.RV64IM.RVSail.Opcodes.mulh
import PicoFV.RV64IM.RVSail.Opcodes.mulhsu
import PicoFV.RV64IM.RVSail.Opcodes.mulhu
import PicoFV.RV64IM.RVSail.Opcodes.mulw
import PicoFV.RV64IM.RVSail.Opcodes.or
import PicoFV.RV64IM.RVSail.Opcodes.ori
import PicoFV.RV64IM.RVSail.Opcodes.rem
import PicoFV.RV64IM.RVSail.Opcodes.remu
import PicoFV.RV64IM.RVSail.Opcodes.remuw
import PicoFV.RV64IM.RVSail.Opcodes.remw
import PicoFV.RV64IM.RVSail.Opcodes.sll
import PicoFV.RV64IM.RVSail.Opcodes.slli
import PicoFV.RV64IM.RVSail.Opcodes.slliw
import PicoFV.RV64IM.RVSail.Opcodes.sllw
import PicoFV.RV64IM.RVSail.Opcodes.slt
import PicoFV.RV64IM.RVSail.Opcodes.slti
import PicoFV.RV64IM.RVSail.Opcodes.sltiu
import PicoFV.RV64IM.RVSail.Opcodes.sltu
import PicoFV.RV64IM.RVSail.Opcodes.sra
import PicoFV.RV64IM.RVSail.Opcodes.srai
import PicoFV.RV64IM.RVSail.Opcodes.sraiw
import PicoFV.RV64IM.RVSail.Opcodes.sraw
import PicoFV.RV64IM.RVSail.Opcodes.srl
import PicoFV.RV64IM.RVSail.Opcodes.srli
import PicoFV.RV64IM.RVSail.Opcodes.srliw
import PicoFV.RV64IM.RVSail.Opcodes.srlw
import PicoFV.RV64IM.RVSail.Opcodes.sub
import PicoFV.RV64IM.RVSail.Opcodes.subw
import PicoFV.RV64IM.RVSail.Opcodes.xor
import PicoFV.RV64IM.RVSail.Opcodes.xori

/-!
# The Sail lemmas of the RV64IM opcodes other than the loads and stores

The lemmas of the load opcodes (`lb` … `ld`) and the store opcodes (`sb` … `sd`) are imported by
`Equivalence/LoadLB.lean` … `Equivalence/LoadLD.lean` (one opcode each) and
`Equivalence/Stores.lean`, the only files that use them.
-/
