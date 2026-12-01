import PicoFV.Fundamentals.Word

set_option maxHeartbeats 1_000_000_000
set_option maxRecDepth 1_000_000

/-!
# MulGadget core schoolbook-multiplication identity

This file isolates `core_mul_64` — the heavy ℕ-arithmetic lemma at
the heart of the `MulGadget` proof — into its own compilation unit so
that the rest of `Spec/MulGadget.lean` typechecks quickly. Given 16
byte-level carry-propagation equations on 16-byte operands `bw`, `cw`,
it concludes that the 16-byte `prod` satisfies
`U128b.toBV prod = U128b.toBV bw * U128b.toBV cw`.
-/

namespace MulGadget.Spec

  /-- Schoolbook multiplication correctness on 16-byte operands. -/
  lemma core_mul_64
    (bw cw : U128b)
    (prod : U128b)
    (cy0 cy1 cy2 cy3 cy4 cy5 cy6 cy7
     cy8 cy9 cy10 cy11 cy12 cy13 cy14 cy15 : ℕ)
    -- Carry chain (schoolbook byte-multiplication).
    (h0 :  prod[0].toNat + cy0 * 256 =
             bw[0].toNat * cw[0].toNat)
    (h1 :  prod[1].toNat + cy1 * 256 =
             bw[0].toNat * cw[1].toNat + bw[1].toNat * cw[0].toNat + cy0)
    (h2 :  prod[2].toNat + cy2 * 256 =
             bw[0].toNat * cw[2].toNat + bw[1].toNat * cw[1].toNat +
             bw[2].toNat * cw[0].toNat + cy1)
    (h3 :  prod[3].toNat + cy3 * 256 =
             bw[0].toNat * cw[3].toNat + bw[1].toNat * cw[2].toNat +
             bw[2].toNat * cw[1].toNat + bw[3].toNat * cw[0].toNat + cy2)
    (h4 :  prod[4].toNat + cy4 * 256 =
             bw[0].toNat * cw[4].toNat + bw[1].toNat * cw[3].toNat +
             bw[2].toNat * cw[2].toNat + bw[3].toNat * cw[1].toNat +
             bw[4].toNat * cw[0].toNat + cy3)
    (h5 :  prod[5].toNat + cy5 * 256 =
             bw[0].toNat * cw[5].toNat + bw[1].toNat * cw[4].toNat +
             bw[2].toNat * cw[3].toNat + bw[3].toNat * cw[2].toNat +
             bw[4].toNat * cw[1].toNat + bw[5].toNat * cw[0].toNat + cy4)
    (h6 :  prod[6].toNat + cy6 * 256 =
             bw[0].toNat * cw[6].toNat + bw[1].toNat * cw[5].toNat +
             bw[2].toNat * cw[4].toNat + bw[3].toNat * cw[3].toNat +
             bw[4].toNat * cw[2].toNat + bw[5].toNat * cw[1].toNat +
             bw[6].toNat * cw[0].toNat + cy5)
    (h7 :  prod[7].toNat + cy7 * 256 =
             bw[0].toNat * cw[7].toNat + bw[1].toNat * cw[6].toNat +
             bw[2].toNat * cw[5].toNat + bw[3].toNat * cw[4].toNat +
             bw[4].toNat * cw[3].toNat + bw[5].toNat * cw[2].toNat +
             bw[6].toNat * cw[1].toNat + bw[7].toNat * cw[0].toNat + cy6)
    (h8 :  prod[8].toNat + cy8 * 256 =
             bw[0].toNat * cw[8].toNat + bw[1].toNat * cw[7].toNat +
             bw[2].toNat * cw[6].toNat + bw[3].toNat * cw[5].toNat +
             bw[4].toNat * cw[4].toNat + bw[5].toNat * cw[3].toNat +
             bw[6].toNat * cw[2].toNat + bw[7].toNat * cw[1].toNat +
             bw[8].toNat * cw[0].toNat + cy7)
    (h9 :  prod[9].toNat + cy9 * 256 =
             bw[0].toNat * cw[9].toNat + bw[1].toNat * cw[8].toNat +
             bw[2].toNat * cw[7].toNat + bw[3].toNat * cw[6].toNat +
             bw[4].toNat * cw[5].toNat + bw[5].toNat * cw[4].toNat +
             bw[6].toNat * cw[3].toNat + bw[7].toNat * cw[2].toNat +
             bw[8].toNat * cw[1].toNat + bw[9].toNat * cw[0].toNat + cy8)
    (h10 : prod[10].toNat + cy10 * 256 =
             bw[0].toNat * cw[10].toNat + bw[1].toNat * cw[9].toNat +
             bw[2].toNat * cw[8].toNat + bw[3].toNat * cw[7].toNat +
             bw[4].toNat * cw[6].toNat + bw[5].toNat * cw[5].toNat +
             bw[6].toNat * cw[4].toNat + bw[7].toNat * cw[3].toNat +
             bw[8].toNat * cw[2].toNat + bw[9].toNat * cw[1].toNat +
             bw[10].toNat * cw[0].toNat + cy9)
    (h11 : prod[11].toNat + cy11 * 256 =
             bw[0].toNat * cw[11].toNat + bw[1].toNat * cw[10].toNat +
             bw[2].toNat * cw[9].toNat + bw[3].toNat * cw[8].toNat +
             bw[4].toNat * cw[7].toNat + bw[5].toNat * cw[6].toNat +
             bw[6].toNat * cw[5].toNat + bw[7].toNat * cw[4].toNat +
             bw[8].toNat * cw[3].toNat + bw[9].toNat * cw[2].toNat +
             bw[10].toNat * cw[1].toNat + bw[11].toNat * cw[0].toNat + cy10)
    (h12 : prod[12].toNat + cy12 * 256 =
             bw[0].toNat * cw[12].toNat + bw[1].toNat * cw[11].toNat +
             bw[2].toNat * cw[10].toNat + bw[3].toNat * cw[9].toNat +
             bw[4].toNat * cw[8].toNat + bw[5].toNat * cw[7].toNat +
             bw[6].toNat * cw[6].toNat + bw[7].toNat * cw[5].toNat +
             bw[8].toNat * cw[4].toNat + bw[9].toNat * cw[3].toNat +
             bw[10].toNat * cw[2].toNat + bw[11].toNat * cw[1].toNat +
             bw[12].toNat * cw[0].toNat + cy11)
    (h13 : prod[13].toNat + cy13 * 256 =
             bw[0].toNat * cw[13].toNat + bw[1].toNat * cw[12].toNat +
             bw[2].toNat * cw[11].toNat + bw[3].toNat * cw[10].toNat +
             bw[4].toNat * cw[9].toNat + bw[5].toNat * cw[8].toNat +
             bw[6].toNat * cw[7].toNat + bw[7].toNat * cw[6].toNat +
             bw[8].toNat * cw[5].toNat + bw[9].toNat * cw[4].toNat +
             bw[10].toNat * cw[3].toNat + bw[11].toNat * cw[2].toNat +
             bw[12].toNat * cw[1].toNat + bw[13].toNat * cw[0].toNat + cy12)
    (h14 : prod[14].toNat + cy14 * 256 =
             bw[0].toNat * cw[14].toNat + bw[1].toNat * cw[13].toNat +
             bw[2].toNat * cw[12].toNat + bw[3].toNat * cw[11].toNat +
             bw[4].toNat * cw[10].toNat + bw[5].toNat * cw[9].toNat +
             bw[6].toNat * cw[8].toNat + bw[7].toNat * cw[7].toNat +
             bw[8].toNat * cw[6].toNat + bw[9].toNat * cw[5].toNat +
             bw[10].toNat * cw[4].toNat + bw[11].toNat * cw[3].toNat +
             bw[12].toNat * cw[2].toNat + bw[13].toNat * cw[1].toNat +
             bw[14].toNat * cw[0].toNat + cy13)
    (h15 : prod[15].toNat + cy15 * 256 =
             bw[0].toNat * cw[15].toNat + bw[1].toNat * cw[14].toNat +
             bw[2].toNat * cw[13].toNat + bw[3].toNat * cw[12].toNat +
             bw[4].toNat * cw[11].toNat + bw[5].toNat * cw[10].toNat +
             bw[6].toNat * cw[9].toNat + bw[7].toNat * cw[8].toNat +
             bw[8].toNat * cw[7].toNat + bw[9].toNat * cw[6].toNat +
             bw[10].toNat * cw[5].toNat + bw[11].toNat * cw[4].toNat +
             bw[12].toNat * cw[3].toNat + bw[13].toNat * cw[2].toNat +
             bw[14].toNat * cw[1].toNat + bw[15].toNat * cw[0].toNat + cy14)
  :
    U128b.toBV prod = U128b.toBV bw * U128b.toBV cw
  := by
    -- `prod` is below 2 ^ 128, so it suffices that both sides agree modulo 2 ^ 128,
    -- that is, in `ZMod (2 ^ 128)`.
    have hP := U128b.toNat_ub prod
    rw [← BitVec.toNat_inj, BitVec.toNat_mul, U128b.toBV_toNat, U128b.toBV_toNat,
      U128b.toBV_toNat, eq_comm, ← Nat.mod_eq_of_lt hP, ← ZMod.natCast_eq_natCast_iff']
    replace h0 := congrArg (Nat.cast : ℕ → ZMod (2 ^ 128)) h0
    replace h1 := congrArg (Nat.cast : ℕ → ZMod (2 ^ 128)) h1
    replace h2 := congrArg (Nat.cast : ℕ → ZMod (2 ^ 128)) h2
    replace h3 := congrArg (Nat.cast : ℕ → ZMod (2 ^ 128)) h3
    replace h4 := congrArg (Nat.cast : ℕ → ZMod (2 ^ 128)) h4
    replace h5 := congrArg (Nat.cast : ℕ → ZMod (2 ^ 128)) h5
    replace h6 := congrArg (Nat.cast : ℕ → ZMod (2 ^ 128)) h6
    replace h7 := congrArg (Nat.cast : ℕ → ZMod (2 ^ 128)) h7
    replace h8 := congrArg (Nat.cast : ℕ → ZMod (2 ^ 128)) h8
    replace h9 := congrArg (Nat.cast : ℕ → ZMod (2 ^ 128)) h9
    replace h10 := congrArg (Nat.cast : ℕ → ZMod (2 ^ 128)) h10
    replace h11 := congrArg (Nat.cast : ℕ → ZMod (2 ^ 128)) h11
    replace h12 := congrArg (Nat.cast : ℕ → ZMod (2 ^ 128)) h12
    replace h13 := congrArg (Nat.cast : ℕ → ZMod (2 ^ 128)) h13
    replace h14 := congrArg (Nat.cast : ℕ → ZMod (2 ^ 128)) h14
    replace h15 := congrArg (Nat.cast : ℕ → ZMod (2 ^ 128)) h15
    push_cast at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    simp only [U128b.toNat]
    push_cast
    -- The sum of `256 ^ k * hk` telescopes the carries away except `cy15 * 256 ^ 16`;
    -- what remains, with the product's high bytes, is a multiple of 2 ^ 128.
    linear_combination (norm := skip) -(h0 + 256 * h1 + 65536 * h2 + 16777216 * h3 +
      4294967296 * h4 + 1099511627776 * h5 + 281474976710656 * h6 + 72057594037927936 * h7 +
      18446744073709551616 * h8 + 4722366482869645213696 * h9 + 1208925819614629174706176 * h10 +
      309485009821345068724781056 * h11 + 79228162514264337593543950336 * h12 +
      20282409603651670423947251286016 * h13 + 5192296858534827628530496329220096 * h14 +
      1329227995784915872903807060280344576 * h15)
    ring_nf
    reduce_mod_char

end MulGadget.Spec
