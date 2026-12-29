import Percolator.Core.Audit.Positions

/-! # Issue #475: how far a cut side can push the margin of somebody who does nothing

The ceiling holds for every position in every state of the market. So it needs no induction over trades and takeovers,
only that the units of the position stay (`Never.PositionsGrowOnlyWithConsent`). -/
set_option autoImplicit false

namespace Percolator.Core.Proofs.CutSideCeiling

open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions

theorem divUp_mono {a b : Nat} (d : Nat) (h : a ≤ b) : divUp a d ≤ divUp b d := by
  unfold divUp
  split
  · exact Nat.zero_le _
  · split
    · omega
    · exact Nat.div_le_div_right (by omega)

/-- Rounded up, a position never stands for more contracts than its units. -/
theorem contractsUp_le_units (l : Rec.Leg) (m : Rec.Market) : contractsUp l m ≤ l.rawBasis.toNat := by
  unfold contractsUp
  dsimp only
  split
  · exact Nat.zero_le _
  split
  · exact Nat.le_refl _
  · unfold divUp
    split
    · exact Nat.zero_le _
    · refine Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ?_)
      have a := Nat.mul_le_mul_left l.rawBasis.toNat
        (show (sideContracts l m).toNat ≤ (sideUnits l m).toNat by omega)
      have b := Nat.mul_comm (sideUnits l m).toNat l.rawBasis.toNat
      rw [Nat.mul_succ]
      omega

/-- The first part of #475, for every state of the market. -/
theorem contracts_le_units (l : Rec.Leg) (m : Rec.Market) : contracts l m ≤ l.rawBasis.toNat := by
  unfold contracts
  split
  · exact Nat.le_refl _
  · rename_i cut
    have cut : ¬ (sideUnits l m).toNat ≤ (sideContracts l m).toNat :=
      fun h => cut (UInt64.le_iff_toNat_le.mpr h)
    have cut : (sideContracts l m).toNat ≤ (sideUnits l m).toNat := by omega
    exact Nat.div_le_of_le_mul (by
      rw [Nat.mul_comm (sideUnits l m).toNat]
      exact Nat.mul_le_mul_left _ cut)

/-- The margin of the same units at the same price on a side that was never cut. -/
def uncutMargin (l : Rec.Leg) (m : Rec.Market) (bps : UInt64) : Nat :=
  if l.rawBasis = 0 then 0 else
    max (divUp (divUp (l.rawBasis.toNat * m.markPrice.toNat) POS_SCALE.toNat * bps.toNat) BPS_DEN.toNat) m.minMm.toNat

/-- The second part of #475, with the cushion: the uncut margin plus one for every started 2,000,000 units. -/
theorem margin_ceiling (l : Rec.Leg) (m : Rec.Market) (bps : UInt64) :
    marginNeeded l m bps ≤ uncutMargin l m bps + divUp l.rawBasis.toNat 2_000_000 := by
  have n := contractsUp_le_units l m
  have v := divUp_mono POS_SCALE.toNat (Nat.mul_le_mul_right m.markPrice.toNat n)
  have b := divUp_mono BPS_DEN.toNat (Nat.mul_le_mul_right bps.toNat v)
  have c := divUp_mono 2_000_000 n
  unfold marginNeeded uncutMargin
  dsimp only
  split
  · exact Nat.zero_le _
  split
  · omega
  · omega

/-- Without the cushion it is false: 2 coins at a price of 100, 5% margin, on a side that lost one unit of 10,000,000.
The position still stands for all its units, rounded up, and needs 10,000,001 instead of 10,000,000. -/
theorem without_cushion_false (l₀ : Rec.Leg) (m₀ : Rec.Market) :
    let l := { l₀ with side := SIDE_LONG, rawBasis := 2_000_000 }
    let m := { m₀ with
      oiLong := 9_999_999, rawBasisLong := 10_000_000, markPrice := 100_000_000, mmBps := 500, minMm := 0 }
    mm l m = 10_000_001 ∧
    marginNeeded l { m with oiLong := l.rawBasis, rawBasisLong := l.rawBasis } m.mmBps = 10_000_000 := by
  refine ⟨?_, ?_⟩ <;>
    simp [mm, marginNeeded, contractsUp, sideContracts, sideUnits, divUp, POS_SCALE, BPS_DEN, SIDE_LONG]

end Percolator.Core.Proofs.CutSideCeiling

#print axioms Percolator.Core.Proofs.CutSideCeiling.contracts_le_units
#print axioms Percolator.Core.Proofs.CutSideCeiling.margin_ceiling
#print axioms Percolator.Core.Proofs.CutSideCeiling.without_cushion_false
