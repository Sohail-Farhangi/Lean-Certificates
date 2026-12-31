module

public import PCoeff.RankBudget

/-! # A local obstruction at any two wide labels -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}


theorem Budget.rival (ht : Budget p x f s) (hx : ∀ i, 0 < x i) (hz : z ∈ cone p)
    (hs : s ≠ 0) (he : i ≠ j) (hi : |s| ≤ x i) (hj : |s| ≤ x j) :
    (min (Suspend.up p z i) (Suspend.up p z j) + min (dn p z i) (dn p z j)) *
      |s| ≤ height p z ⬝ᵥ x - value p x z f s := by
  rw [add_mul,le_sub_iff_add_le']
  exact (add_le_add le_rfl (add_le_add (compete ht.1 (abs_pos.mpr hs) hz.1 he hi hj)
    (compete ht.2 (abs_pos.mpr hs) hz.2 he hi hj))).trans_eq
      (weight_compl (meas_good ..) p hx z)

end RankBand

end PMix.Fixed
