module

public import PCoeff.MistMissing

/-! # Two wide labels of the same row compete for one prefix budget -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}


theorem compete (hh : heads G A x d ≤ d) (hd : 0 < d) (hz : ∀ i, 0 ≤ z i)
    (he : i ≠ j) (hi : d ≤ x i) (hj : d ≤ x j) :
    min (z i) (z j) * d ≤ tally Gᶜ A x z := by
  have hm := (two_le (fun m ↦ headMass G A x m d) (fun _ ↦ measureReal_nonneg) he).trans hh
  have ha := head_deficit (A:=A) hd.le (hd.trans_le hi) G
  have hb := head_deficit (A:=A) hd.le (hd.trans_le hj) G
  rw [min_eq_right hi] at ha
  rw [min_eq_right hj] at hb
  have hc : d ≤ share Gᶜ (piece A x i) + share Gᶜ (piece A x j) := by linarith
  refine (mul_le_mul_of_nonneg_left hc (le_min (hz i) (hz j))).trans ?_
  rw [mul_add]
  exact (add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) measureReal_nonneg)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) measureReal_nonneg)).trans
    (two_le (fun m ↦ z m * share Gᶜ (piece A x m))
      (fun m ↦ mul_nonneg (hz m) measureReal_nonneg) he)

end Strand

end Hinge

end Prism
end PMix.Fixed
