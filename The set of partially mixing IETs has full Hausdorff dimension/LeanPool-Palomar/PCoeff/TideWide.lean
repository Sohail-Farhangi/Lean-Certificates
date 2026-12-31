module

public import PCoeff.TideRows
public import PCoeff.CutReduce

/-! # A wide label controls every other flag up to its own height -/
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

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Tide
open Prism

open Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}


theorem one_wide (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hz : product ℝ l *ᵥ z ∈ cone p) (ht : ∀ i, height p (product ℝ l *ᵥ z) i ≤ K)
    (hk : 0 ≤ K) (hg : rim p x f s ≤ |s|) (hi : |s| ≤ y i) (hj : |s| ≤ y j) :
    Reduced q y z |s| (K * volumeLoss p x f s) i j (Suspend.up q z i) (dn q z j) := by
  constructor
  · intro o ho
    simpa only [min_eq_right hi,add_sub_cancel_right] using
      (pair_rows h hp hw hz ht hk hg ho).1
  intro o ho
  simpa only [min_eq_right hj,add_sub_cancel_right] using
    (pair_rows h hp hw hz ht hk hg ho).2

end Tide
end RankBand
end PMix.Fixed
