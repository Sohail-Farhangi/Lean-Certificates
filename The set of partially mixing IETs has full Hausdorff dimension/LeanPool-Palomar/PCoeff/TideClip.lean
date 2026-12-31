module

public import PCoeff.TideKnot
public import PCoeff.CutClip

/-! # A top-row bound at every real cutoff, without controlling any taller flags -/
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


theorem Report.clipped (hr : Report p q l x y z K |s|) (h : Walk p l q)
    (hp : p.Valid) (hw : Widths l x y) (hk : 0 < K) (ha : 0 ≤ a) (f : Fin k → ℝ) :
    billRow y (RankBand.clipped (Suspend.up q z) a) |s| ≤
      K * volumeLoss p x f s + a * rim p x f s := by
  unfold Report at hr
  choose g hm hs ht using hr
  have hb := interpolate Finset.univ (fun i ↦ g i+1) (fun i ↦ min (y i) |s|)
    (collection h hp hw g hm hs f Finset.univ) (div_nonneg ha hk.le)
  have he := mul_le_mul_of_nonneg_right hb hk.le
  rw [add_mul,mul_right_comm (a / K),div_mul_cancel₀ a hk.ne',
    mul_comm (volumeLoss ..), Finset.sum_mul] at he
  unfold billRow RankBand.clipped
  refine le_trans (Finset.sum_le_sum (fun i _ ↦ ?_)) he
  rw [mul_right_comm, min_mul_of_nonneg _ _ hk.le,div_mul_cancel₀ a hk.ne',Nat.cast_add,
    Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (min_le_min (ht i) le_rfl)
    (le_min ((h.width_iff.mp hw).1 _).le (abs_nonneg _))

end Tide
end RankBand
end PMix.Fixed
