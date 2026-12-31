module

public import PCoeff.ThornStrips
public import PCoeff.TideClip

/-! # A two-parameter estimate on the upward flags of any cut -/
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


theorem Report.estimate (hr : Report p q l x y z K s) (h : Walk p l q)
    (hp : p.Valid) (hw : Widths l x y) (hk : 0 ≤ K) (hs : 0 ≤ s) (n : ℕ) :
    billRow y (RankBand.clipped (Suspend.up q z) (n*K)) s ≤
      volume.real (sweep (p.iet x) (base x) (near p x s) n) * K := by
  unfold Report at hr
  choose g hm ht hu using hr
  have he := mul_le_mul_of_nonneg_right
    (measure_strips h hp hw g hm ht hs Finset.univ n) hk
  rw [Finset.sum_mul] at he
  unfold billRow RankBand.clipped
  refine le_trans (Finset.sum_le_sum (fun i _ ↦ ?_)) he
  rw [mul_right_comm,Nat.cast_min,min_mul_of_nonneg _ _ hk,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (min_le_min (hu i) le_rfl)
    (le_min ((h.width_iff.mp hw).1 _).le hs)

end Tide
end RankBand
end PMix.Fixed
