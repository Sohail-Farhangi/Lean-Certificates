module

public import PCoeff.RankTrace

/-! # A common cut prohibits a positive discrepancy on the whole bridge -/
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


theorem obstruction (ha : T^[n] a = a-d) (hc : T^[m+1] a = c)
    (hi : Function.Injective (fun l : ℕ ↦ T^[l] (T a)))
    (hl : a-d < t) (hr : t ≤ a) (ht : rank T n a t = rank T n c t)
    (he : ∀ l < m, rank T n a (T^[l+1] a) + band a d (T^[l+1] a) <
      rank T n c (T^[l+1] a)) : False := by
  have hm : ∀ l < m, rank T m (T a) (T^[l] (T a)) < rank T m (T (a-d)) (T^[l] (T a)) := by
    intro l h
    have hp := delete_first ha hc (T^[l+1] a)
    rw [← Function.iterate_succ_apply]
    linarith only [hp,he l h]
  have hg := rank_compare hi hm t
  have hh := delete_first ha hc t
  rw [ht,band_on hl hr] at hh
  linarith only [hg,hh]

end RankBand

end PMix.Fixed
