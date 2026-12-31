module

public import PCoeff.RainLeft

/-! # A point whose entire sample cannot stay ahead -/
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


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

namespace Rain
variable {F G : Set ℝ}


theorem lowest (T : ℝ → ℝ) (a b : ℝ) (n : ℕ) (hn : 0 < n) :
    ∃ m < n, T^[m] a ∉ ahead T n a b := by
  obtain ⟨m,hm,he⟩ := Finset.exists_min_image (Finset.range n) (fun j ↦ T^[j] a)
    ⟨0,Finset.mem_range.mpr hn⟩
  refine ⟨m,Finset.mem_range.mp hm,?_⟩
  change ¬ rank T n b (T^[m] a) < rank T n a (T^[m] a)
  apply not_lt.mpr
  apply Finset.sum_le_sum
  intro i hi
  have hh : T^[m] a ≤ T^[i] a := he i hi
  rw [probe,ite_eq_right hh.not_gt,probe]
  split <;> norm_num

theorem lift_pos (hp : p.Valid) (hx : ∀ i, 0 < x i) (ha : a ∈ base x)
    (hh : t ∈ ahead (p.iet x) n a b) : 0 < t := by
  by_contra! he
  apply (show rank (p.iet x) n b t < rank (p.iet x) n a t from hh).not_ge
  apply Finset.sum_le_sum
  intro i _
  have hm := (hp.iet_mapsTo hx).iterate i ha
  rw [probe,ite_eq_right (he.trans hm.1).not_gt,probe]
  split <;> norm_num

end Rain
end Harbor
end RankBand
end PMix.Fixed
