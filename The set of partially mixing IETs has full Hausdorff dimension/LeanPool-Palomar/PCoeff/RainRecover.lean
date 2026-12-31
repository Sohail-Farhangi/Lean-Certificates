module

public import PCoeff.RainJoint
public import PCoeff.RainLeft

/-! # Comparison sets of the same measure agree up to all positive endpoints -/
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


theorem left_ahead (T : ℝ → ℝ) (n : ℕ) (a b t : ℝ) :
    ∃ c < t, ∀ u ∈ Ioc c t, (u ∈ ahead T n a b ↔ t ∈ ahead T n a b) := by
  obtain ⟨r,hr,he⟩ := left_rank T n a t
  obtain ⟨s,hs,hg⟩ := left_rank T n b t
  refine ⟨max r s,max_lt hr hs,?_⟩
  rintro u ⟨hu,ht⟩
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hu
  simp only [ahead,Set.mem_ofPred_eq,he u ⟨ha,ht⟩,hg u ⟨hb,ht⟩]

theorem recover (h : ahead T n a b ⊆ ahead T n c d)
    (he : volume (ahead T n c d ∩ base x) = volume (ahead T n a b ∩ base x))
    (ht : t ∈ base x) (ht₀ : 0 < t) (hg : t ∈ ahead T n c d) : t ∈ ahead T n a b := by
  have hn : volume ((ahead T n c d ∩ base x) \ (ahead T n a b ∩ base x)) = 0 := by
    rw [measure_sdiff (inter_subset_inter h (Subset.refl _))
      ((ahead_meas ..).inter (show MeasurableSet (base x) from measurableSet_Ico)).nullMeasurableSet
      (measure_ne_top_of_subset inter_subset_right (finite_base x)),he,tsub_self]
  by_contra hh
  obtain ⟨r,hr,h₁⟩ := left_ahead T n a b t
  obtain ⟨s,hs,h₂⟩ := left_ahead T n c d t
  have hm : volume (Ioc (max (max r s) 0) t) = 0 := by
    refine measure_mono_null ?_ hn
    rintro u ⟨hu,hu'⟩
    obtain ⟨hu,hu₀⟩ := max_lt_iff.mp hu
    obtain ⟨h₁',h₂'⟩ := max_lt_iff.mp hu
    exact ⟨⟨(h₂ u ⟨h₂',hu'⟩).mpr hg,hu₀.le,hu'.trans_lt ht.2⟩,
      fun he' ↦ hh ((h₁ u ⟨h₁',hu'⟩).mp he'.1)⟩
  rw [Real.volume_Ioc] at hm
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt (max_lt hr hs) ht₀))).ne' hm

end Rain
end Harbor
end RankBand
end PMix.Fixed
