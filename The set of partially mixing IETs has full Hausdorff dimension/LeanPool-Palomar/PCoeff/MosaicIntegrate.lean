module

public import PCoeff.MosaicMark

/-! # Integrating a piecewise constant mark -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}

variable {o : Fin k}

variable {u : List (Fin k)} {f g : ℝ → ℝ} {C : ℝ}


theorem integrable (hf : Measurable f) (hb : ∀ t, |f t| ≤ C) (a b : ℝ) :
    IntegrableOn f (Ico a b) := by
  have : IsFiniteMeasure (volume.restrict (Ico a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ico_lt_top⟩
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hb t)

theorem mark_integral (h : Rail p w) (hx : ∀ i, 0 < x i) (hz : z w = 0) :
    ∫ t in Ico 0 (period p w x), mark p x z t = z ⬝ᵥ x := by
  unfold mark
  rw [integral_finsetSum,dotProduct]
  · apply Finset.sum_congr rfl
    intro i _
    rw [setIntegral_indicator (show MeasurableSet (piece p.top x i) from measurableSet_Ico),
      setIntegral_const,smul_eq_mul]
    by_cases hi : i = w
    · simp [hi,hz]
    have hu : piece p.top x i ⊆ Ico 0 (period p w x) := fun _ ht ↦
      ⟨(position_nonneg _ _ hx).trans ht.1,ht.2.trans_le (h.small_end hx hi)⟩
    rw [inter_eq_self_of_subset_right hu,measureReal_def,piece,Real.volume_Ico,
      add_sub_cancel_left,ENNReal.toReal_ofReal (hx i).le,mul_comm]
  intro i _
  apply integrable (measurable_const.indicator measurableSet_Ico) (C := |z i|)
  intro t
  change |(piece p.top x i).indicator (fun _ ↦ z i) t| ≤ |z i|
  by_cases ht : t ∈ piece p.top x i <;> simp [ht]

end Mosaic

end PMix.Fixed
