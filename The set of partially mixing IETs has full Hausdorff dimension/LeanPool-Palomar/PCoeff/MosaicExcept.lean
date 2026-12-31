module

public import PCoeff.MosaicMean
public import PCoeff.MosaicTranslate

/-! # An error supported on the exceptional set -/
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


theorem except (hf : Measurable f) (hb : ∀ t, |f t| ≤ C) (hc : |c| ≤ C)
    (hg : MeasurableSet G) (he : ∀ t, t ∈ G → f t = c) (hd : 0 ≤ d) :
    |(∫ t in Ico 0 d, f t) - d * c| ≤ 2 * C * share Gᶜ (Ico 0 d) := by
  have hi : (∫ t in Ico 0 d, f t) - d * c =
      ∫ t in Ico 0 d ∩ Gᶜ, f t - c := by
    rw [← setIntegral_indicator hg.compl]
    have eq : Gᶜ.indicator (fun t ↦ f t - c) = fun t ↦ f t - c := by
      ext t
      by_cases ht : t ∈ G <;> simp [ht,he]
    rw [eq,integral_sub (integrable hf hb _ _)
      (integrable measurable_const (fun _ ↦ hc) _ _),setIntegral_const,smul_eq_mul,
      measureReal_def,Real.volume_Ico,sub_zero,ENNReal.toReal_ofReal hd]
  rw [hi,share,Set.inter_comm Gᶜ,← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const
    (measure_lt_top_mono Set.inter_subset_left measure_Ico_lt_top)
  intro t _
  rw [Real.norm_eq_abs,two_mul]
  exact (abs_sub _ _).trans (add_le_add (hb t) hc)

end Mosaic

end PMix.Fixed
