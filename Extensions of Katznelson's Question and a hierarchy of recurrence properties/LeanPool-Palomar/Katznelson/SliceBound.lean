module
public import Katznelson.Aligned

/-! Integrate through the discrete–Haar coupling.
All exceptional masses are joint masses. -/
@[expose] public section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin
open MeasureTheory Finset
open scoped ENNReal

variable {m : ℕ} {δ α ε B : ℝ}

theorem slice_bound (μ : Measure Spin) [IsFiniteMeasure μ] (x : Spin) (v : ℝ)
    (F : Spin → ℝ) (hf : Continuous F) (hv : |v| ≤ B) (hb : ∀ y, |F y| ≤ B)
    (he : 0 ≤ ε) (hg : ∀ y, dist x y < δ → |v - F y| ≤ ε) :
    |μ.real Set.univ*v - ∫ y, F y ∂μ| ≤
      μ.real Set.univ*ε + μ.real {y | δ ≤ dist x y}*(2*B) := by
  let S := {y | δ ≤ dist x y}
  have hs : MeasurableSet S := (isClosed_le continuous_const
    (continuous_const.dist continuous_id)).measurableSet
  have hi : Integrable F μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl : ∀ y, |v-F y| ≤ ε + S.indicator (fun _ => 2*B) y := by
    intro y
    by_cases h : y ∈ S
    · rw [Set.indicator_of_mem h]
      linarith [abs_sub v (F y),hb y]
    rw [Set.indicator_of_notMem h,add_zero]
    exact hg y (not_le.mp h)
  have ht := abs_integral_le_integral_abs.trans
    (integral_mono (((integrable_const v).sub hi).abs)
      ((integrable_const ε).add ((integrable_const (2*B)).indicator hs)) hl)
  change |∫ y, v - F y ∂μ| ≤ ∫ y, ε + S.indicator (fun _ => 2*B) y ∂μ at ht
  simp only [integral_sub (integrable_const _) hi,integral_add (integrable_const _)
    ((integrable_const _).indicator hs),integral_const,integral_indicator_const _ hs,
    smul_eq_mul] at ht
  exact ht

def mean (v : Fin m → ℝ) := ∑ l, (1/(m:ℝ))*v l

theorem coupled_bound (hm : 0 < m) {f : Fin m → Spin}
    (hc : Spacer.Coupled Spacer.law f δ α)
    (v : Fin m → ℝ) (F : Spin → ℝ) (hf : Continuous F)
    (hv : ∀ l, |v l| ≤ B) (hb : ∀ y, |F y| ≤ B) (he : 0 ≤ ε)
    (hg : ∀ l y, dist (f l) y < δ → |v l - F y| ≤ ε) :
    |mean v - ∫ y, F y ∂Spacer.law| ≤ ε + α*(2*B) := by
  obtain ⟨K,hK,hmass,hsum,hbad⟩ := hc
  have hB := (abs_nonneg _).trans (hb 1)
  have hi (l : Fin m) : Integrable F (K l) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [mean,← hsum,integral_finsetSum_measure (fun l _ => hi l),← sum_sub_distrib]
  have ht (l : Fin m) := slice_bound (K l) _ _ F hf (hv l) hb he (hg l)
  simp_rw [hmass] at ht
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun i _ => ht i)).trans
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_assoc,mul_one_div,div_self (by positivity),one_mul,← sum_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hbad.le (by positivity))

end Katznelson.Tower
end
