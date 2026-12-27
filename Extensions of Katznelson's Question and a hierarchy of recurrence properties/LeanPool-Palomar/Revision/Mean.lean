module
public import Revision.Averages
public import Katznelson.Shifted

/-! Uniform bounds for finite averages, including nested and integral comparisons. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sampler
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory


variable {m : ℕ} {ε c : ℝ}

theorem mean_const (hm : 0 < m) (d : ℝ) : mean (fun _ : Fin m => d) = d := by
  simp only [mean,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem mean_close (hm : 0 < m) (f g : Fin m → ℝ) (h : ∀ i, |f i - g i| ≤ ε) :
    |mean f - mean g| ≤ ε := by
  have hs : mean (fun _ : Fin m => ε) = ε := mean_const hm ε
  refine le_trans ?_ hs.le
  unfold mean
  rw [← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans <| sum_le_sum fun i _ => ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/(m:ℝ))]
  exact mul_le_mul_of_nonneg_left (h _) (by positivity)

theorem mean_bound (hm : 0 < m) (f : Fin m → ℝ) (h : ∀ i, |f i - c| ≤ ε) :
    |mean f - c| ≤ ε := by
  simpa only [mean_const hm] using mean_close hm f (fun _ => c) h

theorem mean_swap {n : ℕ} (f : Fin m → Fin n → ℝ) :
    mean (fun i => mean (f i)) = mean (fun j => mean (fun i => f i j)) := by
  simp only [mean,mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

theorem integral_bound {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (h : ∀ x, |f x - c| ≤ ε) (hf : Integrable f μ) :
    |(∫ x, f x ∂μ) - c| ≤ ε := by
  have hb (x : X) : f x ≤ c + ε := by linarith [(abs_le.mp (h x)).2]
  have ha (x : X) : c - ε ≤ f x := by linarith [(abs_le.mp (h x)).1]
  have h₁ := integral_mono (integrable_const _) hf ha
  have h₂ := integral_mono hf (integrable_const _) hb
  simp only [integral_const,probReal_univ,one_smul] at h₁ h₂
  rw [abs_le]; constructor <;> linarith

theorem integral_mean {X : Type} [MeasurableSpace X] {μ : Measure X}
    (f : Fin m → X → ℝ) (hf : ∀ i, Integrable (f i) μ) :
    (∫ x, mean (fun i => f i x) ∂μ) = mean (fun i => ∫ x, f i x ∂μ) := by
  unfold mean
  rw [integral_finsetSum _ fun i _ => (hf i).const_mul _]
  simp_rw [integral_const_mul]

instance : Drive.TwoSided Spin :=
  ⟨FiniteRotation.spin_left,fun a b c => FiniteRotation.spin_right b c a⟩

end Katznelson.Sampler
end
