module

public import IET.MassHaarMatrix
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Assembling the phase estimates on product spaces -/

@[expose] public section
noncomputable section
namespace IET.Mass

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

variable {Z X ι : Type*} [MeasurableSpace Z] [MeasurableSpace X]
  {η : Measure Z} {m : Measure X} [IsProbabilityMeasure η] [IsProbabilityMeasure m]

/-- An exact positive second moment in almost every fibre forces
integrability on the product, including first moment integrability. -/
theorem product_upper {f : ℕ → Z × X → ℝ} {d : ℝ} (hd : 0 < d)
    (hm : ∀ n, Measurable (f n))
    (h₂ : ∀ n, ∀ᵐ z ∂η, (∫ x, f n (z, x) ^ 2 ∂m) = d) :
    (∀ n, Integrable (f n) (η.prod m)) ∧
    (∀ n, Integrable (fun p => f n p ^ 2) (η.prod m)) ∧
    (∀ n, (∫ p, f n p ^ 2 ∂η.prod m) = d) := by
  have hs (n : ℕ) : Integrable (fun p => f n p ^ 2) (η.prod m) := by
    apply (integrable_prod_iff ((hm n).pow_const 2).aestronglyMeasurable).mpr
    constructor
    · filter_upwards [h₂ n] with z hz
      by_contra h
      exact hd.ne ((integral_undef h).symm.trans hz)
    · apply (integrable_const d).congr
      filter_upwards [h₂ n] with z hz
      simp only [Real.norm_of_nonneg (sq_nonneg _), hz]
  have hi (n : ℕ) : Integrable (f n) (η.prod m) := by
    apply ((integrable_const (1 : ℝ)).add (hs n)).mono' (hm n).aestronglyMeasurable
    refine .of_forall fun p => ?_
    change ‖f n p‖ ≤ 1 + f n p ^ 2
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (1 - |f n p|), sq_abs (f n p)]
  refine ⟨hi, hs, ?_⟩
  intro n
  rw [integral_prod _ (hs n), integral_congr_ae (h₂ n)]
  simp

theorem product_moments {f : ℕ → Z × X → ℝ} {d : ℝ} (hd : 0 < d)
    (hm : ∀ n, Measurable (f n))
    (h₂ : ∀ n, ∀ᵐ z ∂η, (∫ x, f n (z, x) ^ 2 ∂m) = d)
    (h₁ : ∀ᵐ z ∂η, ∃ a : ℝ, 0 < a ∧ ∀ n, a ≤ ∫ x, f n (z, x) ∂m) :
    (∀ n, Integrable (f n) (η.prod m)) ∧
    (∀ n, Integrable (fun p => f n p ^ 2) (η.prod m)) ∧
    (∀ n, (∫ p, f n p ^ 2 ∂η.prod m) = d) ∧
    (∃ a : ℝ, 0 < a ∧ ∀ n, a ≤ ∫ p, f n p ∂η.prod m) := by
  obtain ⟨hi, hs, he⟩ := product_upper hd hm h₂
  refine ⟨hi, hs, he, ?_⟩
  · obtain ⟨a, ha, hl⟩ := global_lower (fun n => (hi n).integral_prod_left) h₁
    exact ⟨a, ha, fun n => (hl n).trans_eq (integral_prod _ (hi n)).symm⟩

variable [Fintype ι]

theorem frob_measurable {F : X → Matrix ι ι ℂ} (hm : ∀ i j, Measurable (fun x => F x i j)) :
    Measurable (fun x => frob (F x)) := by
  unfold frob
  fun_prop

/-- Version of the adjoint estimate with the actual gauged matrices.
The auxiliary variables, including the adjoint vectors, are local to
this one point of the base. -/
theorem normalized_lower (B : ℕ → X → Matrix ι ι ℂ)
    (k : ι → Lp ℂ 2 m) (kn : ℕ → ι → Lp ℂ 2 m)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n)
    {w : ℕ → ι → ℝ} {v : ι → ℝ} {δ C : ℝ} (hv : ∀ i, 0 < v i)
    (hδ : 0 < δ) (hw : ∀ n i j, δ * v i ≤ w n j)
    (hk : ∃ i, k i ≠ 0)
    (he : ∀ n, ∀ᵐ x ∂m, ∀ i, k i x = ∑ j, conj (B n x j i) * kn n j x)
    (hkn : ∀ n, b n * ∑ j, ‖kn n j‖ ^ 2 ≤ C)
    (hi : ∀ n, Integrable (fun x => frob (normalized (B n x) (w n) v (b n))) m) :
    ∃ a : ℝ, 0 < a ∧ ∀ n, a ≤ ∫ x, frob (normalized (B n x) (w n) v (b n)) ∂m := by
  have hpos (n : ℕ) (j : ι) : 0 ≤ w n j := (mul_pos hδ (hv j)).le.trans (hw n j j)
  have heq (n : ℕ) (x : X) := frob_normalized (B n x) (hpos n)
    (fun i => (hv i).le) (hb n).le
  simp_rw [heq] at hi ⊢
  exact adjoint_lower B k kn hb hv hδ hw hk he hkn hi

end IET.Mass
end
