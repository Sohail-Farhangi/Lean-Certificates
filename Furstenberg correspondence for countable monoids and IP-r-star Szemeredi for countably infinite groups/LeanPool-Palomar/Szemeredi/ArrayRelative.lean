module
public import Szemeredi.Cube
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Conditional independence of array fields

The distinguished node has field m. The tests in r include the parents p.
The projection identity is equivalent to vanishing of the centered moments
on generating pi-systems. Neither the space nor the fields need be complete.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds

variable {Ω : Type*} {m p r : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
  {A B : Set Ω}

/-- The conditional projection of the node given all the testing fields
uses only the strict parent fields. -/
def RelativeTo (μ : Measure Ω) (m r p : MeasurableSpace Ω) : Prop :=
  ∀ A, MeasurableSet[m] A → μ[A.indicator (1 : Ω → ℝ) | r] =ᵐ[μ]
    μ[A.indicator (1 : Ω → ℝ) | p]

abbrev bit (A : Set Ω) : Ω → ℝ := A.indicator 1

def residual (μ : Measure Ω) (p : MeasurableSpace Ω) (A : Set Ω) : Ω → ℝ :=
  bit A - μ[bit A | p]

omit m₀ in
theorem bit_bounds (A : Set Ω) (x : Ω) : 0 ≤ bit A x ∧ bit A x ≤ 1 := by
  by_cases h : x ∈ A <;> simp [bit, h]

omit m₀ in
theorem abs_bit_le (A : Set Ω) (x : Ω) : |bit A x| ≤ 1 :=
  (abs_of_nonneg (bit_bounds A x).1).trans_le (bit_bounds A x).2

variable [IsProbabilityMeasure μ]

theorem integrable_bit (hA : MeasurableSet A) : Integrable (bit A) μ :=
  (integrable_const (1 : ℝ)).indicator hA

omit [IsProbabilityMeasure μ] in
theorem measurable_residual (hp : p ≤ m) (hA : MeasurableSet[m] A) :
    Measurable[m] (residual μ p A) := by
  unfold residual bit
  exact (measurable_const.indicator hA).sub
    (stronglyMeasurable_condExp.measurable.mono hp le_rfl)

theorem integrable_residual (hA : MeasurableSet A) : Integrable (residual μ p A) μ :=
  (integrable_bit hA).sub integrable_condExp

theorem residual_bounded (hp : p ≤ m₀) (hA : MeasurableSet A) :
    ∀ᵐ x ∂μ, |residual μ p A x| ≤ 1 := by
  have hn : 0 ≤ᵐ[μ] μ[bit A | p] := condExp_nonneg (Eventually.of_forall fun x => (bit_bounds A x).1)
  have hu : μ[bit A | p] ≤ᵐ[μ] μ[fun _ => (1 : ℝ) | p] :=
    condExp_mono (integrable_bit hA) (integrable_const _) (Eventually.of_forall fun x =>
      (bit_bounds A x).2)
  rw [condExp_const hp] at hu
  filter_upwards [hn, hu] with x hx hy
  change 0 ≤ μ[bit A | p] x at hx
  change μ[bit A | p] x ≤ 1 at hy
  rw [residual, Pi.sub_apply, abs_le]
  constructor <;> linarith [(bit_bounds A x).1, (bit_bounds A x).2]

theorem setIntegral_residual_parent (hp : p ≤ m₀) (hA : MeasurableSet A)
    (hB : MeasurableSet[p] B) : (∫ x in B, residual μ p A x ∂μ) = 0 := by
  rw [residual, integral_sub' (integrable_bit hA).integrableOn integrable_condExp.integrableOn,
    setIntegral_condExp hp (integrable_bit hA) hB, sub_self]

theorem RelativeTo.centered (h : RelativeTo μ m r p) (hm : m ≤ m₀) (hr : r ≤ m₀)
    (hA : MeasurableSet[m] A) : μ[residual μ p A | r] =ᵐ[μ] 0 := by
  have he := h A hA
  have hi := integrable_bit (μ := μ) (hm A hA)
  have hc := condExp_sub (m := r) hi
    (show Integrable μ[bit A | p] μ from integrable_condExp)
  refine hc.trans ?_
  have h₂ := condExp_congr_ae (m := r) he.symm
  rw [condExp_of_stronglyMeasurable hr stronglyMeasurable_condExp integrable_condExp] at h₂
  filter_upwards [h₂] with x hx
  exact sub_eq_zero.mpr hx.symm

theorem RelativeTo.setIntegral_residual (h : RelativeTo μ m r p) (hm : m ≤ m₀) (hr : r ≤ m₀)
    (hA : MeasurableSet[m] A) (hB : MeasurableSet[r] B) :
    (∫ x in B, residual μ p A x ∂μ) = 0 := by
  rw [← setIntegral_condExp hr (integrable_residual (hm A hA)) hB]
  exact (integral_congr_ae (ae_restrict_of_ae (h.centered hm hr hA))).trans (integral_zero _ _)

theorem RelativeTo.integral_mul (h : RelativeTo μ m r p) (hm : m ≤ m₀) (hr : r ≤ m₀)
    (hA : MeasurableSet[m] A) {g : Ω → ℝ} (hg : Measurable[r] g)
    (hi : Integrable (residual μ p A * g) μ) :
    (∫ x, residual μ p A x * g x ∂μ) = 0 := by
  change (∫ x, (residual μ p A * g) x ∂μ) = 0
  rw [← integral_condExp hr]
  have he := condExp_mul_of_stronglyMeasurable_right hg.stronglyMeasurable hi
    (integrable_residual (hm A hA))
  have hz : μ[residual μ p A * g | r] =ᵐ[μ] 0 := by
    filter_upwards [he, h.centered hm hr hA] with x hx hy
    rw [hx, Pi.mul_apply, hy, Pi.zero_apply, zero_mul]
  exact (integral_congr_ae hz).trans (integral_zero _ _)

omit [IsProbabilityMeasure μ] in
theorem extend_zero {𝒞 : Set (Set Ω)} (hr : r ≤ m₀) (he : r = generateFrom 𝒞)
    (hc : IsPiSystem 𝒞) {f : Ω → ℝ} (hf : Integrable f μ) (hz : (∫ x, f x ∂μ) = 0)
    (ht : ∀ B ∈ 𝒞, (∫ x in B, f x ∂μ) = 0) :
    ∀ B, MeasurableSet[r] B → (∫ x in B, f x ∂μ) = 0 := by
  refine induction_on_inter (C := fun B _ => (∫ x in B, f x ∂μ) = 0) he hc (by simp) ht ?_ ?_
  · intro B hB ih
    rw [setIntegral_compl (hr _ hB) hf, ih, hz, sub_zero]
  · intro D hd hm ih
    rw [integral_iUnion (fun i => hr _ (hm i)) hd hf.integrableOn]
    exact (tsum_congr ih).trans tsum_zero

theorem relative_of_centered (hm : m ≤ m₀) (hr : r ≤ m₀) (hp : p ≤ r)
    (ht : ∀ A, MeasurableSet[m] A → ∀ B, MeasurableSet[r] B →
      (∫ x in B, residual μ p A x ∂μ) = 0) : RelativeTo μ m r p := by
  intro A hA
  have hi := integrable_bit (μ := μ) (hm A hA)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hr hi (fun _ _ _ => integrable_condExp.integrableOn)
    ?_ ((stronglyMeasurable_condExp.mono hp).aestronglyMeasurable)).symm
  intro B hB _
  have he := ht A hA B hB
  rw [residual, integral_sub' hi.integrableOn integrable_condExp.integrableOn, sub_eq_zero] at he
  exact he.symm


omit m₀ in
theorem mul_bit (A : Set Ω) (f : Ω → ℝ) : f * bit A = A.indicator f := by
  ext x
  by_cases h : x ∈ A <;> simp [bit, h]

theorem setIntegral_bit_condExp (hp : p ≤ m₀) (hB : MeasurableSet B) :
    (∫ x in B, μ[bit A | p] x ∂μ) = ∫ x, μ[bit A | p] x * μ[bit B | p] x ∂μ := by
  have hi : Integrable (μ[bit A | p] * bit B) μ := by
    rw [mul_bit]
    exact integrable_condExp.indicator hB
  have he := condExp_mul_of_stronglyMeasurable_left
    (m := p) stronglyMeasurable_condExp hi (integrable_bit hB)
  rw [← integral_indicator hB, ← mul_bit, ← integral_condExp hp]
  exact integral_congr_ae he

theorem setIntegral_residual_comm (hp : p ≤ m₀) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫ x in B, residual μ p A x ∂μ) = ∫ x in A, residual μ p B x ∂μ := by
  have he : (∫ x in B, bit A x ∂μ) = ∫ x in A, bit B x ∂μ := by
    rw [← integral_indicator hB, ← integral_indicator hA, ← mul_bit, ← mul_bit, mul_comm]
  rw [residual, residual,
    integral_sub' (integrable_bit hA).integrableOn integrable_condExp.integrableOn,
    integral_sub' (integrable_bit hB).integrableOn integrable_condExp.integrableOn, he,
    setIntegral_bit_condExp hp hA, setIntegral_bit_condExp hp hB]
  simp only [mul_comm]

theorem integral_residual_zero (hp : p ≤ m₀) (hA : MeasurableSet A) :
    (∫ x, residual μ p A x ∂μ) = 0 := by
  simpa using setIntegral_residual_parent (μ := μ) hp hA MeasurableSet.univ

theorem relative_of_generators (hm : m ≤ m₀) (hr : r ≤ m₀) (hp : p ≤ r)
    {𝒞 𝒟 : Set (Set Ω)} (he : m = generateFrom 𝒞) (hc : IsPiSystem 𝒞)
    (hf : r = generateFrom 𝒟) (hd : IsPiSystem 𝒟)
    (ht : ∀ A ∈ 𝒞, ∀ B ∈ 𝒟, (∫ x in B, residual μ p A x ∂μ) = 0) :
    RelativeTo μ m r p := by
  have hp' := hp.trans hr
  refine relative_of_centered hm hr hp fun A hA B hB => ?_
  rw [setIntegral_residual_comm hp' (hm _ hA) (hr _ hB)]
  refine extend_zero hm he hc (integrable_residual (hr _ hB))
    (integral_residual_zero hp' (hr _ hB)) (fun C hC => ?_) _ hA
  have hC' := hm C (he ▸ measurableSet_generateFrom hC)
  rw [setIntegral_residual_comm hp' (hr _ hB) hC']
  exact extend_zero hr hf hd (integrable_residual hC') (integral_residual_zero hp' hC')
    (ht C hC) B hB

end Szemeredi.Seeds
