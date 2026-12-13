module
public import Szemeredi.ArrayCube

/-! # Conditional independence rules used to order the local kernels -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds

variable {Ω : Type*} {m p r s q : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {A B C : Set Ω}

theorem RelativeTo.symm (h : RelativeTo μ m r p) (hm : m ≤ m₀) (hr : r ≤ m₀)
    (hp : p ≤ m) : RelativeTo μ r m p := by
  refine relative_of_centered hr hm hp fun B hB A hA => ?_
  rw [setIntegral_residual_comm (hp.trans hm) (hr _ hB) (hm _ hA)]
  exact h.setIntegral_residual hm hr hA hB

theorem RelativeTo.shrink (h : RelativeTo μ m r p) (hm : m ≤ m₀) (hr : r ≤ m₀)
    (hs : s ≤ r) (hp : p ≤ s) : RelativeTo μ m s p :=
  relative_of_centered hm (hs.trans hr) hp fun _ ha _ hb =>
    h.setIntegral_residual hm hr ha (hs _ hb)

theorem residual_test (hp : p ≤ m₀) (hA : MeasurableSet A) : UnitTest μ (residual μ p A) :=
  ⟨measurable_residual hp hA, residual_bounded hp hA⟩

theorem projected_test (hp : p ≤ m₀) (hA : MeasurableSet A) :
    UnitTest μ μ[bit A | p] := by
  have hu : μ[bit A | p] ≤ᵐ[μ] μ[fun _ => (1 : ℝ) | p] :=
    condExp_mono (integrable_bit hA) (integrable_const _) (Eventually.of_forall fun x =>
      (bit_bounds A x).2)
  rw [condExp_const hp] at hu
  have hn : 0 ≤ᵐ[μ] μ[bit A | p] :=
    condExp_nonneg (Eventually.of_forall fun x => (bit_bounds A x).1)
  refine ⟨stronglyMeasurable_condExp.measurable.mono hp le_rfl,?_⟩
  filter_upwards [hn,hu] with x hx hy
  exact (abs_of_nonneg (show 0 ≤ μ[bit A | p] x from hx)).trans_le hy

theorem RelativeTo.extra_test_from (h : RelativeTo μ r m p)
    (hm : m ≤ m₀) (hr : r ≤ m₀) (hp : p ≤ m) (hs : s ≤ m)
    (hA : MeasurableSet[m] A) (hB : MeasurableSet[r] B) (hC : MeasurableSet[s] C) :
    (∫ x in B ∩ C, residual μ (p ⊔ s) A x ∂μ) = 0 := by
  let f := residual μ (p ⊔ s) A
  let e := μ[bit B | p]
  let g := fun x => bit C x * f x
  let k := fun x => bit C x * e x
  let t := residual μ p B
  have hh := sup_le hp hs
  have hf : UnitTest μ f := residual_test (hh.trans hm) (hm _ hA)
  have he : UnitTest μ e := projected_test (hp.trans hm) (hr _ hB)
  have ht : UnitTest μ t := residual_test (hp.trans hm) (hr _ hB)
  have hc := UnitTest.bit_test (μ := μ) ((hs.trans hm) _ hC)
  have hg : UnitTest μ g := hc.mul hf
  have hk : UnitTest μ k := hc.mul he
  have hm₁ : Measurable[m] g :=
    (measurable_const.indicator (hs _ hC)).mul (measurable_residual hh hA)
  have hm₂ : Measurable[p ⊔ s] k :=
    (measurable_const.indicator ((show s ≤ p ⊔ s from le_sup_right) _ hC)).mul
      (stronglyMeasurable_condExp.measurable.mono le_sup_left le_rfl)
  have h₁ : (∫ x, t x * g x ∂μ) = 0 :=
    h.integral_mul hr hm hB hm₁ (ht.mul hg).integrable
  have heq : RelativeTo μ m (p ⊔ s) (p ⊔ s) := fun _ _ => EventuallyEq.rfl
  have h₂ : (∫ x, f x * k x ∂μ) = 0 :=
    heq.integral_mul hm (hh.trans hm) hA hm₂ (hf.mul hk).integrable
  have ha : (B ∩ C).indicator f = fun x => t x * g x + f x * k x := by
    ext x
    change (B ∩ C).indicator f x =
      (bit B x - e x) * (bit C x * f x) + f x * (bit C x * e x)
    by_cases hb : x ∈ B <;> by_cases hc' : x ∈ C <;> simp [bit,hb,hc'] <;> ring
  change (∫ x in B ∩ C, f x ∂μ) = 0
  rw [← integral_indicator ((hr _ hB).inter (hs.trans hm _ hC)), ha,
    integral_add (ht.mul hg).integrable (hf.mul hk).integrable,h₁,h₂,add_zero]

/-- If a part of the tested node is exposed first, its remaining
conditional law depends on the parents and that exposed part. -/
theorem RelativeTo.expose_from (h : RelativeTo μ r m p) (hm : m ≤ m₀) (hr : r ≤ m₀)
    (hp : p ≤ m) (hp' : p ≤ r ⊔ s) (hs : s ≤ m) : RelativeTo μ m (r ⊔ s) (p ⊔ s) := by
  let D := {E : Set Ω | ∃ B C, MeasurableSet[r] B ∧ MeasurableSet[s] C ∧ E = B ∩ C}
  have hd : IsPiSystem D := by
    rintro _ ⟨A,B,hA,hB,rfl⟩ _ ⟨E,F,hE,hF,rfl⟩ _
    exact ⟨A ∩ E,B ∩ F,hA.inter hE,hB.inter hF,by ext; simp; tauto⟩
  have hgen : r ⊔ s = generateFrom D := by
    refine le_antisymm (sup_le ?_ ?_) (generateFrom_le ?_)
    · intro E hE
      exact measurableSet_generateFrom ⟨E,univ,hE,.univ,(inter_univ E).symm⟩
    · intro E hE
      exact measurableSet_generateFrom ⟨univ,E,.univ,hE,(univ_inter E).symm⟩
    · rintro _ ⟨B,C,hB,hC,rfl⟩
      exact ((show r ≤ r ⊔ s from le_sup_left) _ hB).inter
        ((show s ≤ r ⊔ s from le_sup_right) _ hC)
  have hr' := sup_le hr (hs.trans hm)
  refine relative_of_centered hm hr' (sup_le hp' le_sup_right) fun A hA => ?_
  refine extend_zero hr' hgen hd (integrable_residual (hm _ hA))
    (integral_residual_zero ((sup_le hp hs).trans hm) (hm _ hA)) ?_
  rintro _ ⟨B,C,hB,hC,rfl⟩
  exact h.extra_test_from hm hr hp hs hA hB hC

theorem RelativeTo.expose (h : RelativeTo μ m r p) (hm : m ≤ m₀) (hr : r ≤ m₀)
    (hp : p ≤ m) (hp' : p ≤ r ⊔ s) (hs : s ≤ m) : RelativeTo μ m (r ⊔ s) (p ⊔ s) :=
  (h.symm hm hr hp).expose_from hm hr hp hp' hs

/-- Both projections for one position in the sampling order. Here m
is the full node, s its exposed part, p the strict lower information,
r all previous nodes and q the strict parents of the exposed part. -/
theorem split_projection (h : RelativeTo μ m r p) (h' : RelativeTo μ s p q)
    (hm : m ≤ m₀) (hr : r ≤ m₀) (hp : p ≤ m) (hp' : p ≤ r) (hs : s ≤ m) :
    RelativeTo μ s r q ∧ RelativeTo μ m (r ⊔ s) (p ⊔ s) :=
  ⟨fun D hd => (h D (hs _ hd)).trans (h' D hd), h.expose hm hr hp (hp'.trans le_sup_left) hs⟩

end Szemeredi.Seeds
