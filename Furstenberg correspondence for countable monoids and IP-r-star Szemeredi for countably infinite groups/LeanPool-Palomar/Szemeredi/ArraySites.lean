module
public import Szemeredi.ArrayCube

/-!
# Replicated nodes and mixed moments

One node type is needed at a time in local sampling. The permutations
T x move the designated copy to x. A distinct copy of the same type
lies in the outside field. Conditioning on that field gives the kernel
over the strict parents.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds

variable {Ω : Type*} {m p r : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
  {T : Ω → Ω} {A B : Set Ω}

theorem mp_integral (h : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : Measurable f) :
    (∫ x, f (T x) ∂μ) = ∫ x, f x ∂μ := by
  rw [← integral_map h.measurable.aemeasurable hf.aestronglyMeasurable, h.map_eq]

theorem mp_setIntegral (h : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : Measurable f)
    (hB : MeasurableSet B) :
    (∫ x in T ⁻¹' B, f (T x) ∂μ) = ∫ x in B, f x ∂μ := by
  rw [← setIntegral_map hB hf.aestronglyMeasurable h.measurable.aemeasurable, h.map_eq]

theorem UnitTest.comp_mp {f : Ω → ℝ} (hf : UnitTest μ f) (h : MeasurePreserving T μ μ) :
    UnitTest μ (fun x => f (T x)) :=
  ⟨hf.1.comp h.measurable, h.quasiMeasurePreserving.ae hf.2⟩

variable [IsProbabilityMeasure μ]

theorem mp_condExp (h : MeasurePreserving T μ μ) (hp : p ≤ m₀)
    {f : Ω → ℝ} (hf : Integrable f μ) (hg : Measurable f) :
    μ[f ∘ T | p.comap T] =ᵐ[μ] μ[f | p] ∘ T := by
  have hle : p.comap T ≤ m₀ := (comap_mono hp).trans h.measurable.comap_le
  have hm : Measurable[p.comap T] (μ[f | p] ∘ T) :=
    stronglyMeasurable_condExp.measurable.comp (comap_measurable T)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle (h.integrable_comp_of_integrable hf)
    (fun _ _ _ => (h.integrable_comp_of_integrable integrable_condExp).integrableOn)
    ?_ hm.aestronglyMeasurable).symm
  intro D hD _
  obtain ⟨C, hC, rfl⟩ := measurableSet_comap.mp hD
  have hh : Measurable μ[f | p] := stronglyMeasurable_condExp.measurable.mono hp le_rfl
  simp only [Function.comp_apply]
  rw [mp_setIntegral h hh (hp _ hC), mp_setIntegral h hg (hp _ hC), setIntegral_condExp hp hf hC]

theorem mp_residual (h : MeasurePreserving T μ μ) (hp : p ≤ m₀) (hA : MeasurableSet A) :
    residual μ (p.comap T) (T ⁻¹' A) =ᵐ[μ] residual μ p A ∘ T := by
  have hb : bit (T ⁻¹' A) = bit A ∘ T := by
    ext x
    by_cases hx : T x ∈ A <;> simp [bit, hx]
  unfold residual
  rw [hb]
  filter_upwards [mp_condExp h hp (integrable_bit hA) (measurable_const.indicator hA)] with x hx
  simp only [Pi.sub_apply, Function.comp_apply] at hx ⊢
  rw [hx]

structure Replicated (μ : Measure Ω) (d : ℕ) where
  T : (Fin d → ℕ) → Ω → Ω
  mp : ∀ x, MeasurePreserving (T x) μ μ
  node : MeasurableSpace Ω
  parent : MeasurableSpace Ω
  node_le : node ≤ m₀
  parent_le : parent ≤ node
  outside : (Fin d → ℕ) → MeasurableSpace Ω
  outside_le : ∀ x, outside x ≤ m₀
  other_le : ∀ x y, y ≠ x → node.comap (T y) ≤ outside x
  relative : ∀ x, @RelativeTo Ω m₀ μ (node.comap (T x)) (outside x) (parent.comap (T x))

namespace Replicated

variable {d : ℕ} (H : Replicated μ d)

omit [IsProbabilityMeasure μ] in
theorem shifted_node (x : Fin d → ℕ) : H.node.comap (H.T x) ≤ m₀ :=
  (comap_mono H.node_le).trans (H.mp x).measurable.comap_le

def innovation (A : Set Ω) (x : Fin d → ℕ) : Ω → ℝ :=
  residual μ (H.parent.comap (H.T x)) (H.T x ⁻¹' A)

omit [IsProbabilityMeasure μ] in
theorem innovation_meas (hA : MeasurableSet[H.node] A) (x : Fin d → ℕ) :
    Measurable[H.node.comap (H.T x)] (H.innovation A x) :=
  measurable_residual (comap_mono H.parent_le) ⟨A, hA, rfl⟩

theorem innovation_test (hA : MeasurableSet[H.node] A) (x : Fin d → ℕ) :
    UnitTest μ (H.innovation A x) :=
  ⟨(H.innovation_meas hA x).mono (H.shifted_node x) le_rfl,
    residual_bounded ((comap_mono H.parent_le).trans (H.shifted_node x))
      ((H.mp x).measurable (H.node_le A hA))⟩

theorem innovation_moment (hA : MeasurableSet[H.node] A)
    {I : Type*} [Fintype I] (i : I) {s : I → Fin d → ℕ} (hs : Function.Injective s) :
    (∫ w, ∏ j, H.innovation A (s j) w ∂μ) = 0 := by
  classical
  let g := fun w => ∏ j ∈ Finset.univ.erase i, H.innovation A (s j) w
  have hg : Measurable[H.outside (s i)] g := by
    have hh : ∀ j ∈ Finset.univ.erase i, Measurable[H.outside (s i)] (H.innovation A (s j)) :=
      fun j hj => (H.innovation_meas hA (s j)).mono
        (H.other_le _ _ (hs.ne (Finset.mem_erase.mp hj).1)) le_rfl
    let _ : MeasurableSpace Ω := H.outside (s i)
    exact Finset.measurable_fun_prod _ hh
  have hu : UnitTest μ g := UnitTest.prod _ fun j => H.innovation_test hA (s j)
  have he : (fun w => ∏ j, H.innovation A (s j) w) =
      fun w => H.innovation A (s i) w * g w := by
    funext w
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  rw [he]
  exact (H.relative (s i)).integral_mul (H.shifted_node _) (H.outside_le _)
    ⟨A, hA, rfl⟩ hg ((H.innovation_test hA _).mul hu).integrable

end Replicated
end Szemeredi.Seeds
