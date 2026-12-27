module
public import Szemeredi.ArrayLabels
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Freezing outside seeds in the enlargement argument

The mask at a node retains the seeds of that entire face and takes
all remaining seeds from an independent copy. Once the second copy is
held fixed, every other observation misses some argument of the face.
This permits a direct choice of parent events by the first moment method.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds

variable {Ω U : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}

structure Faces (μ : Measure Ω) (U : Type*) where
  cut : U → Ω × Ω → Ω
  mp : ∀ u, MeasurePreserving (cut u) (μ.prod μ) μ
  field : U → MeasurableSpace Ω
  le : ∀ u, field u ≤ m₀
  dim : U → ℕ
  lower : (u : U) → Fin (dim u) → U
  outside : U → Set U
  subset : ∀ u i, field (lower u i) ≤ field u
  mem : ∀ u i, lower u i ∈ outside u
  fixed : ∀ u A, MeasurableSet[field u] A → ∀ x y, cut u (x,y) ∈ A ↔ x ∈ A
  omit_index : ∀ u v, v ∈ outside u → ∃ i,
    ∀ D, MeasurableSet[field v] D → ∀ y, MeasurableSet[field (lower u i)]
      ((fun x => cut u (x,y)) ⁻¹' D)

namespace Faces

variable (S : Faces μ U) {u : U} {f : Ω → ℝ}

theorem fixed_real (hf : Measurable[S.field u] f) (x y : Ω) :
    f (S.cut u (x,y)) = f x :=
  (S.fixed u _ (hf (measurableSet_singleton (f x))) x y).mpr rfl

variable [IsProbabilityMeasure μ]

theorem freeze (hf : Measurable[S.field u] f) (hi : Integrable f μ)
    {D : Set Ω} (hD : MeasurableSet D) :
    ∃ y, |∫ x in D, f x ∂μ| ≤ |∫ x in (fun x => S.cut u (x,y)) ⁻¹' D, f x ∂μ| := by
  let F := D.indicator f ∘ S.cut u
  have hF : Integrable F (μ.prod μ) := (S.mp u).integrable_comp_of_integrable (hi.indicator hD)
  have he : (∫ x in D, f x ∂μ) = ∫ y, ∫ x, F (x,y) ∂μ ∂μ := by
    rw [← integral_prod_symm _ hF, ← integral_indicator hD]
    have hm := (hf.mono (S.le _) le_rfl).indicator hD
    unfold F
    simp only [Function.comp_apply]
    rw [← integral_map (S.mp u).measurable.aemeasurable hm.aestronglyMeasurable, (S.mp u).map_eq]
  obtain ⟨y,hy⟩ := exists_integral_le hF.integral_prod_right.abs
  refine ⟨y, ?_⟩
  rw [he]
  refine (abs_integral_le_integral_abs).trans (hy.trans_eq ?_)
  have hm : Measurable (fun x => S.cut u (x,y)) :=
    (S.mp u).measurable.comp (measurable_id.prodMk measurable_const)
  rw [← integral_indicator (hm hD)]
  congr 2
  funext x
  by_cases h : S.cut u (x,y) ∈ D <;> simp [F,h,S.fixed_real hf]

/-- For any one finite outside rectangle, there is a single parent
rectangle dominating its absolute correlation with the face test. -/
theorem parent_rectangle (hf : Measurable[S.field u] f) (hi : Integrable f μ)
    {J : Type*} (K : Finset J) (D : J → Set Ω)
    (hd : ∀ j ∈ K, ∃ v ∈ S.outside u, MeasurableSet[S.field v] (D j)) :
    ∃ P : Fin (S.dim u) → Set Ω, (∀ i, MeasurableSet[S.field (S.lower u i)] (P i)) ∧
      |∫ x in ⋂ j ∈ K, D j, f x ∂μ| ≤ |∫ x in ⋂ i, P i, f x ∂μ| := by
  have hD : MeasurableSet (⋂ j ∈ K, D j) := by
    apply K.measurableSet_biInter
    intro j hj
    obtain ⟨v,_,hv⟩ := hd j hj
    exact S.le v _ hv
  obtain ⟨y,hy⟩ := S.freeze hf hi hD
  let g := fun x => S.cut u (x,y)
  have h : ∀ j : K, ∃ i, MeasurableSet[S.field (S.lower u i)] (g ⁻¹' D j.val) := by
    intro j
    obtain ⟨v,hv,hvj⟩ := hd j.val j.prop
    obtain ⟨i,hv'⟩ := S.omit_index u v hv
    exact ⟨i,hv' _ hvj y⟩
  choose k hk using h
  let P := fun i => ⋂ j : K, ⋂ (_ : k j = i), g ⁻¹' D j.val
  have he : g ⁻¹' (⋂ j ∈ K, D j) = ⋂ i, P i := by
    ext x
    simp only [P, mem_preimage, mem_iInter]
    exact ⟨fun h _ j _ => h j.val j.prop, fun h j hj => h (k ⟨j,hj⟩) ⟨j,hj⟩ rfl⟩
  refine ⟨P, ?_, by rw [← he]; exact hy⟩
  intro i
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => ?_
  exact hj ▸ hk j

end Faces
end Szemeredi.Seeds
