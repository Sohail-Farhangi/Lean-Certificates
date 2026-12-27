module
public import Szemeredi.GraphHierarchy
public import Mathlib.MeasureTheory.Function.FactorsThrough

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Transport of a hierarchy along a joint name map -/

open MeasurableSpace Seeds

variable {Ω Z Y J : Type} [m : MeasurableSpace Ω] {a b c : MeasurableSpace Z}
  [n : MeasurableSpace Z] {μ : Measure Ω} {ν : Measure Z} {f : Ω → Z}

theorem integral_pull (h : MeasurePreserving f μ ν) {g : Z → ℝ} (hg : Measurable g)
    {B : Set Z} (hb : MeasurableSet B) :
    (∫ x in f ⁻¹' B, g (f x) ∂μ) = ∫ z in B, g z ∂ν := by
  rw [← setIntegral_map hb hg.aestronglyMeasurable h.measurable.aemeasurable, h.map_eq]

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem pull_ce (h : MeasurePreserving f μ ν) (ha : a ≤ n)
    {g : Z → ℝ} (hg : Integrable g ν) (hg' : Measurable g) :
    μ[g ∘ f | a.comap f] =ᵐ[μ] ν[g | a] ∘ f := by
  have hle : a.comap f ≤ m := (comap_mono ha).trans h.measurable.comap_le
  have hm : Measurable[a.comap f] (ν[g | a] ∘ f) :=
    stronglyMeasurable_condExp.measurable.comp (comap_measurable f)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle (h.integrable_comp_of_integrable hg)
    (fun _ _ _ => (h.integrable_comp_of_integrable integrable_condExp).integrableOn)
    ?_ hm.aestronglyMeasurable).symm
  intro D hD _
  obtain ⟨C,hC,rfl⟩ := measurableSet_comap.mp hD
  have hh : Measurable ν[g | a] := stronglyMeasurable_condExp.measurable.mono ha le_rfl
  simp only [Function.comp_apply]
  rw [integral_pull h hh (ha _ hC),integral_pull h hg' (ha _ hC),setIntegral_condExp ha hg hC]

theorem relative_map (h : MeasurePreserving f μ ν) (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (hr : RelativeTo μ (a.comap f) (b.comap f) (c.comap f)) : RelativeTo ν a b c := by
  intro A hA
  have h' := ha _ hA
  let v := A.indicator (1 : Z → ℝ)
  have hi : Integrable v ν := integrable_bit h'
  have hv : Measurable v := measurable_const.indicator h'
  have he : (f ⁻¹' A).indicator (1 : Ω → ℝ) = v ∘ f := by
    ext x
    by_cases hx : f x ∈ A <;> simp [v,hx]
  have he' := hr _ (measurableSet_comap.mpr ⟨A,hA,rfl⟩)
  rw [he] at he'
  have hh := (pull_ce h hb hi hv).symm.trans (he'.trans (pull_ce h hc hi hv))
  have h₁ : Measurable ν[v | b] := stronglyMeasurable_condExp.measurable.mono hb le_rfl
  have h₂ : Measurable ν[v | c] := stronglyMeasurable_condExp.measurable.mono hc le_rfl
  change ν[v | b] =ᵐ[ν] ν[v | c]
  have ht := (ae_map_iff h.measurable.aemeasurable (measurableSet_eq_fun h₁ h₂)).mpr hh
  rw [h.map_eq] at ht
  exact ht

variable [my : MeasurableSpace Y] {z : Ω → Cell J Y}

omit m in
theorem comap_field (z : Ω → Cell J Y) (S : Set J) :
    (field Y S).comap z = localField (fun j => my.comap (fun x => z x j)) S := by
  simp only [field,localField,coordinate,MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp,Function.comp_def]

omit m in
theorem coord_le (j : J) : coordinate Y j ≤ (inferInstance : MeasurableSpace (Cell J Y)) :=
  (measurable_pi_apply j).comap_le

omit m in
theorem field_le (S : Set J) : field Y S ≤ (inferInstance : MeasurableSpace (Cell J Y)) :=
  localField_le _ coord_le _

variable [PartialOrder J]

theorem hierarchy_map [StandardBorelSpace Y] [Nonempty Y] {τ : Measure Ω}
    {ρ ω : ProbabilityMeasure (Cell J Y)}
    (hz : MeasurePreserving z μ (ρ : Measure (Cell J Y)))
    (hz' : MeasurePreserving z τ (ω : Measure (Cell J Y)))
    {M : J → MeasurableSpace Ω}
    (hm : ∀ j, my.comap (fun x => z x j) = M j)
    (hmo : Monotone M)
    (hr : ∀ j, RelativeTo μ (M j)
      (localField M {i | ¬ j ≤ i}) (localField M (Iio j)))
    (he : ∀ j, μ.map (fun x => z x j) = τ.map (fun x => z x j)) :
    Hierarchy ρ ω := by
  refine ⟨fun j => ?_,fun j i hij => ?_,fun j => ?_⟩
  · apply relative_map hz (coord_le _) (field_le _) (field_le _)
    rw [comap_field,comap_field,show (coordinate Y j).comap z = M j by
      rw [coordinate,MeasurableSpace.comap_comp,Function.comp_def,hm]]
    simp only [hm]
    exact hr j
  · have h : Measurable[my.comap (fun x => z x j)] (fun x => z x i) :=
      Measurable.of_comap_le (by rw [hm,hm]; exact hmo hij)
    obtain ⟨g,hg,hg'⟩ := h.exists_eq_measurable_comp
    have ha : MeasurableSet {x : Cell J Y | x i = g (x j)} :=
      measurableSet_eq_fun (measurable_pi_apply _) (hg.comp (measurable_pi_apply _))
    refine ⟨g,hg,?_,?_⟩
    · rw [← hz.map_eq]
      exact (ae_map_iff hz.measurable.aemeasurable ha).mpr
        (Eventually.of_forall fun x => congrFun hg' x)
    · rw [← hz'.map_eq]
      exact (ae_map_iff hz'.measurable.aemeasurable ha).mpr
        (Eventually.of_forall fun x => congrFun hg' x)
  · rw [← hz.map_eq,← hz'.map_eq,Measure.map_map (measurable_pi_apply _) hz.measurable,
      Measure.map_map (measurable_pi_apply _) hz'.measurable]
    exact he j

end Szemeredi.Graph
