module
public import Katznelson.Terminal
public import Katznelson.Factor

/-! Minimality from uniqueness and transitivity under the centralizer. -/
@[expose] public section
noncomputable section
namespace Katznelson.Drive
open Finset
open Set TopologicalSpace Filter Topology
open MeasureTheory
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : System X}

theorem minimal_of_symmetry (hu : ∃! μ, T.InvariantLaw μ)
    (symm : ∀ (U : Set X), IsOpen U → U.Nonempty → ∀ x : X,
      ∃ f : X → X, Continuous f ∧ (∀ j y, f (T j y) = T j (f y)) ∧ f x ∈ U) :
    T.Minimal := by
  classical
  intro x U ho hn
  by_contra! h
  let A := ⋂ j : ℤ, (T j) ⁻¹' Uᶜ
  have hc : IsClosed A := isClosed_iInter fun j => ho.isClosed_compl.preimage (T.cont j)
  have hi : T.Invariant A := by
    intro i y hy
    refine Set.mem_iInter.mpr fun j => ?_
    change T j (T i y) ∉ U
    rw [← T.add]
    exact Set.mem_iInter.mp hy _
  have : Nonempty A := ⟨⟨x,Set.mem_iInter.mpr h⟩⟩
  have : CompactSpace A := isCompact_iff_compactSpace.mp hc.isCompact
  let S := T.Restricted A hi
  obtain ⟨μ,hμ⟩ := S.invariant_exists
  have inv (f : A → X) (hf : Continuous f) (he : ∀ i y, f (S i y) = T i (f y)) :
      T.InvariantLaw (μ.map f) := by
    intro i
    refine ⟨(T.cont i).measurable,?_⟩
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_map (T.cont _).measurable hf.measurable,
      show T i ∘ f = f ∘ S i from funext fun y => (he i y).symm,
      ← Measure.map_map hf.measurable (S.cont i).measurable,(hμ i).map_eq]
  choose f hf he hit using fun y : A => symm U ho hn y.val
  let V (y : A) := (f y ∘ Subtype.val : A → X) ⁻¹' U
  have hv (y : A) : IsOpen (V y) := ho.preimage ((hf y).comp continuous_subtype_val)
  have hz (y : A) : (μ : Measure A) (V y) = 0 := by
    have eq := hu.unique
      (inv (f y ∘ Subtype.val) ((hf y).comp continuous_subtype_val) (fun j w => he y j w.val))
      (inv Subtype.val continuous_subtype_val (fun _ _ => rfl))
    have hh := congrArg (fun ρ : ProbabilityMeasure X => (ρ : Measure X) U) eq
    have hem : (Subtype.val : A → X) ⁻¹' U = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun z => ?_
      have ha : T 0 z.val ∉ U := Set.mem_iInter.mp z.property 0
      rwa [T.zero] at ha
    simp only [ProbabilityMeasure.toMeasure_map,Measure.map_apply
      ((hf y).comp continuous_subtype_val).measurable ho.measurableSet,
      Measure.map_apply measurable_subtype_coe ho.measurableSet,hem,measure_empty] at hh
    exact hh
  obtain ⟨u,hu'⟩ := isCompact_univ.elim_finite_subcover V hv
    (fun y _ => Set.mem_iUnion.mpr ⟨y,hit y⟩)
  have hzero : (μ : Measure A) Set.univ = 0 := measure_mono_null hu'
    ((measure_biUnion_null_iff u.countable_toSet).mpr fun i _ => hz i)
  simp at hzero

end Katznelson.Drive
end
