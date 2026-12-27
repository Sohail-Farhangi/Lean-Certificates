module
public import Revision.Group
public import Revision.TDense
public import Revision.Symmetry

/-! Uniquely ergodic compact distal systems are minimal: distinct orbits of the Ellis group would have disjoint invariant laws. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


open MeasureTheory
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {T : System Y}

theorem full (hu : ∃! μ, T.InvariantLaw μ) (hd : Drive.Distal T) : T.Minimal := by
  classical
  have : Fact (Drive.Distal T) := ⟨hd⟩
  let A (x : Y) := Set.range fun p : E T => p.val x
  have hc (x : Y) : Continuous (fun p : E T => p.val x) :=
    (continuous_apply x).comp (em T).continuous
  have ha (x : Y) : IsClosed (A x) := (isCompact_range (hc x)).isClosed
  have hi (x : Y) : T.Invariant (A x) := by
    rintro j _ ⟨p,rfl⟩
    exact ⟨step T j * p,rfl⟩
  obtain ⟨μ,hμ,hm⟩ := hu
  have mass (x : Y) : (μ : Measure Y) (A x) = 1 := by
    have : Nonempty (A x) := (Set.range_nonempty _).to_subtype
    have : CompactSpace (A x) := isCompact_iff_compactSpace.mp (ha x).isCompact
    let S := T.Restricted (A x) (hi x)
    obtain ⟨ν,hν⟩ := S.invariant_exists
    let f : A x → Y := Subtype.val
    have he : ν.map f = μ := by
      refine hm _ (fun j => ⟨(T.cont j).measurable,?_⟩)
      rw [ProbabilityMeasure.toMeasure_map,Measure.map_map (T.cont _).measurable measurable_subtype_coe,
        show T j ∘ f = f ∘ S j from rfl,
        ← Measure.map_map measurable_subtype_coe (S.cont _).measurable,(hν j).map_eq]
    rw [← he,ProbabilityMeasure.toMeasure_map,Measure.map_apply measurable_subtype_coe
      (ha x).measurableSet,show f ⁻¹' A x = Set.univ from Set.eq_univ_of_forall fun a => a.property,
      measure_univ]
  rintro x U ho ⟨y,hy⟩
  have hn : (A x ∩ A y).Nonempty := by
    by_contra h
    have hz := measure_union (μ := (μ : Measure Y)) (Set.disjoint_iff_inter_eq_empty.mpr
      (Set.not_nonempty_iff_eq_empty.mp h)) (ha y).measurableSet
    have he : (μ : Measure Y) (A x ∪ A y) ≤ 1 := prob_le_one
    rw [hz,mass,mass] at he
    norm_num at he
  obtain ⟨z,⟨p,hp⟩,q,hq⟩ := hn
  have h : (q⁻¹*p).val x = y := by
    change (q⁻¹).val (p.val x) = y
    change p.val x = z at hp
    change q.val y = z at hq
    rw [hp,← hq]
    change (q⁻¹*q).val y = _
    rw [inv_mul_cancel]
    rfl
  exact (dense_step T).exists_mem_open (ho.preimage (hc x))
    ⟨q⁻¹*p,show (q⁻¹*p).val x ∈ U from h.symm ▸ hy⟩

end Katznelson.Stack
end
