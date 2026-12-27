module
public import Revision.XWOrbit

/-! The residue-class orbit closure carries a probability invariant by all shifts in the prescribed subgroup. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory
variable {X : Type} [TopologicalSpace X]
def stride (T : System X) (m : ℤ) : System X where
  run n := T (n*m)
  zero x := by rw [zero_mul,T.zero]
  add i j x := by rw [add_mul,T.add]
  cont _ := T.cont _

variable [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]

theorem law (T : System X) (x : X) (b m : ℤ) :
    ∃ μ : ProbabilityMeasure X, Respects T μ m ∧
      ∀ᵐ y ∂(μ : Measure X), y ∈ closure (Set.range (fun n => T (b+n*m) x)) := by
  let R := stride T m
  let A := shell R (T b x)
  let S := R.Restricted A (shell_inv R _)
  have hc : IsClosed A := isClosed_closure
  have : CompactSpace A := isCompact_iff_compactSpace.mp hc.isCompact
  have : Nonempty A := ⟨⟨_,start R _⟩⟩
  obtain ⟨ν,hν⟩ := S.invariant_exists
  let p : A → X := Subtype.val
  have hp : Measurable p := measurable_subtype_coe
  let μ := ν.map p
  refine ⟨μ,fun n => ⟨(T.cont _).measurable,?_⟩,?_⟩
  · change Measure.map _ (Measure.map p (ν : Measure A)) = (ν : Measure A).map p
    rw [Measure.map_map (T.cont _).measurable hp]
    change Measure.map (p ∘ S n) _ = _
    rw [← Measure.map_map hp (hν n).measurable,(hν n).map_eq]
  have hm : MeasurePreserving p (ν : Measure A) μ := ⟨hp,rfl⟩
  have hh : ∀ᵐ y ∂(μ : Measure X), y ∈ A := by
    rw [← hm.map_eq]
    exact (ae_map_iff hp.aemeasurable hc.measurableSet).mpr (ae_of_all _ fun y => y.property)
  have he : (fun n => T (b+n*m) x) = fun n => R n (T b x) :=
    funext fun n => by rw [add_comm,T.add]; rfl
  rw [he]
  exact hh


end Katznelson.Lifting.Averaging.Phase
end
