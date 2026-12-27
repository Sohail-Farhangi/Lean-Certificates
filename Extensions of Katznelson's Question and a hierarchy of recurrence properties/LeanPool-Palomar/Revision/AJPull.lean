module
public import Revision.AJRecover

/-! A B-invariant event agrees modulo null sets with an event on the initial coordinate. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock
open scoped BoundedContinuousFunction ComplexConjugate
namespace Joining
namespace Law
variable {Z : Process} (J : Law Z)
theorem pullback (h : Moments J) (A : Set J.seq.Y) (ha : MeasurableSet A)
    (hi : ∀ n z, slide Z (b n) z ∈ A ↔ z ∈ A) :
    ∃ E : Set Z.Y, MeasurableSet E ∧ ∀ᵐ z : J.seq.Y ∂J.seq.μ, z ∈ A ↔ z 0 ∈ E := by
  let a : Signal J.seq := ⟨A.indicator (fun _ => 1),measurable_const.indicator ha,
    1,fun y => by by_cases hy : y ∈ A <;> simp [hy]⟩
  have hi' (n : ℤ) : J.U (b n) a.vec = a.vec := by
    apply Lp.ext
    refine (J.U_ae _ _).trans (EventuallyEq.trans ?_ a.ae.symm)
    filter_upwards [(J.seq.mp n).quasiMeasurePreserving.ae a.ae] with z hz
    refine hz.trans ?_
    change a (slide Z (b n) z) = a z
    by_cases h' : z ∈ A
    · exact (Set.indicator_of_mem ((hi n z).mpr h') (fun _ => (1:ℂ))).trans (Set.indicator_of_mem h' (fun _ => (1:ℂ))).symm
    exact (Set.indicator_of_notMem (mt (hi n z).mp h') (fun _ => (1:ℂ))).trans (Set.indicator_of_notMem h' (fun _ => (1:ℂ))).symm
  let g := J.cond a.vec
  have eh : a.val =ᵐ[J.seq.μ] (fun z : J.seq.Y => g (z 0)) := by
    refine a.ae.symm.trans ?_
    rw [J.recover h hi']
    exact J.copy_ae 0 g
  refine ⟨g ⁻¹' {1}, (Lp.stronglyMeasurable g).measurable (measurableSet_singleton _), ?_⟩
  filter_upwards [eh] with z hz
  change z ∈ A ↔ g (z 0) = 1
  rw [← hz]
  by_cases h' : z ∈ A <;> simp [a,h']
end Law
end Joining

end Katznelson.Lifting.Averaging
end
