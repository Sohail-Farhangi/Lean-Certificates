module
public import Revision.AJCompare
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! The measurable cylinder indicators among products form a generating π-system. -/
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
variable {Z : Process}

def Boxes (Z : Process) : Set (Set (Path Z)) :=
  {A | MeasurableSet A ∧ ∃ w : Word Z, ∀ z, read w z = A.indicator (fun _ => (1:ℂ)) z}

theorem univ_box (Z : Process) : Set.univ ∈ Boxes Z :=
  ⟨MeasurableSet.univ,[],fun z => by simp [read]⟩

theorem coord_box {S : Set Z.Y} (p : Poly) (h : MeasurableSet S) :
    (fun z => z p) ⁻¹' S ∈ Boxes Z := by
  let a : Signal Z := ⟨S.indicator (fun _ => 1),measurable_const.indicator h,
    1,fun y => by by_cases hy : y ∈ S <;> simp [hy]⟩
  exact ⟨measurable_pi_apply p h,[(p,a)],fun z => by
    by_cases hz : z p ∈ S <;> simp [read,a,hz]⟩

theorem boxes_pi (Z : Process) : IsPiSystem (Boxes Z) := by
  rintro A ⟨ha,w,hw⟩ B ⟨hb,v,hv⟩ _
  refine ⟨ha.inter hb,w ++ v,fun z => ?_⟩
  rw [Law.read_append,hw,hv]
  by_cases a : z ∈ A <;> by_cases b : z ∈ B <;> simp [a,b]

theorem boxes_generate (Z : Process) : (inferInstance : MeasurableSpace (Path Z)) =
    MeasurableSpace.generateFrom (Boxes Z) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ ht => ht.1)
  rw [show (inferInstance : MeasurableSpace (Path Z)) =
      MeasurableSpace.pi (X:=fun _ : Poly => Z.Y) from rfl,
    MeasurableSpace.pi_eq_generateFrom_projections]
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨p,S,hS,rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom (coord_box p hS)

theorem all_boxes {μ : Measure (Path Z)} {f : Path Z → ℂ} (hf : Integrable f μ)
    (h : ∀ A ∈ Boxes Z, ∫ z in A, f z ∂μ = 0) :
    ∀ A, MeasurableSet A → ∫ z in A, f z ∂μ = 0 := by
  have hu : ∫ z, f z ∂μ = 0 := by simpa using h _ (univ_box Z)
  apply MeasurableSpace.induction_on_inter (C:=fun A _ => ∫ z in A, f z ∂μ = 0)
    (boxes_generate _) (boxes_pi _)
  · simp
  · exact h
  · intro A hA hi
    rw [setIntegral_compl hA hf,hu,hi,sub_zero]
  intro s hs hm hi
  rw [integral_iUnion hm hs hf.integrableOn]
  simp [hi]
end Joining

end Katznelson.Lifting.Averaging
end
