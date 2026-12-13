module
public import Szemeredi.GraphMotion

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # A product of face spaces acted on by individual face maps -/
variable {J Y : Type*} [MeasurableSpace Y]
abbrev Cell (J Y : Type*) := J → Y

def box (A : J → Set Y) : Set (Cell J Y) := {z | ∀ j, z j ∈ A j}

def boxes (J Y : Type*) [MeasurableSpace Y] : Set (Set (Cell J Y)) :=
  {B | ∃ A : J → Set Y, (∀ j, MeasurableSet (A j)) ∧ box A = B}

theorem boxes_pi : IsPiSystem (boxes J Y) := by
  rintro _ ⟨A,ha,rfl⟩ _ ⟨B,hb,rfl⟩ _
  refine ⟨fun j => A j ∩ B j,fun j => (ha j).inter (hb j),?_⟩
  ext z
  simp [box,forall_and]

theorem cylinder {D : Set Y} (hd : MeasurableSet D) (i : J) :
    (@Function.eval J (fun _ => Y) i ⁻¹' D) ∈ boxes J Y := by
  classical
  refine ⟨fun j => if j = i then D else univ,fun j => by by_cases hj : j = i <;> simp [hj,hd],?_⟩
  ext x
  constructor
  · intro h
    simpa using h i
  · intro h j
    by_cases hj : j = i
    · subst j; simpa using h
    · simp [hj]

theorem boxes_gen [Countable J] : Generator (boxes J Y) := by
  refine ⟨le_antisymm ?_ ?_,boxes_pi,⟨fun _ => univ,fun _ => .univ,by ext; simp [box]⟩⟩
  · rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨i,A,ha,rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom (cylinder ha i)
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨A,ha,rfl⟩
    rw [box,ofPred_forall]
    exact MeasurableSet.iInter fun j => (ha j).preimage (measurable_pi_apply _)

structure FaceAction (M J Y : Type*) [Semigroup M] [MeasurableSpace Y] where
  act : M → J → Y → Y
  comp : ∀ s t j y, act (s*t) j y = act s j (act t j y)
  marg : J → ProbabilityMeasure Y
  mp : ∀ s j, MeasurePreserving (act s j) (marg j : Measure Y) (marg j : Measure Y)

variable {M : Type*} [Semigroup M]
namespace FaceAction
variable (D : FaceAction M J Y)

def consistent (ν : ProbabilityMeasure (Cell J Y)) : Prop :=
  ∀ j, MeasurePreserving (fun z => z j) (ν : Measure (Cell J Y)) (D.marg j : Measure Y)

variable [Fintype J]

def motion : Motion M (Cell J Y) where
  act s z j := D.act s j (z j)
  comp s t z := funext fun j => D.comp s t j _
  meas s := measurable_pi_iff.mpr fun j =>
    (D.mp s j).measurable.comp (measurable_pi_apply j)
  family := boxes J Y
  gen := boxes_gen
  stable s := by
    rintro _ ⟨A,ha,rfl⟩
    exact ⟨fun j => D.act s j ⁻¹' A j,fun j => (ha j).preimage (D.mp s j).measurable,rfl⟩

theorem graph_mp {ν : ProbabilityMeasure (Cell J Y)} (h : D.consistent ν) (j : J) (s : M) :
    MeasurePreserving (fun z => z.2 j)
      (D.motion.graph ν s : Measure (Cell J Y × Cell J Y)) (D.marg j : Measure Y) := by
  have hm : Measurable (fun z : Cell J Y × Cell J Y => z.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  refine ⟨hm,?_⟩
  rw [← (D.motion.mp ν s).map_eq,Measure.map_map hm (D.motion.mp ν s).measurable]
  exact ((D.mp s j).comp (h j)).map_eq

theorem proper [TopologicalSpace Y] [BorelSpace Y] [MetrizableSpace Y]
    [SecondCountableTopology Y] {ν : ProbabilityMeasure (Cell J Y)} (h : D.consistent ν) :
    D.motion.Proper ν := by
  rintro _ ⟨A,ha,rfl⟩
  let f (j : J) (z : Cell J Y × Cell J Y) := z.2 j
  have e : Prod.snd ⁻¹' box A = ⋂ j ∈ (Finset.univ : Finset J), f j ⁻¹' A j := by
    ext z
    simp [box,f]
  rw [e]
  exact Test.biInter _ fun j _ => Test.marginal ((continuous_apply j).comp continuous_snd)
    (D.graph_mp h j) (ha j)

end FaceAction
end Szemeredi.Graph
