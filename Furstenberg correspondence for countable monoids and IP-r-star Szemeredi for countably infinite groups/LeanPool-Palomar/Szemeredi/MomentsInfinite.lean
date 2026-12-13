module

public import Szemeredi.MomentsActive
public import Szemeredi.GraphTransport
public import Szemeredi.ArrayOrdering

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace
open TopologicalSpace
namespace Szemeredi.Moments.Grid
open Szemeredi.Graph (Cell FaceAction coordinate field Hierarchy Motion)
open Szemeredi.Seeds (RelativeTo localField le_localField)

variable {J X S : Type} [mx : MeasurableSpace X] [Semigroup S]
  {ρ ν ω β : ProbabilityMeasure (Cell J X)}
  {D : FaceAction S J X} {q : Ultrafilter S}


/-! ## Finite restrictions of countably many simultaneous face maps -/

def whole (D : FaceAction S J X) : Motion S (Cell J X) where
  act s z j := D.act s j (z j)
  comp s t _ := funext fun j => D.comp s t j _
  meas s := Measurable.of_eval fun j => (D.mp s j).measurable.comp (measurable_pi_apply j)
  family := {A | MeasurableSet A}
  gen := Szemeredi.Graph.all_generator
  stable s A ha := (show MeasurableSet A from ha).preimage
    (Measurable.of_eval fun j => (D.mp s j).measurable.comp (measurable_pi_apply j))

def cut (A : Finset J) (x : Cell J X) : Cell A X := fun i => x i.val

theorem cut_meas (A : Finset J) : Measurable (cut (X := X) A) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

def limitAction (D : FaceAction S J X) (A : Finset J) : FaceAction S A X where
  act s i := D.act s i.val
  marg i := D.marg i.val
  comp s t i x := D.comp s t i.val x
  mp s i := D.mp s i.val

def trimmed (ρ : ProbabilityMeasure (Cell J X)) (A : Finset J) : ProbabilityMeasure (Cell A X) :=
  ⟨(ρ : Measure _).map (cut A), ⟨by simp [Measure.map_apply (cut_meas A)]⟩⟩

theorem cut_mp (ρ : ProbabilityMeasure (Cell J X)) (A : Finset J) :
    MeasurePreserving (cut A) (ρ : Measure (Cell J X)) (trimmed ρ A : Measure (Cell A X)) :=
  ⟨cut_meas A, rfl⟩

theorem cut_consistent (h : D.consistent ρ) (A : Finset J) :
    (limitAction D A).consistent (trimmed ρ A) := by
  intro j
  refine ⟨measurable_pi_apply j, ?_⟩
  rw [← (cut_mp ρ A).map_eq, Measure.map_map (measurable_pi_apply _) (cut_meas _)]
  exact (h j.val).map_eq

variable [Countable J] [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X]

def bigLaw (D : FaceAction S J X) (q : Ultrafilter S) (ρ : ProbabilityMeasure (Cell J X)) :=
  Szemeredi.Graph.limit q ((whole D).graph ρ)

def outputs (D : FaceAction S J X) (q : Ultrafilter S) (ρ : ProbabilityMeasure (Cell J X)) :
    ProbabilityMeasure (Cell J X) := (bigLaw D q ρ).map Prod.snd

abbrev measureGraph (D : FaceAction S J X) (q : Ultrafilter S) (ρ : ProbabilityMeasure (Cell J X)) :
    Measure (Pair J X) := (bigLaw D q ρ : Measure _)

omit [CompactSpace X] [MetrizableSpace X] in
theorem outputs_mp : MeasurePreserving Prod.snd (measureGraph D q ρ)
    (outputs D q ρ : Measure (Cell J X)) :=
  ⟨measurable_snd, rfl⟩

theorem inputs_mp : MeasurePreserving Prod.fst (measureGraph D q ρ)
    (ρ : Measure (Cell J X)) :=
  Szemeredi.Graph.limit_fixed q continuous_fst ((whole D).input ρ)

variable {U : Type} [Fintype U] {E : FaceAction S U X}
    {η : ProbabilityMeasure (Cell U X)} {p : U → J}

theorem project_whole (q : Ultrafilter S)
    (hm : MeasurePreserving (fun z => z ∘ p) (ρ : Measure (Cell J X)) (η : Measure (Cell U X)))
    (hc : ∀ s i, D.act s (p i) = E.act s i) :
    MeasurePreserving (fun z => (z.1 ∘ p, z.2 ∘ p)) (measureGraph D q ρ)
      (Szemeredi.Graph.limit q (E.motion.graph η) : Measure (Pair U X)) := by
  refine Motion.project (D := whole D) (E := E.motion) q
    (continuous_pi fun i => continuous_apply (p i)) hm ?_
  intro s x
  exact funext fun i => congrFun (hc s i) _

theorem cut_graph (A : Finset J) :
    MeasurePreserving (Prod.map (cut A) (cut A)) (measureGraph D q ρ)
      (Szemeredi.Graph.limit q ((limitAction D A).motion.graph (trimmed ρ A)) :
        Measure (Pair A X)) :=
  project_whole (p := fun i : A => i.val) q (cut_mp ρ A) (fun _ _ => rfl)

omit [CompactSpace X] [MetrizableSpace X] in
theorem cut_out (A : Finset J) :
    MeasurePreserving (Prod.snd ∘ Prod.map (cut A) (cut A)) (measureGraph D q ρ)
      (trimmed (outputs D q ρ) A : Measure (Cell A X)) :=
  (cut_mp _ A).comp outputs_mp

theorem project_outputs (q : Ultrafilter S)
    (hm : MeasurePreserving (fun z => z ∘ p) (ρ : Measure (Cell J X)) (η : Measure (Cell U X)))
    (hc : ∀ s i, D.act s (p i) = E.act s i)
    {ξ : ProbabilityMeasure (Cell U X)} (he : E.consistent η) (hs : E.motion.Sends η ξ q) :
    MeasurePreserving (fun z => z ∘ p)
      (outputs D q ρ : Measure (Cell J X)) (ξ : Measure (Cell U X)) := by
  refine ⟨hm.measurable, ?_⟩
  rw [← (outputs_mp (D := D) (q := q) (ρ := ρ)).map_eq,
    Measure.map_map hm.measurable measurable_snd]
  exact (((E.proper he).output hs).comp (project_whole (D := D) q hm hc)).map_eq

end Szemeredi.Moments.Grid
