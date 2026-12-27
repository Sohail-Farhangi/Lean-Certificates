module
public import Szemeredi.GraphSampling

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

set_option synthInstance.maxSize 4096
namespace Suffix
open Bits

variable {k d a : ℕ} {Ω B I T U : Type} [MeasurableSpace U] [StandardBorelSpace U] {η : Measure U} [IsProbabilityMeasure η]
    [mo : MeasurableSpace Ω] [MeasurableSpace T]
    [MeasurableSpace B] [TopologicalSpace B] [BorelSpace B] [SecondCountableTopology B]
    [MetrizableSpace B] [CompactSpace B] [TotallyDisconnectedSpace B] [Nonempty B] [StandardBorelSpace B]
    [StandardBorelSpace T] [Nonempty T]
    {μ : ProbabilityMeasure (ShiftSpace k)}
    {P : Fields Ω μ d a} {τ : Measure T} [IsProbabilityMeasure τ]
    {q : Ultrafilter I} {time : I → Gamma}

namespace Trial
variable (E : Trial P q time B T τ η) (K : Supply (η.prod τ))
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
/-! # Reading the prescribed physical motion at actual times -/

open Diagram

def inspect (r : Fin d) (z : Mark k B) := E.read r z.1

theorem inspect_meas (r : Fin d) : Measurable (E.inspect r) := (E.read_meas r).comp measurable_fst

include K in
theorem static (j : Face d) (s : I) :
    MeasurePreserving (fun z => (z j).1.1) (E.law false s : Measure (Cell (Face d) (Mark k B)))
      (P.diagram.marg j : Measure _) := by
  have hm : Measurable (fun z : Cell (Face d) (Mark k B) => (z j).1.1) :=
    measurable_fst.comp (measurable_fst.comp (measurable_pi_apply j))
  apply Seeds.Grid.push_mp (E.realized K false s) hm
  have he : (fun z : Cell (Face d) (Mark k B) => (z j).1.1) ∘ collect (E.mark K s) =
      fun z => (E.mark K s j (z j)).1.1 := rfl
  rw [he]
  apply Seeds.Grid.push_mp (g := fun z : Cell (Face d) (FaceCode k) => (E.mark K s j (z j)).1.1) (P.mp_side false)
    (by have hh := E.mark_meas K s j; fun_prop)
  rw [show (fun z => (E.mark K s j (z j)).1.1) ∘ P.enhanced.name =
      fun z => P.name z.1 j by
    funext z; simp only [Function.comp_apply,E.mark_eval]; rfl]
  exact (P.coord_mp j).comp measurePreserving_fst

include K in
theorem inspect_mp (r : Fin d) (s : I)
    (h : MeasurePreserving (fun z => E.read r (P.name z.1 (opposite r),E.move s z (opposite r)))
      ((P.ρ : Measure Ω).prod η) (μ : Measure _)) :
    MeasurePreserving (fun z => E.inspect r (z (opposite r)))
      (E.law false s : Measure (Cell (Face d) (Mark k B))) (μ : Measure _) := by
  apply Seeds.Grid.push_mp (E.realized K false s) ((E.inspect_meas r).comp (measurable_pi_apply _))
  apply Seeds.Grid.push_mp (g := (E.inspect r ∘ (fun z => z (opposite r))) ∘ collect (E.mark K s)) (P.mp_side false) ((E.inspect_meas r).comp
    ((E.mark_meas K s (opposite r)).comp (measurable_pi_apply (opposite r))))
  have he : (E.inspect r ∘ (fun z => z (opposite r))) ∘ collect (E.mark K s) ∘ P.enhanced.name =
      fun z => E.read r (P.name z.1 (opposite r),E.move s (z.1,(K.use z.2).1.1) (opposite r)) := by
    funext z
    simp only [Function.comp_apply,collect,E.mark_eval]
    rfl
  rw [← Function.comp_assoc] at he
  rw [he]
  exact h.comp (enter_mp K _)

include K in
theorem available (r : Fin d) (A : Set (ShiftSpace k)) (hA : MeasurableSet A) :
    Test (E.law false) {z | E.inspect r (z (opposite r)) ∈ A} := by
  rcases E.fixed r with he|⟨hc,h⟩
  · simp only [inspect,he,Function.comp_apply]
    exact Test.marginal (continuous_fst.comp (continuous_fst.comp (continuous_apply (opposite r))))
      (E.static K (opposite r)) (P.read_meas r hA)
  · exact Test.marginal (hc.comp (continuous_fst.comp (continuous_apply (opposite r))))
      (fun s => E.inspect_mp K r s (h s)) hA

theorem actual_cost (r : Fin d) (A : Set (ShiftSpace k)) (hA : MeasurableSet A) :
    Tendsto (fun s => (P.enhanced.diagram.marg (opposite r) : Measure (FaceCode k)).real
      {y | ¬ (E.inspect r (E.mark K s (opposite r) y) ∈ A ↔
        (motion k d a 0).move r (time s) (P.enhanced.read r y) ∈ A)})
      (q : Filter I) (𝓝 0) := by
  apply (E.actual r A hA).congr'
  apply Eventually.of_forall
  intro s
  have h := (P.enhanced.coord_mp (opposite r))
  have hm := ((E.inspect_meas r).comp (E.mark_meas K s (opposite r))) hA
  have hn := (((motion k d a 0).measurable r (time s)).comp (P.enhanced.read_meas r)) hA
  have h1 : MeasurableSet {y | ¬ (E.inspect r (E.mark K s (opposite r) y) ∈ A ↔
      (motion k d a 0).move r (time s) (P.enhanced.read r y) ∈ A)} := (hm.iff hn).compl
  have hw := ((E.read_meas r).comp ((((measurable_pi_apply (opposite r)).comp measurable_fst).prodMk
    ((measurable_pi_apply (opposite r)).comp measurable_snd)).comp (E.now_meas s))) hA
  have hu : MeasurableSet {z : Ω × U | (motion k d a 0).move r (time s) (P.row r z.1) ∈ A} := (((motion k d a 0).measurable r (time s)).comp
    (((P.readable r).mono (P.le (opposite r)) le_rfl).comp (show Measurable (Prod.fst : Ω × U → Ω) from measurable_fst))) hA
  have h2 : MeasurableSet {z | ¬ (E.read r (P.name z.1 (opposite r),E.move s z (opposite r)) ∈ A ↔
        (motion k d a 0).move r (time s) (P.row r z.1) ∈ A)} := (hw.iff hu).compl
  have hp := enter_mp K (P.ρ : Measure Ω)
  dsimp only
  rw [← hp.measureReal_preimage h2.nullMeasurableSet,← h.measureReal_preimage h1.nullMeasurableSet]
  apply congrArg (Measure.real ((P.ρ : Measure Ω).prod unif))
  ext z
  simp only [mem_preimage,mem_ofPred_eq,E.mark_eval,P.enhanced.read_name]
  rfl

end Trial
end Suffix
end Szemeredi.Graph
