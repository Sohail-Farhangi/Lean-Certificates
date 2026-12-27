module
public import Szemeredi.GraphClosed

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # An experiment exposing the local marks and physical coordinates

The marks include extra independent sampling randomness. A spare
coordinate on each face is reserved for the exact final correction.
The output assembled from the marks only exists in the limiting law.
-/

namespace Diagram

variable {G J Y R X Z I : Type} [Semigroup G] [Fintype J]
  [MeasurableSpace Y] [MeasurableSpace X] [mz : MeasurableSpace Z] [TopologicalSpace Z]
  [BorelSpace Z] [SecondCountableTopology Z] [MetrizableSpace Z]
  (D : Diagram J Y R X) (V : Motions G R X) (p : Ultrafilter G)

structure Experiment (I Z : Type) [mz : MeasurableSpace Z] [TopologicalSpace Z]
  [BorelSpace Z] [SecondCountableTopology Z] [MetrizableSpace Z] where
  L : Filter I
  ne : L.NeBot
  time : I → G
  tend : Tendsto time L (p : Filter G)
  marks : I → J → Y → Z
  meas : ∀ s j, Measurable (marks s j)
  spare : ∀ s j, Spare (D.marg j : Measure Y) (marks s j)
  law : Bool → I → ProbabilityMeasure (Cell J Z)
  realized : ∀ l s, MeasurePreserving (collect (marks s))
    (D.input l : Measure (Cell J Y)) (law l s : Measure (Cell J Z))
  generate : ∀ j, mz = MeasurableSpace.generateFrom
    (observed (fun z : Cell J Z => z j) law)
  result : Bool → ProbabilityMeasure (Cell J Z)
  tend_law : ∀ l, Tendsto (law l) L (𝓝 (result l))
  sample : J → Z → Y
  measurable : ∀ j, Measurable (sample j)
  output : ∀ l, MeasurePreserving (collect sample)
    (result l : Measure (Cell J Z)) (D.ref : Measure (Cell J Y))
  read : R → Z → X
  available : ∀ r A, MeasurableSet A →
    Test (law false) {z | read r (z (D.face r)) ∈ A}
  actual : ∀ r A, MeasurableSet A →
    Tendsto (fun s => (D.marg (D.face r) : Measure Y).real
      {y | ¬ (read r (marks s (D.face r) y) ∈ A ↔ V.move r (time s) (D.row r y) ∈ A)}) L (𝓝 0)
  physical : ∀ r, ∀ᵐ z ∂(result false : Measure (Cell J Z)),
    read r (z (D.face r)) = D.row r (sample (D.face r) (z (D.face r)))

namespace Experiment

variable {D V p} (E : D.Experiment V p I Z)

/-- Readability on the full cell implies readability on a single mark by the diagonal. -/
theorem read_meas (r : R) : Measurable (E.read r) := by
  intro A hA
  have hd : Measurable (fun z : Z => fun _ : J => z) := Measurable.of_eval fun _ => measurable_id
  exact hd (E.available r A hA).measurable

def mix : Measure (Cell J Z) := (E.result false : Measure _) + (E.result true : Measure _)

instance : IsFiniteMeasure E.mix := by unfold mix; infer_instance

theorem mix_ge (l : Bool) : (E.result l : Measure (Cell J Z)) ≤ E.mix := by
  unfold mix
  cases l <;> intro A <;> rw [Measure.add_apply]
  · exact le_self_add
  · exact le_add_self



open scoped symmDiff
theorem bit_sequence (j : J) {v : Z → Bool} (hv : Measurable v) :
    ∃ f : ℕ → Z → Bool, (∀ n, Measurable (f n)) ∧
      (∀ l n, Test (E.law l) {z | f n (z j) = true}) ∧
      Tendsto (fun n => E.mix.real {z | f n (z j) ≠ v (z j)}) atTop (𝓝 0) := by
  let A := v ⁻¹' {true}
  have ha : MeasurableSet A := hv (measurableSet_singleton _)
  let e (z : Cell J Z) := z j
  have he : Measurable e := measurable_pi_apply j
  obtain ⟨U,hu,ht⟩ := bit_approx (E.generate j) (E.mix.map e) ha
  refine ⟨fun n => paint (U n),fun n => paint_meas (hu n).1,?_,?_⟩
  · intro l n
    simp only [paint,decide_eq_true_eq]
    exact (hu n).2 l
  · refine ht.congr' (Eventually.of_forall fun n => ?_)
    rw [Measure.real,Measure.map_apply he (ha.symmDiff (hu n).1)]
    congr 2
    ext z
    by_cases h : z j ∈ U n <;> cases hf : v (z j) <;> simp [A,e,h,hf,paint,Set.mem_symmDiff]

end Experiment
end Diagram
end Szemeredi.Graph
