module
public import Szemeredi.GraphBatch

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward


theorem Spare.map {Y Z B : Type} [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace B] {μ : Measure Y} [IsProbabilityMeasure μ] {t : Y → Z} {w : Z → B}
    (h : Spare μ t) (ht : Measurable t) (hw : Measurable w) : Spare μ (w ∘ t) := by
  obtain ⟨u,hu⟩ := h
  have hm : MeasurePreserving w (μ.map t) (μ.map (w ∘ t)) :=
    ⟨hw, Measure.map_map hw ht⟩
  exact ⟨u,(hm.prod (MeasurePreserving.id volume)).comp hu⟩

theorem tends_measure_of_avoid {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≤ ν) {A W : ℕ → Set Ω} {B : Set Ω}
    (ht : Tendsto (fun n => ν.real (W n)) atTop (𝓝 0))
    (he : ∀ n z, z ∉ W n → (z ∈ A n ↔ z ∈ B)) :
    Tendsto (fun n => μ.real (A n)) atTop (𝓝 (μ.real B)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  refine ((bound_off μ (he n)).trans ?_).trans_lt hn
  exact ENNReal.toReal_mono (measure_ne_top _ _) (h _)

namespace Diagram.Experiment

variable {G J Y R X Z I U : Type} [Semigroup G] [Fintype J]
  [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Z] [TopologicalSpace Z]
  [BorelSpace Z] [SecondCountableTopology Z] [MetrizableSpace Z]
  {D : Diagram J Y R X} {V : Motions G R X} {p : Ultrafilter G}
  {E : D.Experiment V p I Z} [Fintype U] {code : J → Y → U → Bool}


namespace Batch
variable (H : E.Batch code)

def predict (i : ℕ × I) (j : J) := H.f i.1 j ∘ E.marks i.2 j

omit [Fintype U] in
theorem prediction_meas (i : ℕ × I) (j : J) : Measurable (H.predict i j) :=
  (H.meas i.1 j).comp (E.meas i.2 j)

theorem joint (l : Bool) (n : ℕ) (A : Set (J → U → Bool)) :
    Test (E.law l) (collect (H.f n) ⁻¹' A) := by
  let x (z : Cell J Z) (a : J × U) := H.f n a.1 (z a.1) a.2
  exact Test.read_bits (x := x) (fun a => H.bits l n a.1 a.2)
    {b | (fun j u => b (j,u)) ∈ A}

theorem law (hm : ∀ j, Measurable (code j)) (l : Bool) (A : Set (J → U → Bool)) :
    Tendsto (fun i => (D.input l : Measure (Cell J Y)).real (collect (H.predict i) ⁻¹' A))
      ((atTop : Filter ℕ).curry E.L)
      (𝓝 ((D.ref : Measure (Cell J Y)).real (collect code ⁻¹' A))) := by
  classical
  have ha : MeasurableSet A := (Set.toFinite A).measurableSet
  rw [← (E.output l).measureReal_preimage (ha.preimage (measurable_collect hm)).nullMeasurableSet]
  apply tendsto_iterated (g := fun n =>
    (E.result l : Measure (Cell J Z)).real (collect (H.f n) ⁻¹' A))
  · intro n
    have ht := H.joint l n A
    refine (ht.tendsto (E.tend_law l)).congr' (Eventually.of_forall fun s => ?_)
    exact ((E.realized l s).measureReal_preimage ht.measurable.nullMeasurableSet).symm
  · refine tends_measure_of_avoid (E.mix_ge l) H.error ?_
    intro n z hz
    have h : collect (H.f n) z = E.samples code z := not_not.mp hz
    exact Iff.of_eq (congrArg (· ∈ A) h)

end Batch
end Diagram.Experiment
end Szemeredi.Graph
