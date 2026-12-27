module
public import Szemeredi.GraphLimitPhysics

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

namespace Diagram.Experiment
variable {G J Y R X Z I U : Type} [Semigroup G] [Fintype J]
  [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Z] [TopologicalSpace Z]
  [BorelSpace Z] [SecondCountableTopology Z] [MetrizableSpace Z]
  {D : Diagram J Y R X} {V : Motions G R X} {p : Ultrafilter G}
  {E : D.Experiment V p I Z} [Fintype U]
  {F : Finset (RowIndex R X)} {K : Finset (LawIndex J Y)}
  {C : Recording D F K (U → Bool)}


def Batch.simulation (H : E.Batch C.code) : C.Simulation V p where
  Idx := ℕ × I
  L := (atTop : Filter ℕ).curry E.L
  ne := by
    have := E.ne
    exact neBot_curry _ _
  time i := E.time i.2
  tend := fun _ ha => eventually_curry_iff.mpr (Eventually.of_forall fun _ => E.tend ha)
  predict := H.predict
  meas := H.prediction_meas
  free j := Or.inr fun i => (E.spare i.2 j).map (E.meas i.2 j) (H.meas i.1 j)
  law := H.law C.meas
  physics := H.physics

theorem simulable (E : D.Experiment V p I Z) : D.Simulable V p := by
  classical
  intro F K
  obtain ⟨H⟩ := E.approx _ (D.recording F K).meas
  exact ⟨Batch.simulation (C := D.recording F K) H⟩

theorem admissible [StandardBorelSpace Y] (E : D.Experiment V p I Z) :
    ((D.present V).admissible p).Nonempty :=
  E.simulable.admissible

end Diagram.Experiment
end Szemeredi.Graph
