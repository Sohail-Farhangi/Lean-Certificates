module
public import Szemeredi.GraphRead
public import Szemeredi.GraphRealize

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
/-! # Implementing a local sampling rule by actual admissible face maps -/

variable {p : Ultrafilter Gamma}

def experiment (ht : Tendsto time (q : Filter I) (p : Filter Gamma)) :
    P.enhanced.diagram.Experiment (motion k d a 0) p I (Mark k B) where
  L := (q : Filter I)
  ne := inferInstance
  time := time
  tend := ht
  marks := E.mark K
  meas := E.mark_meas K
  spare := E.spare K
  law := E.law
  realized := E.realized K
  generate j := Bits.generate j _
  result := E.result
  tend_law := E.tends
  sample := E.send
  measurable := E.send_meas
  output := E.send_mp
  read := E.inspect
  available := E.available K
  actual := E.actual_cost K
  physical := E.read_limit

include E in
theorem reached (ht : Tendsto time (q : Filter I) (p : Filter Gamma)) (i : Fin d) :
    Reached μ p a d := by
  obtain ⟨F⟩ := supply_exists (η.prod τ)
  exact P.enhanced.reached i (E.experiment F ht).admissible

end Trial
end Suffix
end Szemeredi.Graph
