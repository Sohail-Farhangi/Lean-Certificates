module

public import PMix.SeenBoth
public import PMix.Graph

/-! # Joint observations with the original interval pair -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



variable {k : ℕ → ℕ} {J : ProbabilityMeasure Graph}


abbrev Picture := Graph × Plane

def recordAt (U : Atlas n) (ω : ℕ → Fin U.L.m) (j k : ℕ) (p : Plane) : Picture :=
  (observe U ω j k p,(p.1,climb (U.family.parameter ω) k p.1))

def recordLaw (U : Atlas n) (ω : ℕ → Fin U.L.m) (j k : ℕ) : ProbabilityMeasure Picture :=
  squareProb.map (recordAt U ω j k)

include A in
theorem record_mp (j k : ℕ) :
    MeasurePreserving (recordAt U ω j k) (μ.prod μ) (recordLaw U ω j k) :=
  ⟨(A.obs_mp j k).measurable.prodMk
    ((graph_measurable (exchange_preserves (evenOrder n) (U.family.normalized ω)).measurable k).comp
      measurable_fst),rfl⟩

include A in
theorem record_first (j k : ℕ) : (recordLaw U ω j k).map Prod.fst = seen U ω j k := by
  apply ProbabilityMeasure.toMeasure_injective
  change (recordLaw U ω j k : Measure Picture).map Prod.fst = _
  rw [← (A.record_mp j k).map_eq,Measure.map_map measurable_fst (A.record_mp j k).measurable]
  rfl

end Admitted
end PMix.Reversal.Atlas
