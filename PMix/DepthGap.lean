module

public import PMix.DepthCenter
public import PMix.DepthLower
public import PMix.SingularSlice

/-! # Observed distance and the coupling at the center -/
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

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096


namespace Depth
variable (z : Depth U ω)

def locate (i : ℕ) := (z.C A i).read ∘ z.lower A i

def gap (t : ℝ) (i : ℕ) (p : (z.C A 0).Points) : ℝ :=
  dist (z.locate A i p) (z.locate A i ((z.C A 0).V.move t p))

theorem mlocate (i : ℕ) : Measurable (z.locate A i) :=
  (z.C A i).read_meas.comp (z.lower_mp A i).measurable

theorem mgap (t : ℝ) (i : ℕ) : Measurable (z.gap A t i) :=
  (z.mlocate A i).dist ((z.mlocate A i).comp ((z.C A 0).vertical_meas t))

def memory := Prod.map (Prod.fst : (z.C A 0).Pair → (z.C A 0).Points) (id : Plane → Plane)

theorem mmemory : Measurable (z.memory A) := measurable_fst.prodMap measurable_id

theorem prob_law (i : ℕ) : IsProbabilityMeasure (z.law A i) := by
  change IsProbabilityMeasure (A.joint (z.state i) (z.frameAt i).2)
  constructor
  rw [← (A.joint_mp _ _).measure_preimage MeasurableSet.univ.nullMeasurableSet,
    preimage_univ,measure_univ]

variable {A z} {ρ : CouplingSpace} {t : ℝ}

theorem Centered.source (h : z.Centered A t ρ) :
    MeasurePreserving (Prod.fst ∘ z.memory A) (z.law A 0) (z.C A 0).area := by
  have hp := A.joint_first (z.state 0) (z.frameAt 0).2
  refine ⟨measurable_fst.comp (z.mmemory A),?_⟩
  change (z.law A 0).map (Prod.fst ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_fst measurable_fst]
  unfold law
  rw [hp.map_eq,← h.graph.map_eq,Measure.map_map measurable_fst h.graph.measurable]
  exact Measure.map_id

end Depth
end PMix.Reversal.Atlas
