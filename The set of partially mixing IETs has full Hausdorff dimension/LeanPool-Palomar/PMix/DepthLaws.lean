module

public import PMix.DepthDistance
public import PMix.PastLawVia
public import PMix.DepthCoupling

/-! # The recorded distance has the law used by the singular-mass estimate -/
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

variable {A z} {ρ : CouplingSpace} {t : ℝ}

theorem Centered.laws_eq (h : z.Centered A t ρ) (i : ℕ) :
    h.coupling.laws i = (z.frameAt i).2.map distances := by
  have hf : MeasurePreserving (z.memory A) (z.law A 0) h.coupling.θ :=
    ⟨z.mmemory A,rfl⟩
  have hh : MeasurePreserving (z.seenGap A i) (z.law A i) ((z.frameAt i).2.map distances) :=
    ⟨z.mseenGap A i,z.distance_record A i⟩
  refine past_law_via _ _ _ hf (z.lower_law A i) hh ?_
  filter_upwards [h.ae_graph] with p hp
  exact Prod.ext rfl (congrArg (fun y ↦ dist (z.locate A i p.1.1) (z.locate A i y)) hp.symm)

end Depth
end PMix.Reversal.Atlas
