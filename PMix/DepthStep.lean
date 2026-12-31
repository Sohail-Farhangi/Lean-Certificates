module

public import PMix.DepthBase

/-! # The measured return from each depth to its predecessor -/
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

theorem returns (i : ℕ) :
    Return (A.layout (z.state (i+1))).board (A.layout (z.state i)).board (z.step i) :=
  A.returns (z.link A i)

theorem step_law (i : ℕ) :
    MeasurePreserving (Prod.map (Return.pairMap (z.C A (i+1)) (z.C A i) (z.step i))
      (id : Plane → Plane)) (z.law A i) (z.law A (i+1)) := by
  obtain ⟨b,k,_,_,h,h'⟩ := realize_adjacent (actual_move z.property (-((i+1:ℕ):ℤ)))
  rw [(z.adjacent i).1] at h
  rw [(z.adjacent i).2] at h'
  exact A.joint_step (b := b) (k := k) (u := z.state (i+1)) (v := z.state i)
    (z.link A i) h.fst_nhds h'.fst_nhds h.snd_nhds h'.snd_nhds

end Depth
end PMix.Reversal.Atlas
