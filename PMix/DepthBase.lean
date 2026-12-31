module

public import PMix.TapeMatch
public import PMix.ChartAttain

/-! # The successive earlier charts of an actual limit -/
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


def Depth (U : Atlas n) (ω : ℕ → Fin U.L.m) := ↥(U.actual ω)

namespace Depth
variable (z : Depth U ω)

def frameAt (i : ℕ) := z.val (-(i:ℤ))

def state (i : ℕ) : U.states ω :=
  ⟨(z.frameAt i).1,by
    have h := actual_state (actual_move z.property (-(i:ℤ)))
    simpa only [move,zero_add,frameAt] using h⟩

abbrev C (i : ℕ) := A.Frame (z.state i)

def law (i : ℕ) := A.joint (z.state i) (z.frameAt i).2

def step (i : ℕ) := (z.state (i+1)).val.2.1

theorem adjacent (i : ℕ) :
    move (-((i+1:ℕ):ℤ)) z.val 0 = z.frameAt (i+1) ∧
    move (-((i+1:ℕ):ℤ)) z.val 1 = z.frameAt i := by
  simp only [move,zero_add,frameAt,show 1 + -((i+1:ℕ):ℤ) = -(i:ℤ) by omega,and_self]

include A in
theorem link (i : ℕ) : U.Link (z.state (i+1)).val (z.state i).val := by
  have h := A.actual_link (actual_move z.property (-((i+1:ℕ):ℤ)))
  rw [(z.adjacent i).1,(z.adjacent i).2] at h
  exact h

end Depth
end PMix.Reversal.Atlas
