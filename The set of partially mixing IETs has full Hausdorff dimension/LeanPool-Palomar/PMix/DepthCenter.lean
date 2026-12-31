module

public import PMix.DepthScale
public import PMix.ActualCenter

/-! # An actual history with prescribed center -/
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

structure Centered (t : ℝ) (ρ : CouplingSpace) : Prop where
  pos : 0 < t
  old : (z.frameAt 0).2.map Prod.snd = ρ
  graph : MeasurePreserving (pairWith ((z.C A 0).V.move t)) (z.C A 0).area
    (A.intrinsic (z.state 0) ((z.frameAt 0).2.map Prod.fst))

theorem choose_center {ρ : CouplingSpace}
    (hρ : GraphLimit (exchange (evenOrder n) (U.family.parameter ω)) ρ) :
    ∃ (z : U.Depth ω) (t : ℝ), z.Centered A t ρ := by
  obtain ⟨w,hw,t,ht,b,k,hk,hc,ho⟩ := A.graph_tape hρ
  let y : U.Depth ω := ⟨w,hw⟩
  have h : y.frameAt 0 = w 0 := by simp [frameAt,y]
  refine ⟨y,t,ht,by rw [h]; exact ho,?_⟩
  rw [← h] at hc
  exact A.center_law (u := y.state 0)
    ht.le hk hc.fst_nhds hc.snd_nhds

end Depth
end PMix.Reversal.Atlas
