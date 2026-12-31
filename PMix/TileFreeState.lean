module

public import PMix.OrbitFree
public import PMix.DepthPath

/-! # A path through any limit state and freedom of its cuts -/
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

include A in
theorem Admitted.through_state (u : U.states ω) : ∃ P : U.Path ω, P.pt 0 = u := by
  obtain ⟨b,hb,ht⟩ := (show MapClusterPt u.val atTop (U.cell ω) from u.property).tendsto_subseq
  obtain ⟨z,d,hd,he⟩ := A.tape_extract b b
  have hh := hb.tendsto_atTop.comp hd.tendsto_atTop
  have hz := actual_of (b:=b ∘ d) (k:=b ∘ d) hh hh he
  let Z : Depth U ω := ⟨z,hz⟩
  refine ⟨Z.forward A 0,Subtype.ext ?_⟩
  have hs : Tendsto (fun j ↦ U.screen ω (b (d j)) (b (d j))) atTop (𝓝 (z 0)) := by
    simpa only [tape,add_zero,Int.toNat_natCast] using tendsto_pi_nhds.mp he 0
  have h₀ : (z 0).1 = u.val := tendsto_nhds_unique hs.fst_nhds (ht.comp hd.tendsto_atTop)
  simpa only [Depth.forward,Depth.atIndex,Nat.cast_zero,sub_zero,Z] using h₀

include A in
theorem Admitted.free_state (u : U.states ω) : FreeCuts (reversal (n+1)) u.val.1.1 := by
  obtain ⟨P,rfl⟩ := A.through_state u
  exact P.free_start A

end PMix.Reversal.Atlas
