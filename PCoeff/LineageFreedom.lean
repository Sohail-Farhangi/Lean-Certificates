module

public import PCoeff.LineageObserve
public import PCoeff.LineageReverse
public import PMix.OrbitFree
public import PMix.TileFreeState

/-! # Absence of connections in every limiting state -/
@[expose] public section
noncomputable section

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation


theorem free_start : FreeCuts U.ch.row (A.Frame (P.pt 0)).w := by
  refine free_of_returns U.docket.sound (A.Frame (P.pt 0)).pos ?_
  intro ε he
  let K := ∑ _i : Fin (n+2), δ⁻¹
  have ht : Tendsto (fun j ↦ P.scale j * K) atTop (𝓝 0) := by
    simpa only [zero_mul] using (P.tends A).mul_const K
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds he)).exists
  let B := (A.Frame (P.pt j))
  obtain ⟨l,hl,hw,_⟩ := (P.from_start A j).path
  have hp := (P.from_start A j).pos
  refine ⟨l,P.scale j • B.w,hl,hw,?_⟩
  rw [total_smul]
  have hk : total B.w ≤ K := Finset.sum_le_sum fun i _ ↦ (A.bounds (P.pt j)).1.1.2 i
  exact (mul_le_mul_of_nonneg_left hk hp.le).trans_lt hj

end Path
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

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
    simpa only [sampleTape,add_zero,Int.toNat_natCast] using tendsto_pi_nhds.mp he 0
  have h₀ : (z 0).1 = u.val := tendsto_nhds_unique hs.fst_nhds (ht.comp hd.tendsto_atTop)
  simpa only [Depth.forward,Depth.atIndex,Nat.cast_zero,sub_zero,Z] using h₀

include A in
theorem Admitted.free_state (u : U.states ω) : FreeCuts U.ch.row u.val.1.1 := by
  obtain ⟨P,rfl⟩ := A.through_state u
  exact P.free_start A

end PMix.Lineage.Atlas
end
