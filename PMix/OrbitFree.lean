module

public import PMix.ProbePull
public import PMix.FreeCuts

/-! # Excluding connections on the limiting charts without width independence -/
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

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation


theorem free_start : FreeCuts (reversal (n+1)) (A.layout (P.pt 0)).board.w := by
  refine free_of_returns (reversal_valid _) (A.layout (P.pt 0)).board.pos ?_
  intro ε he
  let K := ∑ _i : Fin (n+2), δ⁻¹
  have ht : Tendsto (fun j ↦ P.scale j * K) atTop (𝓝 0) := by
    simpa only [zero_mul] using (P.tends A).mul_const K
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds he)).exists
  let B := (A.layout (P.pt j)).board
  obtain ⟨l,hl,hw,_⟩ := (P.from_start A j).path
  have hp := (P.from_start A j).pos
  refine ⟨l,P.scale j • B.w,hl,
    hl.width_iff.mpr ⟨fun i ↦ mul_pos hp (B.pos i),hw⟩,?_⟩
  rw [total_smul]
  have hk : total B.w ≤ K := Finset.sum_le_sum fun i _ ↦ (A.bounds (P.pt j)).1.1.2 i
  exact (mul_le_mul_of_nonneg_left hk hp.le).trans_lt hj

end Path
end PMix.Reversal.Atlas
