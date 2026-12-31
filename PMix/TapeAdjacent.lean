module

public import PMix.TapeShift

/-! # Every adjacent pair of limit records has one common realization -/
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

variable {z w : U.Tape} {b k : ℕ → ℕ} {ρ : CouplingSpace}

theorem realize_adjacent (hz : z ∈ U.actual ω) :
    ∃ b k : ℕ → ℕ, Tendsto b atTop atTop ∧ Tendsto k atTop atTop ∧
      Tendsto (fun j ↦ U.screen ω (b j) (k j)) atTop (𝓝 (z 0)) ∧
      Tendsto (fun j ↦ U.screen ω (b j+1) (k j)) atTop (𝓝 (z 1)) := by
  obtain ⟨b,k,hb,hk,ht⟩ := actual_realize hz
  refine ⟨b,k,hb,hk,?_,?_⟩
  · simpa only [tape,add_zero,Int.toNat_natCast] using tendsto_pi_nhds.mp ht 0
  have he (j : ℕ) : ((j:ℤ)+1).toNat = j+1 := by omega
  simpa only [tape,he] using tendsto_pi_nhds.mp ht 1

theorem actual_state (hz : z ∈ U.actual ω) : (z 0).1 ∈ U.states ω := by
  obtain ⟨b,k,hb,_,ht,_⟩ := realize_adjacent hz
  exact MapClusterPt.of_comp hb (show Tendsto (U.cell ω ∘ b) atTop (𝓝 (z 0).1) from
    ht.fst_nhds).mapClusterPt

include A in
theorem Admitted.actual_link (hz : z ∈ U.actual ω) : U.Link (z 0).1 (z 1).1 := by
  obtain ⟨b,k,_,_,ht,hs⟩ := realize_adjacent hz
  exact U.link_closed.mem_of_tendsto (ht.fst_nhds.prodMk_nhds hs.fst_nhds)
    (.of_forall fun j ↦ U.cell_link ω A.reg (b j))

end PMix.Reversal.Atlas
