module

public import PMix.TapeActual

/-! # Realizability survives a second extraction in the past -/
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

theorem actual_move (hz : z ∈ U.actual ω) (i : ℤ) : move i z ∈ U.actual ω := by
  obtain ⟨b,k,hb,hk,ht⟩ := actual_realize hz
  let d j := ((b j:ℤ)+i).toNat
  have hd : Tendsto d atTop atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [hb.eventually (eventually_ge_atTop (n+(-i).toNat))] with j hj
    unfold d
    omega
  apply actual_of hd hk
  refine ((continuous_move i).continuousAt.tendsto.comp ht).congr' ?_
  filter_upwards [hb.eventually (eventually_ge_atTop (-i).toNat)] with j hj
  funext a
  simp only [Function.comp_apply,move,tape]
  congr 1
  unfold d
  omega

theorem actual_shadow (hz : z ∈ U.actual ω) (hw : w ∈ shadow z) : w ∈ U.actual ω :=
  actual_closed.mem_of_mapClusterPt (show MapClusterPt w atTop (past z) from hw)
    (Eventually.of_forall fun j ↦ actual_move hz (-j))

include A in
theorem Admitted.tape_in (hz : z ∈ U.actual ω) (i : ℤ) :
    z i ∈ U.boundsFor ω δ D.B := by
  obtain ⟨b,k,_,_,ht⟩ := actual_realize hz
  have h := tendsto_pi_nhds.mp ht i
  exact A.compact_bounds.isClosed.mem_of_tendsto h (.of_forall fun _ ↦ A.screen_in _ _)

end PMix.Reversal.Atlas
