module

public import PMix.ChartDelay
public import PMix.TrailStable

/-! # A uniform lower bound for all limiting roofs -/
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

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



include A in
theorem min_roof (u : U.states ω) (i : Fin (n+2)) : δ ≤ u.val.1.2 i := by
  have h : MapClusterPt u.val atTop (U.cell ω) := u.property
  obtain ⟨b,_,ht⟩ := h.tendsto_subseq
  apply ge_of_tendsto (tendsto_pi_nhds.mp ht.fst_nhds.snd_nhds i)
  refine Eventually.of_forall fun j ↦ ?_
  change δ ≤ (U.scaleAt ω (b j))⁻¹ * U.roofAt ω (b j) i
  rw [le_inv_mul_iff₀ (A.scale_pos _),mul_comm]
  exact (A.reg.at_height _).spread _

end Admitted
end PMix.Reversal.Atlas
