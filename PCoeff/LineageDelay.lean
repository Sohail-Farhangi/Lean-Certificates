module

public import PCoeff.LineageFrames
public import PMix.ChartDelay
public import PMix.ChartMinimum

/-! # The delay scale and actual lower bounds for each limiting floor -/
@[expose] public section
noncomputable section

section
namespace PMix.Lineage.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



def chain : Chain U.docket (U.parameter ω) D δ U.ch.eps U.initialHeight ω :=
  ⟨U.normalized ω,U.ch.small,A.reg,U.stage ω,U.refines ω⟩

include A in
theorem scale_pos (j : ℕ) : 0 < U.scaleAt ω j := (A.reg.at_height j).pos

include A in
theorem scale_top : Tendsto (U.scaleAt ω) atTop atTop := scales_top A.reg

def delay (U : Atlas n) (ω : ℕ → Fin U.m) (t : ℝ) (j : ℕ) : ℕ := ⌊t * U.scaleAt ω j⌋₊

include A in
theorem delay_limit (ht : 0 ≤ t) :
    Tendsto (fun j ↦ (U.scaleAt ω j)⁻¹ * (delay U ω t j : ℝ)) atTop (𝓝 t) := by
  have hz : Tendsto (fun _ : ℕ ↦ t) atTop (𝓝 t) := tendsto_const_nhds
  have hlow := hz.sub A.scale_top.inv_tendsto_atTop
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hz ?_ ?_
  · intro j
    dsimp only [delay]
    rw [le_inv_mul_iff₀ (A.scale_pos j),mul_sub,Pi.inv_apply,mul_inv_cancel₀ (A.scale_pos j).ne']
    linarith only [Nat.lt_floor_add_one (t * U.scaleAt ω j)]
  intro j
  dsimp only [delay]
  rw [inv_mul_le_iff₀ (A.scale_pos j),mul_comm (U.scaleAt ω j) t]
  exact Nat.floor_le (mul_nonneg ht (A.scale_pos j).le)

theorem delay_fits : ∀ᶠ j in atTop, A.chain.Fits j (delay U ω (δ / 6) j) := by
  have ht := A.scale_top.const_mul_atTop A.reg.rich.pos
  filter_upwards [ht.eventually (eventually_ge_atTop 24)] with j hj
  change 24 ≤ δ * U.scaleAt ω j at hj
  constructor
  · change δ * U.scaleAt ω j / 8 ≤ (⌊δ/6 * U.scaleAt ω j⌋₊:ℝ)
    linarith only [hj,Nat.lt_floor_add_one (δ/6 * U.scaleAt ω j)]
  intro i
  rw [← Nat.cast_le (α := ℝ),Nat.cast_mul,Nat.cast_ofNat]
  refine le_trans ?_ (A.chain.clock_below j i)
  change 4 * (⌊δ/6 * U.scaleAt ω j⌋₊:ℝ) ≤ δ * U.scaleAt ω j
  linarith only [hj,Nat.floor_le (show 0 ≤ δ/6 * U.scaleAt ω j by linarith only [hj])]

end Admitted
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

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
end PMix.Lineage.Atlas
end
