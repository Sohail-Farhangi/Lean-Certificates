module

public import PMix.ChartMassLimit

/-! # Simultaneous displacement threshold for all limiting charts -/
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



theorem uniform_motion :
    ∃ ε R : ℝ, 0 < ε ∧ 0 < R ∧ ∀ (u : U.states ω) (i : Fin (n+2)),
      MeasurableSet (A.target u i) ∧ (A.Frame u).Layer (A.target u i) ∧
      ∀ t : ℝ, R < t → 2*ε < (A.Frame u).area.real ((A.Frame u).fault (A.target u i) t) := by
  obtain ⟨ε,R,he,hr,h⟩ := A.chain.blocks_move
  refine ⟨ε/4,R,by positivity,hr,fun u i ↦
    ⟨(slice_meas _ _ _).preimage (A.Frame u).read_meas,layer_slice (A.Frame u),?_⟩⟩
  have hs : MapClusterPt u.val atTop (U.cell ω) := u.property
  obtain ⟨b,hb,hc⟩ := hs.tendsto_subseq
  intro t ht
  have ht' := (hr.trans ht).le
  have hm := A.mass_limit (u := u) i ht' hb.tendsto_atTop hc
  refine lt_of_lt_of_le (b := ε) (by linarith) (ge_of_tendsto hm ?_)
  filter_upwards [hb.tendsto_atTop.eventually h,hb.tendsto_atTop.eventually A.delay_fits,
    hb.tendsto_atTop.eventually ((A.delay_limit ht').eventually (Ioi_mem_nhds ht))]
    with j hj hf hq
  have hq' : R < (U.scaleAt ω (b j))⁻¹ * (delay U ω t (b j) : ℝ) := hq
  rw [lt_inv_mul_iff₀ (A.scale_pos (b j)),mul_comm] at hq'
  exact (hj _ hf i _ hq'.le).le

end Admitted
end PMix.Reversal.Atlas
