module

public import PMix.ProbeShort

/-! # Uniform eventual separation for the continuity layers -/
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



variable {S : Set (Fin (n+2) × ℝ)} {k : ℕ → ℕ}
open PMix.Motion

theorem token_motion {ε : ℝ} (he : 0 < ε) :
    ∃ d > 0, ∀ (u : U.states ω) (S : Set (Fin (n+2) × ℝ)), MeasurableSet S →
      ((A.Frame u).area.map (A.Frame u).token) (frontier S) = 0 →
      ∀ s : ℝ, 0 ≤ s →
      (4*ε)^2 < (A.Frame u).area.real ((A.Frame u).fault ((A.Frame u).token ⁻¹' S) s) →
      ∀ᶠ t : ℝ in atTop, d ≤ (A.Frame u).area.real
        ((A.Frame u).fault ((A.Frame u).token ⁻¹' S) t) := by
  obtain ⟨d,hd,h⟩ := A.chain.probe_moves he
  refine ⟨d,hd,?_⟩
  intro u S hm hs s hs₀ hw
  have hu : MapClusterPt u.val atTop (U.cell ω) := u.property
  obtain ⟨b,hb,hc⟩ := hu.tendsto_subseq
  have ht := hb.tendsto_atTop
  obtain ⟨F,hF,hf⟩ := A.samples_short (sq_pos_of_pos he) ht hc hm hs
  obtain ⟨R,hR,hq⟩ := h F (s+1) hF (by positivity)
  have hv := A.hit_displacement (k:=delay U ω s ∘ b) ht hc hs₀
    ((A.delay_limit hs₀).comp ht) hm hs
  filter_upwards [eventually_gt_atTop R] with t ht'
  have h₀ := (hR.trans ht').le
  have hl := A.hit_displacement (k:=delay U ω t ∘ b) ht hc h₀
    ((A.delay_limit h₀).comp ht) hm hs
  refine ge_of_tendsto hl ?_
  filter_upwards [ht.eventually hq,hf,hv.eventually (Ioi_mem_nhds hw),
    ht.eventually ((A.delay_limit h₀).eventually (Ioi_mem_nhds ht'))]
    with j hj hf' hw' hq'
  have hk : R < (U.scaleAt ω (b j))⁻¹ * (delay U ω t (b j) : ℝ) := hq'
  rw [lt_inv_mul_iff₀ (A.scale_pos (b j)),mul_comm] at hk
  have hg : (delay U ω s (b j):ℝ) ≤ (s+1)*U.scaleAt ω (b j) :=
    (Nat.floor_le (mul_nonneg hs₀ (A.scale_pos _).le)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (A.scale_pos _).le)
  exact (hj _ (A.chain.hits_inside _ S) (A.chain.hits_meas _ _)
    (A.chain.hits_name _ _) _ _ (Nat.le_ceil _) hg hw' hf' _ hk.le).le

end Admitted
end PMix.Reversal.Atlas
