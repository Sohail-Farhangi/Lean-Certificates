module

public import PCoeff.TiltBounds
public import PCoeff.Data

/-! # A critical rate for unrestricted word growth -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

namespace Gauge
open Real
open scoped Classical
variable {ι : Type*} (G : Gauge ι) {p q : ℝ} {m n : ℕ}


def rareRates : Set ℝ :=
  {c | Tendsto (fun n ↦ G.mass (G.long c n) G.b) atTop (𝓝 0)}

def rateCut := sInf G.rareRates

theorem cap_mem : G.cap ∈ G.rareRates := by
  have h := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := 0)) h
    (fun _ ↦ G.mass_nn _ _) (G.tail (right_mem_Icc.mpr G.ab.le) (by linarith [G.ab]))

variable {X : Type*} {L : ℝ → Window ι X}

theorem rare_lb (D : Data G L) (c : ℝ) (hc : c ∈ G.rareRates) : G.z ≤ c := by
  by_contra! hn
  change Tendsto _ atTop (𝓝 0) at hc
  obtain ⟨n,h⟩ := (hc.eventually (gt_mem_nhds D.vpos)).exists
  have h' : G.long c n = Set.univ := Set.eq_univ_of_forall fun w ↦ by
    change c*n ≤ _
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hn.le (Nat.cast_nonneg n)).trans (G.large n w)
  rw [h'] at h
  exact (D.full n).not_ge (le_of_lt h)

theorem rate_pos (D : Data G L) : 0 < G.rateCut :=
  G.zpos.trans_le <| le_csInf ⟨_,G.cap_mem⟩ (G.rare_lb D)

theorem upper_rate {c : ℝ} (hc : G.rateCut < c) : c ∈ G.rareRates := by
  obtain ⟨b,hb,hbc⟩ := exists_lt_of_csInf_lt (show G.rareRates.Nonempty from ⟨_,G.cap_mem⟩) hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := 0))
    (show Tendsto _ atTop (𝓝 0) from hb) (fun _ ↦ G.mass_nn _ _) ?_
  intro n
  exact G.mass_subset (right_mem_Icc.mpr G.ab.le) fun _ h ↦
    le_trans (mul_le_mul_of_nonneg_right hbc.le (Nat.cast_nonneg n)) h

theorem frequent_rate (D : Data G L) {c : ℝ} (hc : c < G.rateCut) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∃ n ≥ N, ε ≤ G.mass (G.long c n) G.b := by
  by_contra! hn
  apply hc.not_ge
  apply csInf_le (s := G.rareRates) ⟨G.z,G.rare_lb D⟩
  apply tendsto_order.mpr
  constructor
  · exact fun _ hb ↦ Eventually.of_forall fun n ↦ hb.trans_le (G.mass_nn _ _)
  intro ε he
  obtain ⟨N,hN⟩ := hn ε he
  exact eventually_atTop.2 ⟨N,hN⟩

end Gauge
end Pressure
end PMix.Fixed
