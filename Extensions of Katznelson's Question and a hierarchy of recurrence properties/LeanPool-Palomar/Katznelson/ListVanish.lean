module
public import Katznelson.ListOsc

/-! Compactness forces the oscillations of a continuous observable to vanish uniformly over all stream pairs. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists Limit Filter Topology
open scoped Tower.Chain ENNReal

attribute [local instance] streamTop

variable {f : Stream V → ℝ}

theorem osc_zero (hf : Continuous f) : Tendsto (variation f) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun _ ha => Eventually.of_forall (fun t => ha.trans_le (osc_pos f hf t)),?_⟩
  intro ε he
  let F := fun t => records t ∩ {p | ε ≤ score f p}
  have hd : Antitone F := fun _ _ h _ hx => ⟨restrict hx.1 h,hx.2⟩
  have hc (t : ℕ) : IsClosed (F t) :=
    (agree_closed t).inter (isClosed_le continuous_const (score_cont f hf))
  have hx : ∃ k, ¬ (F k).Nonempty := by
    by_contra! hn
    obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
      (fun i => hd (Nat.le_succ i)) hn (hc 0).isCompact hc
    have hi := Set.mem_iInter.mp hp
    have hs : ε ≤ score f p := (hi 0).2
    have eq : p.1 = p.2 := identify (fun i => (hi i).1)
    simp [score,eq,he.not_ge] at hs
  obtain ⟨k,hk⟩ := hx
  filter_upwards [eventually_ge_atTop k] with t ht
  obtain ⟨p,hp,hv⟩ := osc_mem f hf t
  rw [← hv]
  exact lt_of_not_ge (fun he' => hk ⟨p,hd ht ⟨hp,he'⟩⟩)

theorem bounded_test (hf : Continuous f) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |f x| ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_range hf.abs).bddAbove
  exact ⟨max B 0,le_max_right ..,fun x => le_max_of_le_left (hB ⟨x,rfl⟩)⟩

end Katznelson.Refresh
end
