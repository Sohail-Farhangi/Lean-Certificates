module

public import PMix.TileEdges
public import PMix.BundleBase

/-! # Persistence of an interior transition under perturbations -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Figure
open PMix.Rauzy PMix.Sectors PMix.Wedge PMix.Window Set Filter
open scoped Matrix Topology
variable {n : ℕ} {w r : Fin (n+1) → ℝ} {i k : Fin (n+1)}


theorem Edge.persists {u : ℕ → Fin (n+1) → ℝ} (he : Edge w i k)
    (h : Tendsto u atTop (𝓝 w)) :
    ∃ a b, a < b ∧ ∀ᶠ j in atTop, right (u j) i ≤ a ∧ b ≤ right (u j) i+u j i ∧
      left (u j) k ≤ a ∧ b ≤ left (u j) k+u j k := by
  obtain ⟨a,ha,h₁⟩ := exists_between he
  obtain ⟨b,hb,h₂⟩ := exists_between h₁
  have hr : Tendsto (fun j ↦ right (u j) i) atTop (𝓝 (right w i)) :=
    (position_cont (reversal n).bottom i).continuousAt.tendsto.comp h
  have hl : Tendsto (fun j ↦ left (u j) k) atTop (𝓝 (left w k)) :=
    (position_cont (reversal n).top k).continuousAt.tendsto.comp h
  obtain ⟨hri,hlk⟩ := max_lt_iff.mp ha
  obtain ⟨hi,hk⟩ := lt_min_iff.mp h₂
  refine ⟨a,b,hb,?_⟩
  filter_upwards [hr.eventually (gt_mem_nhds hri),hl.eventually (gt_mem_nhds hlk),
    (hr.add (tendsto_pi_nhds.mp h i)).eventually (lt_mem_nhds hi),
    (hl.add (tendsto_pi_nhds.mp h k)).eventually (lt_mem_nhds hk)] with j hj hk' hu hv
  exact ⟨le_of_lt hj,le_of_lt hu,le_of_lt hk',le_of_lt hv⟩

end PMix.Reversal.Figure
