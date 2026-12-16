module
public import Katznelson.FullFiber
public import Katznelson.DenseTurns

@[expose] public section
noncomputable section
namespace Katznelson.Steps
open Function Set Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ : Subgroup G} {i : ℕ} {x y z : G ⧸ Γ}
variable {u v : Joint Γ} {α : UnitAddCircle} {g : G} {p : Joint Γ → Joint Γ}

theorem drive (ha : Total α) (g : G) (a b : ℕ → Joint Γ)
    (h : ∀ m, ∃ k : ℕ, 0 < k ∧ PairAt Γ i (k • α) (a m) (b m))
    (θ : UnitAddCircle) :
    ∃ t : ℕ → ℕ, Tendsto (fun m => ((joint g α)^[t m] (b m)).2 (i+1) -
      ((joint g α)^[t m] (a m)).2 (i+1)) atTop (𝓝 θ) := by
  have take (m : ℕ) :
      ∃ t : ℕ, dist (((joint g α)^[t] (b m)).2 (i+1) -
        ((joint g α)^[t] (a m)).2 (i+1)) θ < 1/(m+1:ℝ) := by
    obtain ⟨k,hk,_,hh,hd⟩ := h m
    let c := (b m).2 (i+1) - (a m).2 (i+1)
    obtain ⟨t,ht⟩ := (ha k hk).exists_dist_lt (θ-c) (by positivity : (0:ℝ) < 1/(m+1:ℝ))
    refine ⟨t,?_⟩
    rw [run_stream,run_stream,hh.grows,hd,dist_comm]
    change dist θ (c + t • (k • α)) < _
    rw [← dist_add_right (θ-c) _ c,sub_add_cancel,add_comm _ c] at ht
    exact ht
  choose t ht using take
  exact ⟨t,tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
    (fun _ => dist_nonneg) (fun m => (ht m).le))⟩

end Katznelson.Steps
end
