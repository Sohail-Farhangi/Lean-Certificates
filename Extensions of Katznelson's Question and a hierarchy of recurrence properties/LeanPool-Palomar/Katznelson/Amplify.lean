module
public import Katznelson.FullFiber

@[expose] public section
noncomputable section
namespace Katznelson.Steps
open Function Set Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ : Subgroup G} {i : ℕ} {x y z : G ⧸ Γ}
variable {u v : Joint Γ} {α : UnitAddCircle} {g : G} {p : Joint Γ → Joint Γ}

variable {x w : Joint Γ} {a b : ℕ → Joint Γ} {θ : UnitAddCircle} {t : ℕ → ℕ}

theorem amplify (ha : Tendsto a atTop (𝓝 w)) (hb : Tendsto b atTop (𝓝 w))
    (hp : ∀ m, ∃ c, PairAt Γ i c (a m) (b m))
    (hu : Tendsto (fun m => (joint g α)^[t m] (a m)) atTop (𝓝 u))
    (hv : Tendsto (fun m => (joint g α)^[t m] (b m)) atTop (𝓝 v))
    (ht : Tendsto (fun m => ((joint g α)^[t m] (b m)).2 (i+1) -
      ((joint g α)^[t m] (a m)).2 (i+1)) atTop (𝓝 θ)) :
    PairAt Γ (i+1) θ u v := by
  have ht' : Tendsto (fun m => ((joint g α)^[t m] (b m)).2 (i+1) -
      ((joint g α)^[t m] (a m)).2 (i+1)) atTop (𝓝 (v.2 (i+1)-u.2 (i+1))) :=
    ((tendsto_pi_nhds.mp hv.snd_nhds) _).sub ((tendsto_pi_nhds.mp hu.snd_nhds) _)
  refine ⟨?_,?_,tendsto_nhds_unique ht' ht⟩
  · have hh : Linked Γ (i+1) ((w.1,w.1),(u.1,v.1)) := by
      apply (closed_linked Γ (i+1)).mem_of_tendsto
        ((ha.fst_nhds.prodMk_nhds hb.fst_nhds).prodMk_nhds (hu.fst_nhds.prodMk_nhds hv.fst_nhds))
      refine Eventually.of_forall fun m => ?_
      obtain ⟨_,he⟩ := hp m
      simpa only [mem_ofPred,run_fst] using he.1.linked (g^(t m))
    exact hh.diagonal
  intro j hj
  have hh : Tendsto (fun m => ((joint g α)^[t m] (b m)).2 j -
      ((joint g α)^[t m] (a m)).2 j) atTop (𝓝 (v.2 j-u.2 j)) :=
    ((tendsto_pi_nhds.mp hv.snd_nhds) _).sub ((tendsto_pi_nhds.mp hu.snd_nhds) _)
  have he (m : ℕ) : ((joint g α)^[t m] (b m)).2 j -
      ((joint g α)^[t m] (a m)).2 j = (b m).2 j - (a m).2 j := by
    obtain ⟨_,_,h,_⟩ := hp m
    rw [run_stream,run_stream]
    exact Match.stays (i := j) (fun l hl => h l (by omega)) _
  simp_rw [he] at hh
  exact sub_eq_zero.mp ((tendsto_nhds_unique hh
    (((tendsto_pi_nhds.mp hb.snd_nhds) j).sub ((tendsto_pi_nhds.mp ha.snd_nhds) j))).trans (sub_self _))

end Katznelson.Steps
end
