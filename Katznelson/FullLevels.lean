module
public import Katznelson.Amplify
public import Katznelson.GapTimes
public import Katznelson.PairNear

@[expose] public section
noncomputable section
namespace Katznelson.Steps
open Function Set Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ : Subgroup G} {i : ℕ} {x y z : G ⧸ Γ}
variable {u v : Joint Γ} {α : UnitAddCircle} {g : G} {p : Joint Γ → Joint Γ}
variable [CompactSpace (G ⧸ Γ)] [T2Space (G ⧸ Γ)]

variable [FirstCountableTopology (G ⧸ Γ)] {x : Joint Γ}

theorem all_levels (ha : Total α) (g : G) (x : Joint Γ)
    (hΓ : IsClosed (Γ : Set G)) {s : ℕ}
    (hc : (⊤ : Subgroup G).lowerCentralSeries s = ⊥) (i : ℕ) :
    Full g α x i := by
  induction i with
  | zero => exact bottom ha _ _
  | succ i ih =>
    intro θ
    obtain ⟨w,a,b,k,h₁,h₂,h⟩ := approach ih
    obtain ⟨t,ht⟩ := drive ha g a b (i := i)
      (fun m => ⟨k m,(h m).2.2⟩) θ
    let T := joint (Γ := Γ) g α
    let F (m : ℕ) := (T^[t m] (a m),T^[t m] (b m))
    obtain ⟨⟨u,v⟩,σ,hσ,hh⟩ := CompactSpace.tendsto_subseq F
    have hu : u ∈ Orb T x := isClosed_closure.mem_of_tendsto hh.fst_nhds
      (Eventually.of_forall fun m => orbit_forward (h (σ m)).1 _)
    have hv : v ∈ Orb T x := isClosed_closure.mem_of_tendsto hh.snd_nhds
      (Eventually.of_forall fun m => orbit_forward (h (σ m)).2.1 _)
    exact transfer hΓ hc hu hv (amplify (h₁.comp hσ.tendsto_atTop) (h₂.comp hσ.tendsto_atTop)
      (t := t ∘ σ) (fun m => ⟨_,(h (σ m)).2.2.2⟩) hh.fst_nhds hh.snd_nhds (ht.comp hσ.tendsto_atTop))

theorem fill (ha : Total α) (g : G) (x : Joint Γ)
    (hΓ : IsClosed (Γ : Set G)) {s : ℕ}
    (hc : (⊤ : Subgroup G).lowerCentralSeries s = ⊥) (θ : UnitAddCircle) :
    ∃ y ∈ Orb (joint g α) x, x.1 = y.1 ∧ Match s x.2 y.2 ∧ y.2 s = θ := by
  obtain ⟨y,hy,hr,hh,he⟩ := all_levels ha g x hΓ hc s (θ-x.2 s)
  exact ⟨y,hy,finish hΓ hc hr,hh,sub_left_inj.mp he⟩

end Katznelson.Steps
end
