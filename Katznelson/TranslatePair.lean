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
variable [CompactSpace (G ⧸ Γ)] [T2Space (G ⧸ Γ)]

theorem transfer {x : Joint Γ} {θ : UnitAddCircle}
    (hΓ : IsClosed (Γ : Set G)) {s : ℕ}
    (hc : (⊤ : Subgroup G).lowerCentralSeries s = ⊥)
    (hu : u ∈ Orb (joint g α) x) (hv : v ∈ Orb (joint g α) x)
    (h : PairAt Γ i θ u v) :
    ∃ y ∈ Orb (joint g α) x, PairAt Γ i θ x y := by
  let T := joint (Γ := Γ) g α
  have hd : ∀ p ∈ Env T, Injective p := fun p hp _ _ he =>
    Prod.ext (finish hΓ hc (fst_deeper hp he s)) (funext (snd_equal hp he.symm))
  have hx := recover (joint_cont _ _) hd hu
  let A := {p : Joint Γ × Joint Γ | PairAt Γ i θ p.1 p.2} ∩
    Prod.snd ⁻¹' Orb T x
  have hA : IsCompact A :=
    ((closed_pair Γ i θ).inter (isClosed_closure.preimage continuous_snd)).isCompact
  have hx' : x ∈ Prod.fst '' A := by
    refine closure_minimal ?_ (hA.image continuous_fst).isClosed hx
    rintro _ ⟨n,rfl⟩
    exact ⟨(T^[n+1] u,T^[n+1] v),⟨h.run _,orbit_forward hv _⟩,rfl⟩
  obtain ⟨⟨a,y⟩,⟨hy,hz⟩,rfl⟩ := hx'
  exact ⟨y,hz,hy⟩

omit [T2Space (G ⧸ Γ)] in
theorem bottom (ha : Total α) (x : Joint Γ) (g : G) :
    Full g α x 0 := by
  intro θ
  let f : Joint Γ → UnitAddCircle := fun y => y.2 0
  have hf : Continuous f := (continuous_apply _).comp continuous_snd
  have h : x.2 0 + θ ∈ f '' Orb (joint g α) x := by
    refine closure_minimal ?_ (isClosed_closure.isCompact.image hf).isClosed
      (ha.hit (x.2 0) (x.2 0 + θ))
    rintro _ ⟨n,rfl⟩
    exact ⟨_,subset_closure ⟨n,rfl⟩,by simp only [f,run_stream,first]⟩
  obtain ⟨y,hy,he⟩ := h
  exact ⟨y,hy,base _ _,fun j hj => by omega,by change f y - _ = _; rw [he,add_sub_cancel_left]⟩

end Katznelson.Steps
end
