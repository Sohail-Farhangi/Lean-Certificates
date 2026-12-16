module
public import Katznelson.TranslatePair

@[expose] public section
noncomputable section
namespace Katznelson.Steps
open Function Set Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ : Subgroup G} {i : ℕ} {x y z : G ⧸ Γ}
variable {u v : Joint Γ} {α : UnitAddCircle} {g : G} {p : Joint Γ → Joint Γ}
variable [CompactSpace (G ⧸ Γ)]

variable [FirstCountableTopology (G ⧸ Γ)] {x : Joint Γ}

theorem approach (hf : Full g α x i) :
    ∃ (w : Joint Γ) (a b : ℕ → Joint Γ) (k : ℕ → ℕ),
      Tendsto a atTop (𝓝 w) ∧ Tendsto b atTop (𝓝 w) ∧ ∀ m,
        a m ∈ Orb (joint g α) x ∧ b m ∈ Orb (joint g α) x ∧
          0 < k m ∧ PairAt Γ i (k m • α) (a m) (b m) := by
  choose v hv hp using fun m : ℕ => hf (m • α)
  obtain ⟨w,f,hf',hw⟩ := CompactSpace.tendsto_subseq v
  refine ⟨w,v ∘ f,(v ∘ f) ∘ Nat.succ,fun n => f (n+1) - f n,hw,
    hw.comp (tendsto_add_atTop_nat 1),fun m => ?_⟩
  have h := hf' (show m < m+1 by omega)
  have h₁ := hp (f m)
  have h₂ := hp (f (m+1))
  refine ⟨hv _,hv _,Nat.sub_pos_of_lt h,h₁.1.symm.trans h₂.1,fun j hj =>
    (h₂.2.1 j hj).trans (h₁.2.1 j hj).symm,?_⟩
  change _ = (f (m+1) - f m) • α
  have he : (f (m+1) - f m) • α = f (m+1) • α - f m • α := by
    rw [eq_sub_iff_add_eq,← add_nsmul,Nat.sub_add_cancel h.le]
  rw [he,← h₂.2.2,← h₁.2.2]
  exact (sub_sub_sub_cancel_right ..).symm

end Katznelson.Steps
end
