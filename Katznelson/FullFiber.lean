module
public import Katznelson.DepthDistal

@[expose] public section
noncomputable section
namespace Katznelson.Steps
open Function Set Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Γ : Subgroup G} {i : ℕ} {x y z : G ⧸ Γ}
variable {u v : Joint Γ} {α : UnitAddCircle} {g : G} {p : Joint Γ → Joint Γ}

/-- A pair with the same lower jet, a prescribed displacement on the
next circle, and equal homogeneous coordinates to depth i. -/
def PairAt (Γ : Subgroup G) (i : ℕ) (θ : UnitAddCircle) (x y : Joint Γ) : Prop :=
  Rel Γ i x.1 y.1 ∧ Match i x.2 y.2 ∧ y.2 i - x.2 i = θ

theorem closed_pair (Γ : Subgroup G) (i : ℕ) (θ : UnitAddCircle) :
    IsClosed {p : Joint Γ × Joint Γ | PairAt Γ i θ p.1 p.2} := by
  unfold PairAt Match
  simp only [ofPred_and,ofPred_forall]
  refine ((closed_rel Γ i).preimage (continuous_fst.fst.prodMk continuous_snd.fst)).inter
    (IsClosed.inter (isClosed_iInter fun j => isClosed_iInter fun _ => ?_) ?_) <;>
    apply isClosed_eq <;> fun_prop

variable {θ : UnitAddCircle}

theorem PairAt.run (h : PairAt Γ i θ u v) (n : ℕ) :
    PairAt Γ i θ ((joint g α)^[n] u) ((joint g α)^[n] v) := by
  rw [PairAt,run_fst,run_fst,run_stream,run_stream,h.2.1.stays]
  exact ⟨h.1.smul _,h.2.1.run n,h.2.2⟩

theorem orbit_forward (hu : u ∈ Orb (joint g α) v) (n : ℕ) :
    (joint g α)^[n] u ∈ Orb (joint g α) v := by
  refine MapsTo.closure ?_ ((joint_cont _ _).iterate n) hu
  rintro _ ⟨j,rfl⟩
  exact ⟨n+j,by dsimp only;rw [add_assoc,iterate_add_apply]⟩

def Full (g : G) (α : UnitAddCircle) (x : Joint Γ) (i : ℕ) :=
  ∀ θ, ∃ y ∈ Orb (joint g α) x, PairAt Γ i θ x y

end Katznelson.Steps
end
