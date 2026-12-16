module
public import Katznelson.SwitchErase

/-! Link the directed phase estimates to the two orientations required by the recursive gate test. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {B : ℕ} {f g : Line B} {b : Fin B} {ε η : ℝ} {t m : ℕ}

theorem close_sym {p q : Gate} (h : Close ε p q) : Close ε q p :=
  h.imp (fun he => by rwa [dist_comm]) And.symm

theorem Push.lateral (h : Push b m ε f g) (he : 0 ≤ ε)
    (hη : max (π/2 * ε) ε < η) (j : Fin B) (hj : j ≠ b) :
    Close η (port g j) (port f j) := by
  rcases lt_or_gt_of_ne hj with hj|hj
  · apply Or.inl
    rw [port,port,h.early j hj,h.start hj.le,dist_self]
    exact he.trans_lt ((le_max_right _ _).trans_lt hη)
  by_cases hv : scores f b < 3 ∨ scores g b < 3
  · apply Or.inl
    rw [port,port,Prod.dist_eq]
    exact (max_le_max (angle_close he h.score) (h.late _ hj hv)).trans_lt hη
  push Not at hv
  exact Or.inr ⟨dark hj hv.2,dark hj hv.1⟩

theorem Push.turn {n : ℕ} (h : Push b (modulus (n+1)) ε f g) (he : 0 ≤ ε)
    (hη : ε < η) : Close η (port g b) (rotated n 1 (port f b)) := by
  apply Or.inl
  rw [rotated,port,port,Prod.dist_eq]
  dsimp only
  rw [h.start le_rfl,dist_self]
  exact max_lt (he.trans_lt hη) (h.phase.trans_lt hη)

theorem return_turn {n : ℕ} {p q : Gate}
    (h : Close η p (rotated n 1 q)) : Close η q (rotated n (-1) p) := by
  rcases h with ht|⟨hp,hq⟩
  · apply Or.inl
    rw [rotated,Prod.dist_eq] at ht ⊢
    dsimp only at ht ⊢
    rw [dist_comm q.1,← spin_left (twist (modulus (n+1)) 1),← mul_assoc,
      ← twist_add,add_neg_cancel,twist_zero,one_mul,dist_comm _ p.2]
    exact ht
  exact Or.inr ⟨hq,hp⟩

end Katznelson.Switches
end
