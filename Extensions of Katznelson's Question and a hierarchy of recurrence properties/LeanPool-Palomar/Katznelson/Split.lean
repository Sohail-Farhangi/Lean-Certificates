module
public import Katznelson.SparseRepair

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Spin

variable {M n N : ℕ}

def unpair (M n : ℕ) : (Fin (M+n) → ℝ) ≃ₗ[ℝ] (Fin M → ℝ) × Speakers n :=
  (LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin M) (Fin n) ℝ ℝ)

def dropT (x : Fin N → ℝ) : Fin N → Torus := fun i => (x i : Torus)

theorem drop_add (x y : Fin N → ℝ) : dropT (x+y) = dropT x + dropT y := by
  ext i
  exact AddCircle.coe_add _ _ _

theorem drop_onto : Function.Surjective (dropT (N := N)) := by
  intro y
  have hs : ∀ i, ∃ x : ℝ, (x : Torus) = y i :=
    fun i => QuotientAddGroup.mk_surjective _
  choose x hx using hs
  exact ⟨x,funext hx⟩

theorem drop_near {x y : Fin N → ℝ} {ε : ℝ} (h : dist (dropT y) (dropT x) ≤ ε)
    (i : Fin N) : ∃ j : ℤ, |x i - y i - j| ≤ ε := by
  have hh := (dist_le_pi_dist (dropT x) (dropT y) i).trans ((dist_comm _ _).le.trans h)
  change dist (x i : Torus) (y i : Torus) ≤ ε at hh
  rw [dist_eq_norm,← AddCircle.coe_sub,AddCircle.norm_eq] at hh
  exact ⟨round (x i - y i),by simpa using hh⟩

namespace Stage
variable {m : ℕ} {κ : ℝ} {O : Outer m κ} (A : Stage O n)

def screen (x : Fin (A.M+n) → ℝ) := A.image (unpair A.M n x)

theorem screen_close (x y : Fin (A.M+n) → ℝ) (h : dist (dropT x) (dropT y) ≤ A.budget) :
    dist (A.screen x) (A.screen y) ≤ κ :=
  A.image_close _ _ (fun l => drop_near ((dist_comm _ _).le.trans h) (finSumFinEquiv (Sum.inl l)))
    (fun i => drop_near ((dist_comm _ _).le.trans h) (finSumFinEquiv (Sum.inr i)))

theorem screen_move {d : ℕ} (hk : 0 < κ) (hn : (d:ℝ) < (n:ℝ)*O.S.ν^2)
    (L : Submodule ℝ (Fin (A.M+n) → ℝ))
    (hd : Module.finrank ℝ ((Fin (A.M+n) → ℝ) ⧸ L) ≤ d) :
    ∃ u ∈ L, ∀ x, dist (A.screen (x+u)) (twist m 1 * A.screen x) ≤ ((d:ℝ)+1)*κ := by
  let e := unpair A.M n
  obtain ⟨v,hv,h⟩ := A.repaired hk hn (L.mkQ.comp e.symm.toLinearMap) hd
  refine ⟨e.symm v,(Submodule.Quotient.mk_eq_zero L).mp hv,fun x => ?_⟩
  change dist (A.image (e (x+e.symm v))) (twist m 1 * A.image (e x)) ≤ _
  rw [map_add,e.apply_symm_apply]
  exact h _

end Stage

end Katznelson.FiniteRotation
end
