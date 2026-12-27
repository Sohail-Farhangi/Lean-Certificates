module
public import Revision.DGEval

/-! From bounded words to slow level functions and rotating unit vectors. -/
@[expose] public section
noncomputable section
namespace Katznelson.DualGraph
open Finset
open Set TopologicalSpace Filter Topology Function
open FiniteRotation Spin


structure Data (X : Type) (E : X → X → ℤ → ℤ → Prop) (s D K : ℕ) (ρ ν : ℝ) where
  dim : X → ℕ → Prop
  next : ∀ {x y e b u}, E x y e b → dim x u → dim y (u+1)
  prev : ∀ {x y e b u}, E x y e b → dim y u → dim x (u+1)
  h : X → ℝ
  drift : ∀ {x y e b u}, E x y e b → dim x u → u ≤ K → |h y - h x - e| ≤ ν
  lum : X → ℤ → ℝ
  bound : ∀ x t, 0 ≤ lum x t ∧ lum x t ≤ 1
  full : ∀ {x}, ¬ dim x 0 → ∀ t : ℤ, |t| ≤ D → lum x t = 1
  slow : ∀ {x y e b}, E x y e b → ∀ t, |lum y (t+e) - lum x t| ≤ ρ
  f : X → ℤ → Spin
  turn : ∀ {x y e b}, E x y e b → ∀ t, 0 < lum x t → 0 < lum y (t+e) →
    dist (f y (t+e)) (twist s b * f x t) ≤ ρ

def RunBy {M s : ℕ} (H : Rows 2 M s) (C : ℕ) (x y : H.Station) (e b : ℤ) :=
  |e| ≤ 1 ∧ ∃ l ≤ C, H.Run l x y e b

def emit (L h : ℝ) := max 0 (min 1 (h/L - 1))

theorem emit_bound (L h : ℝ) : 0 ≤ emit L h ∧ emit L h ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem emit_full {L h : ℝ} (hp : 0 < L) (ha : 2*L ≤ h) : emit L h = 1 := by
  have := (le_div_iff₀ hp).mpr ha
  unfold emit
  rw [min_eq_left (by linarith),max_eq_right zero_le_one]

theorem emit_pos {L h : ℝ} (hp : 0 < L) (ha : 0 < emit L h) : L < h := by
  have ht := lt_of_lt_of_le (lt_max_iff.mp ha |>.resolve_left (lt_irrefl _)) (min_le_right _ _)
  exact (one_lt_div hp).mp (by linarith)

theorem emit_change {L x y ρ : ℝ} (hp : 0 < L) (hρ : 0 < ρ)
    (he : |y-x| ≤ ρ*L) : |emit L y - emit L x| ≤ ρ := by
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  rw [sub_self,abs_zero]
  refine max_le hρ.le ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self,abs_zero,sub_sub_sub_cancel_right,← sub_div,abs_div,abs_of_pos hp]
  exact max_le hρ.le ((div_le_iff₀ hp).mpr he)

variable {M s U R P m C D K L : ℕ} {ρ ν : ℝ}
open Rows
def thin (H : Rows 2 M s) (z : H.Seed P) (C D L : ℕ) (x : H.Station) (u : ℕ) :=
  ∃ t : ℤ, |t| ≤ (D:ℤ)+u ∧ ‖H.raw64 z x t‖ ≤ 2*(L:ℝ)+16*C*u

theorem thin_step {H : Rows 2 M s} {z : H.Seed P} {x y : H.Station} {e b : ℤ}
    (h : RunBy H C x y e b) {u} (hx : thin H z C D L x u) : thin H z C D L y (u+1) := by
  obtain ⟨t,ht,hw⟩ := hx
  obtain ⟨he,l,hl,h⟩ := h
  refine ⟨t+e,by have := abs_add_le t e; omega,?_⟩
  have hs := (abs_le.mp (h.size z t)).2
  push_cast
  linarith [show (l:ℝ) ≤ C by exact_mod_cast hl]

theorem thin_back {H : Rows 2 M s} {z : H.Seed P} {x y : H.Station} {e b : ℤ}
    (h : RunBy H C x y e b) {u} (hy : thin H z C D L y u) : thin H z C D L x (u+1) := by
  obtain ⟨t,ht,hw⟩ := hy
  obtain ⟨he,l,hl,h⟩ := h
  refine ⟨t-e,by have := abs_sub t e; omega,?_⟩
  have hs := (abs_le.mp (h.size z (t-e))).1
  rw [sub_add_cancel] at hs
  push_cast
  linarith [show (l:ℝ) ≤ C by exact_mod_cast hl]

end Katznelson.DualGraph
end
