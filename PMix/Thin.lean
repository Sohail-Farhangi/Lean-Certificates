module

public import PMix.Fault

/-! # Separating a pair of frequencies by the lighter terminal part -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Tower Filter
open scoped Classical
namespace PMix.Cascade

variable {k : ℕ} {H : ℕ → Row k} {η ρ x y : ℝ} {p N L m : ℕ}

def Thin (H : ℕ → Row k) (η ρ : ℝ) (N m : ℕ) (z : ℝ) :=
    weight (fault H (η/2) z) (N-m) N ≤ 2*ρ*m

def Heavy (H : ℕ → Row k) (η ρ : ℝ) (N m : ℕ) (x : ℝ) :=
    ρ*m/4 ≤ weight (fault H (η/2/2) x) (N-m) (N-m/2)

theorem weight_neg (H : ℕ → Row k) (η z : ℝ) (s m : ℕ) :
    weight (fault H η (-z)) s m ≤ weight (fault H η z) s m := by
  unfold weight violations
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi,hf⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hi,?_⟩
  intro u hu
  have hh := hf (0-u) ((grid_zero k).sub hu)
  rwa [zero_sub,neg_smul,neg_sub_neg,norm_sub_rev] at hh

theorem Thin.symm (h : Thin H η ρ N m (x-y)) : Thin H η ρ N m (y-x) := by
  rw [← neg_sub]
  exact (weight_neg _ _ _ _ _).trans h

def Slice (H : ℕ → Row k) (η ρ : ℝ) (N m : ℕ) (x y : ℝ) :=
  Thin H η ρ N m (x-y) ∧ Heavy H η ρ N m x

theorem pair_crossing (hr : 0 < ρ) (hL : 1 ≤ ρ * L) (hle : L ≤ N-p)
    (hlow : weight (fault H (η/2) (x-y)) (N-L) N < ρ * L / 2)
    (hhigh : ρ * ↑(N-p) ≤ weight (fault H (η/2) (x-y)) p N) :
    ∃ m : ℕ, L < m ∧ p+m ≤ N ∧ (Slice H η ρ N m x y ∨ Slice H η ρ N m y x) := by
  obtain ⟨m,hm,hp,hthin,hf⟩ := crossing _ hr hL hle hlow hhigh
  refine ⟨m,hm,hp,?_⟩
  change Thin H η ρ N m (x-y) at hthin
  by_cases hx : Heavy H η ρ N m x
  · exact .inl ⟨hthin,hx⟩
  refine .inr ⟨hthin.symm,?_⟩
  unfold Heavy at hx ⊢
  linarith only [hx,hf,sub_weight H (η/2) x y (N-m) (N-m/2)]

end PMix.Cascade
