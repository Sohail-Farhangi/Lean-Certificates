module

public import PCoeff.RegionForce

/-! # Column monotonicity along a Rauzy segment -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Region
variable {D H B₀ Q : ℝ}


def col (l : List (Arrow (Fin k))) (i : Fin k) :=
  product ℝ l *ᵥ Pi.single i 1

theorem col_ge (l : List (Arrow (Fin k))) (i j : Fin k) :
    0 ≤ col l i j ∧ (i=j → 1 ≤ col l i j) := by
  induction l generalizing j with
  | nil =>
    by_cases h : i = j
    · subst i; simp [col,product]
    simp [col,product,h,Ne.symm h]
  | cons e l ih =>
    have he : col (e::l) i = e.matrix ℝ *ᵥ col l i := by
      simp only [col,product,List.map_cons,List.prod_cons,mulVec_mulVec]
    have hh : col l i j ≤ col (e::l) i j := by
      rw [he]
      by_cases hj : j = e.winner
      · subst j
        rw [e.mul_winner]
        exact le_add_of_nonneg_right (ih e.loser).1
      rw [e.mul_other _ hj]
    exact ⟨(ih j).1.trans hh,fun h ↦ ((ih j).2 h).trans hh⟩

theorem col_step (e : Arrow (Fin k)) (l : List (Arrow (Fin k))) (i : Fin k) :
    col (e::l) i = e.matrix ℝ *ᵥ col l i := by simp only [col,product,List.map_cons,List.prod_cons,mulVec_mulVec]

theorem col_cover (h : Walk p l r) (he : ∀ j, j ≠ i → col l i j = 0) :
    ∀ e ∈ l, e.loser ≠ i := by
  induction h with
  | nil => simp
  | @cons p q r e l h₀ h₁ ih =>
    have hw : e.winner ≠ e.loser := by obtain ⟨h,_⟩ := h₀; exact h
    have hl : e.loser ≠ i := by
      intro hl
      subst i
      have hh := he _ hw
      rw [col_step,e.mul_winner] at hh
      linarith only [hh,(col_ge l e.loser e.winner).1,(col_ge l e.loser e.loser).2 rfl]
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact hl
    refine ih ?_ u hu
    intro j hj
    have hn := he j hj
    rw [col_step] at hn
    by_cases h' : j = e.winner
    · subst j
      rw [e.mul_winner] at hn
      linarith only [hn,(col_ge l i e.winner).1,(col_ge l i e.loser).1]
    rwa [e.mul_other _ h'] at hn

end Region

end Traverse
end PMix.Fixed
