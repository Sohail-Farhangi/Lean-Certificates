module

public import PCoeff.BankAfter

/-! # A constant winner keeps its height throughout a run -/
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

namespace Bank
open Prism Region
variable {D T K E R : ℝ} {h g : Fin k → ℝ}


theorem unchanged (hl : Walk p l q) (hp : p.Valid)
    (he : ∀ e ∈ l, e.winner = w) (z : Fin k → ℝ) :
    height q (undo l z) w = height p z w := by
  rw [undo_height hl hp]
  suffices ∀ h, (h ᵥ* product ℝ l) w = h w from this _
  clear hp
  induction hl with
  | nil => simp [product]
  | @cons p r q e l h₁ h₂ ih =>
    intro h
    have hw : w ≠ e.loser := by rw [← he e List.mem_cons_self]; exact h₁.1
    rw [show product ℝ (e::l) = e.matrix ℝ * product ℝ l from rfl,← vecMul_vecMul,
      ih (fun o ho ↦ he _ (List.mem_cons_of_mem _ ho)),Pairs.apply_row,Pairs.move,ite_eq_right hw]

end Bank

end Traverse
end PMix.Fixed
