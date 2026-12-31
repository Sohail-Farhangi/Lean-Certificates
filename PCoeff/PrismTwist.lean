module

public import PCoeff.PrismParity

/-! # Bilinear transport by a single arrow -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Pairs

variable {e : Arrow (Fin k)}

def move {α : Type} [Add α] (e : Arrow (Fin k)) (f : Fin k → α) (i : Fin k) :=
  if i = e.loser then f i + f e.winner else f i

theorem col (e : Arrow (Fin k)) (i : Fin k) :
    e.matrix ℝ *ᵥ (Pi.single i 1) = move e (fun j ↦ (Pi.single j 1 : Fin k → ℝ)) i := by
  funext j
  by_cases hj : j = e.winner
  · subst j
    rw [e.mul_winner]
    by_cases hi : i = e.loser
    · simp [move,hi]
    simp [move,hi,Ne.symm hi]
  rw [e.mul_other _ hj]
  unfold move
  split <;> simp [hj]

theorem apply_row (e : Arrow (Fin k)) (x : Fin k → ℝ) (i : Fin k) :
    (x ᵥ* e.matrix ℝ) i = move e x i := by
  have he : (x ᵥ* e.matrix ℝ) ⬝ᵥ Pi.single i 1 = (x ᵥ* e.matrix ℝ) i := by
    rw [dotProduct_single_one]
  rw [← he,← dotProduct_mulVec,col]
  unfold move
  split <;> simp [dotProduct_add]

theorem form_move (h : Step p e q) (hp : p.Valid) (i j : Fin k) :
    form q i j = move e (fun a ↦ move e (fun b ↦ form p b a) i) j := by
  rw [basis_form,height_step (signed h hp _),apply_row,col]
  congr 2
  funext a
  simp only [move,basis_form]
  split
  · exact congrFun (map_add (row p) _ _) a
  rfl

end Pairs
end Prism
end PMix.Fixed
