module

public import PCoeff.Thread

/-! # Expanding the color words through one exchange step -/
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

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}


def lift (e : Arrow (Fin k)) (C : Fin k → List Bool) (i : Fin k) :=
  if i = e.winner then C i ++ C e.loser else C i

theorem lift_word (hn : e.winner ∉ A) : A.flatMap (lift e C) = A.flatMap C := by
  apply List.flatMap_congr
  intro i hi
  have h : i ≠ e.winner := fun hh ↦ hn (hh ▸ hi)
  simp [lift,h]

theorem lift_size (e : Arrow (Fin k)) (C : Fin k → List Bool) :
    size (lift e C) = e.matrix ℝ *ᵥ size C := by
  funext i
  by_cases hi : i = e.winner
  · subst i; rw [e.mul_winner]; simp [size,lift]
  rw [e.mul_other _ hi]; simp [size,lift,hi]

theorem lift_count (e : Arrow (Fin k)) (C : Fin k → List Bool) (b : Bool) :
    count b (lift e C) = e.matrix ℝ *ᵥ count b C := by
  funext i
  by_cases hi : i = e.winner
  · subst i; rw [e.mul_winner]; simp [count,lift]
  rw [e.mul_other _ hi]; simp [count,lift,hi]

end Thread

end Hinge

end Prism
end PMix.Fixed
