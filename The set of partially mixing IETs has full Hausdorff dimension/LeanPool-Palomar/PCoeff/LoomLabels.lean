module

public import PCoeff.ThreadUnique

/-! # Monotonicity of partition endpoints in list order -/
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

open Rank
variable {α : Type} [Fintype α] {Y Z : α → ℝ} {F' : α → Fin k} {K : Fin k → List α} {m n : ℕ}


theorem nonnegative (hx : ∀ i, 0 < x i) (A : List (Fin k)) (j : Fin k) :
    0 ≤ position A x j := by
  induction A with
  | nil => exact le_rfl
  | cons i A ih =>
    by_cases hi : j = i
    · simp [hi,position]
    simp only [position,ite_eq_right hi]
    exact add_nonneg (hx _).le ih

theorem order_pieces (hx : ∀ i, 0 < x i) (hn : A.Nodup) :
    A.Pairwise (fun i j ↦ position A x i + x i ≤ position A x j) := by
  induction A with
  | nil => simp
  | cons i A ih =>
    obtain ⟨hi,hA⟩ := List.nodup_cons.mp hn
    have ne (j) (hj : j ∈ A) : j ≠ i := fun e ↦ hi (e ▸ hj)
    apply List.pairwise_cons.mpr
    constructor
    · intro j hj
      simp only [position,ite_true,ite_eq_right (ne j hj),zero_add]
      exact le_add_of_nonneg_right (nonnegative hx A j)
    refine (ih hA).imp_of_mem ?_
    intro j l hj hl hh
    simp only [position,ite_eq_right (ne j hj),ite_eq_right (ne l hl)]
    linarith only [hh]

end Thread

end Hinge

end Prism
end PMix.Fixed
