module

public import PCoeff.CordWalk

/-! # Signed counts over a row prefix -/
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

variable {P : Fin (n+1) → ℝ} {L : Fin (m+1) → ℝ} {I : Fin (n+1) → Fin k} {J : Fin (m+1) → Fin k}

variable {T : ℝ → ℝ}

variable {X : Fin k → ℝ} {M N : List (Arrow (Fin k))}

variable {f g : α → ℝ} {φ : ℝ → ℝ} {D' : Finset α} {u : ℝ}


open Finset

def census (F' : α → Fin k) (f : α → ℝ) (i : Fin k) := ∑ j, if F' j = i then f j else 0

theorem prefix_sum (hn : A.Nodup) (F' : α → Fin k) (f : α → ℝ) :
    spanLen A (census F' f) = ∑ j ∈ univ.filter (fun j ↦ F' j ∈ A), f j := by
  induction A with
  | nil => simp [spanLen]
  | cons i A ih =>
    obtain ⟨hi,hA⟩ := List.nodup_cons.mp hn
    change census F' f i + spanLen A (census F' f) = _
    rw [ih hA,census,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    by_cases hj : F' j = i <;> simp [hj,hi]

theorem before_sum (hn : (A ++ i::B).Nodup) (F' : α → Fin k) (f : α → ℝ) :
    position (A ++ i::B) (census F' f) i =
      ∑ j ∈ univ.filter (fun j ↦ F' j ∈ A), f j := by
  rw [position_at _ _ (show i ∉ A from fun h ↦ hn.disjoint h List.mem_cons_self),
    prefix_sum (List.nodup_append.mp hn).1]

end Thread

end Hinge

end Prism
end PMix.Fixed
