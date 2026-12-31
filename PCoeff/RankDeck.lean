module

public import PCoeff.RankMarch

/-! # Indexing a finite orbit by its visit positions -/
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

namespace Rank
open Finset
variable {m n : ℕ} {f g h u y : Fin n → ℝ} {A' B' : Fin n → Fin k}

variable {T : ℝ → ℝ} {P Q R : Fin (n+1) → ℝ}


def deck (T : ℝ → ℝ) (n : ℕ) (a : ℝ) (i : Fin (n+1)) := T^[i.val] a

def names (U : List (Fin k)) (h : U.length = n+1) (i : Fin (n+1)) :=
  U[i.val]'(by rw [h]; exact i.isLt)

theorem list_names (h : U.length = n+1) : List.ofFn (names U h) = U := by
  apply List.ext_getElem
  · rw [List.length_ofFn,h]
  intro i _ _
  rw [List.getElem_ofFn]
  rfl

theorem deck_march (h : follows p x U a (a-d)) (hl : U.length = n+1) :
    March (p.iet x) (deck (p.iet x) n a) d := by
  constructor
  · intro i
    exact (Function.iterate_succ_apply' (p.iet x) i.val a).symm
  have he := ending h
  rw [hl,Function.iterate_succ_apply'] at he
  exact he

theorem leg (h : follows p x U a b) (m : ℕ) (hm : m < U.length) :
    (p.iet x)^[m] a ∈ piece p.top x U[m] := by
  induction U generalizing a m with
  | nil => simp at hm
  | cons i U ih =>
    rw [follows] at h
    cases m with
    | zero => exact h.1
    | succ m => rw [Function.iterate_succ_apply]; exact ih h.2 m (Nat.lt_of_succ_lt_succ hm)

theorem deck_names (h : follows p x U a b) (hl : U.length = n+1) (i : Fin (n+1)) :
    deck (p.iet x) n a i ∈ piece p.top x (names U hl i) :=
  leg h i.val (by rw [hl]; exact i.isLt)

end Rank

end Hinge

end Prism
end PMix.Fixed
