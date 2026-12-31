module

public import PCoeff.RankRead

/-! # The order at the top of a separated cycle -/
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


def March (T : ℝ → ℝ) (P : Fin (n+1) → ℝ) (d : ℝ) :=
  (∀ i : Fin n, T (P i.castSucc) = P i.succ) ∧ T (P (Fin.last n)) = P 0 - d

def Gap (P : Fin (n+1) → ℝ) (d : ℝ) := ∀ i j, i ≠ j → d ≤ |P i - P j|

theorem Gap.inj (h : Gap P a) (ha : 0 < a) : Function.Injective P := by
  intro i j hij
  by_contra hn
  have hh := h i j hn
  rw [hij,sub_self,abs_zero] at hh
  exact ha.not_ge hh

theorem following (i : Fin n) : finRotate (n+1) i.castSucc = i.succ := by
  apply Fin.ext
  rw [finRotate_apply,Fin.val_add_one,ite_eq_right (Fin.castSucc_ne_last i)]
  rfl

theorem wrapping : finRotate (n+1) (Fin.last n) = 0 := by
  rw [finRotate_apply,Fin.last_add_one]

end Rank

end Hinge

end Prism
end PMix.Fixed
