module

public import PCoeff.RankLoop

/-! # Breaking ties among copies of each tower floor -/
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

variable {X Y : Fin k → ℝ}

variable {N : ℕ} {L : Fin (N+1) → ℝ} {D : Fin (n+1) → Fin k} {E : Fin (N+1) → Fin k}

variable {φ : Fin (N+1) ≃ Fin (n+1) × Fin m}


def stamp (φ : Fin (N+1) ≃ Fin (n+1) × Fin m) (P : Fin (n+1) → ℝ) (d : ℝ)
    (i : Fin (N+1)) := P (φ i).1 + ((φ i).2.val:ℝ)*d

theorem stamp_lt (hg : Gap P a) (hd : 0 < d) (hl : m*d < a)
    {i j : Fin (N+1)} (h : P (φ i).1 < P (φ j).1) :
    stamp φ P d i < stamp φ P d j := by
  have hh := hg _ _ (ne_of_apply_ne P h.ne)
  rw [abs_of_nonpos (sub_nonpos.mpr h.le)] at hh
  have h₁ : ((φ i).2.val:ℝ)*d < m*d :=
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (φ i).2.isLt) hd
  unfold stamp
  linarith only [hh,hl,h₁,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (φ j).2.val) hd.le]

theorem stamp_key (hg : Gap P a) (hd : 0 < d) (hl : m*d < a)
    {i j : Fin (N+1)} (h : stamp φ P d i ≤ stamp φ P d j) :
    P (φ i).1 ≤ P (φ j).1 :=
  le_of_not_gt (fun ht ↦ h.not_gt (stamp_lt hg hd hl ht))

theorem stamp_inj (φ : Fin (N+1) ≃ Fin (n+1) × Fin m)
    (hg : Gap P a) (hd : 0 < d) (hl : m*d < a) :
    Function.Injective (stamp φ P d) := by
  intro i j hij
  have he := le_antisymm (stamp_key hg hd hl hij.le) (stamp_key hg hd hl hij.ge)
  have h₁ := hg.inj ((mul_nonneg (Nat.cast_nonneg _) hd.le).trans_lt hl) he
  apply φ.injective
  refine Prod.ext h₁ (Fin.ext ?_)
  unfold stamp at hij
  rw [he,add_right_inj] at hij
  exact Nat.cast_injective (R:=ℝ) (mul_right_cancel₀ hd.ne' hij)

end Rank

end Hinge

end Prism
end PMix.Fixed
