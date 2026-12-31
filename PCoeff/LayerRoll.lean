module

public import PCoeff.LayerStamp

/-! # Advancing each copy by the reference cycle -/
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


def roll (φ : Fin (N+1) ≃ Fin (n+1) × Fin m) : Equiv.Perm (Fin (N+1)) :=
  (φ.trans ((finRotate _).prodCongr (Equiv.refl _))).trans φ.symm

theorem rolled (φ : Fin (N+1) ≃ Fin (n+1) × Fin m) (i : Fin (N+1)) :
    φ (roll φ i) = (finRotate _ (φ i).1,(φ i).2) := by
  simp [roll,Prod.map]

theorem position_order {P : Fin (n+1) → ℝ}
    (hP : March T P d) (hg : Gap P a) (hd : 0 < d) (ho : d < a) (hl : m*d < a)
    {i j : Fin (N+1)} (hc : stamp φ P d (roll φ i) < stamp φ P d (roll φ j)) :
    ((φ i).1 = (φ j).1 ∧ stamp φ P d i < stamp φ P d j) ∨ T (P (φ i).1) < T (P (φ j).1) := by
  have hh := stamp_key hg hd hl hc.le
  rw [rolled,rolled] at hh
  dsimp only at hh
  rcases hh.eq_or_lt with h|h
  · left
    have he := (finRotate _).injective (hg.inj (hd.trans ho) h)
    refine ⟨he,?_⟩
    unfold stamp at hc ⊢
    rw [rolled,rolled] at hc
    dsimp only at hc
    rw [he,add_lt_add_iff_left] at hc ⊢
    exact hc
  exact Or.inr ((hP.order hg hd.le ho _ _).mpr h)

end Rank

end Hinge

end Prism
end PMix.Fixed
