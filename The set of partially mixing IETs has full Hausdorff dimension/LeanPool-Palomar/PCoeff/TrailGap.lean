module

public import PCoeff.TrailCuts

/-! # A gap in a finite family of width exponents -/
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

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}


theorem gap_index (f : Fin k → ℕ) (n : ℕ) :
    ∃ r : Fin (k+1), ∀ i, f i ≤ (r:ℕ)*n ∨ ((r:ℕ)+1)*n < f i := by
  by_contra! h
  choose g h₁ h₂ using h
  have hm {r s : Fin (k+1)} (hr : r < s) : f (g r) < f (g s) :=
    lt_of_le_of_lt ((h₂ r).trans (Nat.mul_le_mul_right n hr)) (h₁ s)
  have hh : Function.Injective g := fun i j he ↦ by
    rcases lt_trichotomy i j with hi|hi|hi
    · exact ((hm hi).ne (congrArg f he)).elim
    · exact hi
    exact ((hm hi).ne (congrArg f he.symm)).elim
  have he := Fintype.card_le_of_injective g hh
  simp at he

end Strand

end Hinge

end Prism
end PMix.Fixed
