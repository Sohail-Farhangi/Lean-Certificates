module

public import PCoeff.FilCharge
public import PCoeff.FilSkip

/-! # A telescoping exact tariff -/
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


def due (l : List (Arrow (Fin k))) (i j w : Fin k) (X z : Fin k → ℝ) :=
  if billed l i j w then tariff z X i j else 0

theorem due_step (L : Loop q i w) (h : Walk r l q) (hr : r.Valid) (hf : Start r)
    (hw : Widths l Y X) (hl : 2*X i < X w) (h₀ : ∀ m, 0 < height q v m)
    (hb : ∀ m, m ≠ j → X i ≤ X m) (ht : X j < X i) (z : Fin k → ℝ) (e : Arrow (Fin k)) :
    due (e::l) i j w X z =
      cutPrice r e Y (product ℝ l *ᵥ z) (X i) (good r Y (pole l w) (-X i)) +
      due l i j w X z := by
  unfold due
  by_cases hh : e.winner ≠ j ∨ ∃ f ∈ l, f.winner = j
  · rw [skip_cost h hw hb hh,zero_add,billed_tail hh]
  push Not at hh
  rw [billed_head hh.1 hh.2,ite_eq_right (billed_none hh.2),add_zero,
    last_charge L h hr hf hw hl h₀ hb hh.2 hh.1 ht z]

end Strand

end Hinge

end Prism
end PMix.Fixed
