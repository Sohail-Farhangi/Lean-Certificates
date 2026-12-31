module

public import PCoeff.PortsFocus
public import PCoeff.PortsPair

/-! # Uniqueness of a substantial overlap -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Riding

open Prism.Hinge.Strand PMix.Sectors
variable {H : Motion X} {B C : List (Fin k)} {o : Fin k}

open Prism.Hinge
variable {c : ℝ} {U V : List (Fin k)}

open Absolute.Frame PMix.Window
variable {n m₁ : Fin k}

omit [MeasurableEq X] [IsFiniteMeasure μ]

namespace Ports
open Prism
variable {l h : Fin k}

open Barrier
variable {ε : ℝ}

variable (T : Deal p x z i B C ε)

include T

def heavy (p : Rows (Fin k)) (x z : Fin k → ℝ) (i j : Fin k) (ε : ℝ) :=
  j ≠ i ∧ 2 * ε < alpha p x i j * L p z i

theorem Deal.sole (hf : Solitary p) (hj : heavy p x z i j ε)
    (hl : heavy p x z i l ε) : j = l := by
  let a := min (alpha p x i j) (alpha p x i l)
  have ha : 0 ≤ a := le_min measureReal_nonneg measureReal_nonneg
  have hj' : a ≤ alpha p x i j := min_le_left .. 
  have hl' : a ≤ alpha p x i l := min_le_right ..
  have hh : 2*ε < a * L p z i := by
    unfold a
    rcases le_total (alpha p x i j) (alpha p x i l) with h|h
    · rw [min_eq_left h]; exact hj.2
    rw [min_eq_right h]; exact hl.2
  rcases lt_trichotomy (L p x j) (L p x l) with h|h|h
  · exact (hh.not_ge (T.pair hf hj.1 hl.1 h hj' (hl'.trans (alpha_le T.pos i l)) ha)).elim
  · have hm : L p x l ∈ piece p.top x l := ⟨le_rfl,lt_add_of_pos_right _ (T.pos l)⟩
    rw [← h] at hm
    exact piece_unique T.pos ⟨le_rfl,lt_add_of_pos_right _ (T.pos j)⟩ hm
      (T.last.valid.2.2 j).1 (T.last.valid.2.2 l).1
  exact (hh.not_ge (T.pair hf hl.1 hj.1 h hl' (hj'.trans (alpha_le T.pos i j)) ha)).elim

end Ports

end Riding

end Defect

end PMix.Fixed
