module

public import PCoeff.PortsLarge

/-! # Width bounds in the two tails -/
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

theorem Deal.top_thin (hf : Solitary p) (hj : heavy p x z i j ε) (hl : l ≠ i)
    (hjl : L p x j < L p x l) : x l * L p z i ≤ 2 * ε := by
  rcases le_total (x l) (alpha p x i j) with h|h
  · exact T.pair hf hj.1 hl hjl h le_rfl (T.pos _).le
  exact (hj.2.not_ge (T.pair hf hj.1 hl hjl le_rfl h measureReal_nonneg)).elim

omit T in
theorem inside (hx : ∀ t, 0 < x t) (hj : j ∈ C) (hl : l ∈ C) (hne : l ≠ j) :
    x l + x j ≤ spanLen C x := by
  have h₁ := one_le hj
  have h₂ := one_le hl
  rw [span_vector,dotProduct]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({l,j} : Finset (Fin k)))
    (fun t _ _ ↦ mul_nonneg (hx t).le (counts_nn _ _)))
  rw [Finset.sum_pair hne]
  exact add_le_add (le_mul_of_one_le_right (hx _).le h₂) (le_mul_of_one_le_right (hx _).le h₁)

theorem Deal.bottom_thin (hj : j ∈ C) (hl : l ∈ C) (hne : l ≠ j)
    (ht : (spanLen C x - alpha p x i j) * L p z i ≤ 2*k*ε) :
    x l * L p z i ≤ 2*k*ε := by
  have hv : x l ≤ spanLen C x - alpha p x i j := by
    linarith only [inside T.pos hj hl hne,alpha_le (p:=p) T.pos i j]
  exact (mul_le_mul_of_nonneg_right hv (T.room.1 i)).trans ht

end Ports

end Riding

end Defect

end PMix.Fixed
