module

public import PCoeff.CoveHeights

/-! # From the suspension cone to nonnegativity of every proper prefix -/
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

namespace Sea
variable {D E : Set ℝ} {A : ℝ}

open Ports Prism Prism.Hinge.Strand.Cord
variable {l h : Fin k} {B₁ B₂ : List (Fin k)}

namespace Cove
variable {τ ρ : ℝ} {W D₁ D₂ : List (Fin k)} {d₀ : Fin k → Fin k → Prop}


theorem head_bound (hn : (W++i::V).Nodup)
    (hh : ∀ j, 0 ≤ position (W++i::V) z j) : High z 0 0 W := by
  intro D E _ he
  rw [zero_add]
  subst W
  rw [List.append_assoc] at hn hh
  cases A : E++i::V with
  | nil => simp at A
  | cons m T =>
    rw [A] at hn hh
    rw [← suffix_position hn]
    exact hh m

theorem head_bound_neg (hn : (W++i::V).Nodup)
    (hh : ∀ j, 0 ≤ -position (W++i::V) z j) : High (-z) 0 0 W := by
  intro D E _ he
  rw [zero_add,span_negative]
  subst W
  rw [List.append_assoc] at hn hh
  cases A : E++i::V with
  | nil => simp at A
  | cons m T =>
    rw [A] at hn hh
    rw [← suffix_position hn]
    exact hh m

namespace Rails
variable (L₀ : Rails p i j U V B)
include L₀

theorem proper (hz : z ∈ cone p) :
    High z 0 0 (j::U) ∧ High (-z) 0 0 (i::B) := by
  have h : ∀ j, 0 ≤ position p.top z j := hz.1
  have h' : ∀ j, 0 ≤ -position p.bottom z j := hz.2
  have h₁ := L₀.valid.1
  have h₂ := L₀.valid.2.1
  rw [L₀.top] at h h₁
  rw [L₀.bot] at h' h₂
  exact ⟨head_bound h₁ h,head_bound_neg h₂ h'⟩

end Rails

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
