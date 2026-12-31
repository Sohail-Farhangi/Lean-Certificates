module

public import PCoeff.KeelTransfer
public import PCoeff.RegionForce

/-! # A directed barrier potential for returns to one interval -/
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


namespace Keel
variable {l : Fin k} {N : ℕ}

open Prism.Shape Traverse.Region
variable {β : Bool} {A₀ B₀ w₀ : ℝ}


def Facing (β : Bool) (A B : ℝ) : Prop := if β then A ≤ B else B ≤ A

def sign (β : Bool) : ℝ := if β then -1 else 1

def mark (β : Bool) (A w a : ℝ) : ℝ :=
  if β then (if a < A+w then 0 else 1) else (if a < A then 1 else 0)

theorem mark_zero (β : Bool) (ha : a ∈ Ico A₀ (A₀+w₀)) :
    mark β A₀ w₀ a = 0 := by
  cases β <;> simp [mark,ha.1.not_gt,ha.2]

theorem mark_order (hf : Facing β A₀ B₀) (a w : ℝ) :
    mark β B₀ w a ≤ mark β A₀ w a := by
  cases β <;> simp [Facing,mark] at hf ⊢ <;> split_ifs <;> linarith

theorem keeps (hf : Facing β A₀ B₀) (hb : a ∈ Ico B₀ (B₀+w₀))
    (he : mark β A₀ w₀ a = mark β B₀ w₀ a) :
    a ∈ Ico A₀ (A₀+w₀) := by
  rw [mark_zero β hb] at he
  cases β <;> simp [Facing,mark] at hf he <;> exact ⟨by linarith [hb.1],by linarith [hb.2]⟩

end Keel
end Riding
end Defect
end PMix.Fixed
