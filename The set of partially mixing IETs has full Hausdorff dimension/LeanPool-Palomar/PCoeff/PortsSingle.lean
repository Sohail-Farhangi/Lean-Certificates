module

public import PCoeff.PortsLedger

/-! # At a singly visited label the row change is exact -/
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


theorem flips_zero (ha : h ∉ U) (z : Fin k → ℝ) (r : ℝ) :
    flips z r U h = 0 := by
  induction U generalizing r with
  | nil => rfl
  | cons i U ih =>
    simp only [List.mem_cons,not_or] at ha
    simp only [flips,Pi.add_apply,Pi.sub_apply,ih ha.2]
    unfold mark
    split_ifs <;> simp [point,ha.1]

theorem single_step (h : Sail p z i r U j) (ha : i ≠ j ∨ U ≠ [])
    (hl : vector U i ≤ 1) :
    flips z r U i = mark r i i - mark (r-z i) i i := by
  cases h with
  | stay => simp at ha
  | @step i j n r U hn _ =>
    rw [cons_vector,Traverse.Region.vector_one,Pi.add_apply,Pi.single_eq_same] at hl
    have h' : i ∉ U := fun hh ↦ by linarith only [hl,Arc.hit U hh]
    rw [flips,Pi.add_apply,flips_zero h',add_zero,Pi.sub_apply]

end Ports

end Riding

end Defect

end PMix.Fixed
