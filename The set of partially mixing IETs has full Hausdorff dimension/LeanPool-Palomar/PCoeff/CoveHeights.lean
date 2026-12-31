module

public import PCoeff.CoveRails

/-! # Heights and the vertical offset in the return circuit -/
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

namespace Rails
variable (L₀ : Rails p i j U V B)
include L₀


theorem origins (z : Fin k → ℝ) : L p z j = 0 ∧ R p z i = 0 := by
  change position p.top z j = 0 ∧ position p.bottom z i = 0
  simp [L₀.top,L₀.bot,position]

theorem start_height (z : Fin k → ℝ) : height p z i = L p z i := by
  rw [height_roof,roof,(L₀.origins z).2,sub_zero]

theorem height_top (z : Fin k → ℝ) : height p z i = spanLen (j::U) z := by
  have hh : L p z i = L p z j + spanLen (j::U) z := L₀.upper_path.distance z
  rw [L₀.start_height,hh,(L₀.origins z).1,zero_add]

theorem height_bot (z : Fin k → ℝ) : height p z j = -spanLen (i::B) z := by
  have hh : R p z j = R p z i + spanLen (i::B) z := L₀.lower_path.distance z
  rw [height_roof,roof,hh,(L₀.origins z).1,(L₀.origins z).2,zero_add,zero_sub]

theorem circuit_height (z : Fin k → ℝ) : spanLen (i::(V++U)) z = -height p z j := by
  rw [L₀.height_bot,neg_neg]
  have hh := L₀.span z
  simp [spanLen] at hh ⊢
  linarith

end Rails

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
