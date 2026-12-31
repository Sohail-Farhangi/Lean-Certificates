module

public import PCoeff.GullyDip

/-! # Prepending the starting letter to the post inequalities -/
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

namespace Shoal
variable {W : List (Fin k)} {c₀ : ℝ}

open Prism.Hinge.Strand.Basin.Moor.Loch.Point Cove
namespace Gully
variable {S Z : Finset (Fin k)} {τ : ℝ} {D₁ D₂ : List (Fin k)}


theorem whole_row (h : Dip W S z (A+z i) b c τ) : High z A τ (i::W) := by
  intro U V hn he
  cases U with
  | nil => contradiction
  | cons n U =>
    obtain ⟨rfl,he'⟩ := List.cons.inj he
    rw [show spanLen (i::U) z = z i + spanLen U z by simp [spanLen],← add_assoc]
    exact h.high _ _ he'

theorem tip (i : Fin k) (U : List (Fin k)) :
    ∃ M j, i::U = M++[j] := by
  cases U using List.reverseRecOn with
  | nil => exact ⟨[],i,rfl⟩
  | append_singleton V n => exact ⟨i::V,n,rfl⟩

end Gully

end Shoal


end Sea
end Riding
end Defect
end PMix.Fixed
