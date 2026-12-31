module

public import PCoeff.SeaIsolated

/-! # The width available between two long intervals -/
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


theorem wide_gap (ha : d ≤ x i) (hb : d ≤ x j) (hc : 0 ≤ spanLen U x) :
    breadth x i j (i::U) d = d - spanLen U x := by
  rw [breadth,show spanLen (i::U) x = x i + spanLen U x by simp [spanLen],
    min_eq_left (by linarith),max_eq_right (by linarith)]
  ring

theorem alone {A' : List (Fin k)} (h : Path (After A') i U j) (hn : U ≠ []) :
    ∃ V, U = i::V := by
  cases h with
  | stop => contradiction
  | step => exact ⟨_,rfl⟩

end Sea
end Riding
end Defect
end PMix.Fixed
