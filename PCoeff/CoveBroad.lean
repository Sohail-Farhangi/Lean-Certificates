module

public import PCoeff.CoveAssembly

/-! # Using the total width away from a pair, without ordering the labels -/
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


def rest (x : Fin k → ℝ) (i j : Fin k) := (∑ m, x m) - x i - x j

theorem rest.swap (x : Fin k → ℝ) (i j) : rest x j i = rest x i j := sub_right_comm _ _ _

theorem Rails.rest_eq (h : Rails p i j U V B) (x : Fin k → ℝ) :
    rest x i j = spanLen B x := by
  rw [rest,← spanLen_full h.valid.2.1 (fun m ↦ (h.valid.2.2 m).2) x,h.bot,
    spanLen_append,show spanLen (i::B) x = x i+spanLen B x by simp [spanLen],
    show spanLen [j] x = x j by simp [spanLen]]
  ring

structure Broad (x : Fin k → ℝ) (s u τ : ℝ) (i j : Fin k) : Prop where
  different : i ≠ j
  first : |s| ≤ x i
  second : |s| ≤ x j
  small : rest x i j ≤ |s|
  test : u < (|s| - rest x i j) * τ

theorem Broad.swap (h : Broad x s u τ i j) : Broad x s u τ j i :=
  ⟨h.different.symm,h.second,h.first,by rw [rest.swap]; exact h.small,
    by rw [rest.swap]; exact h.test⟩

theorem Broad.wide (h : Broad x s u τ i j) (hr : Rails p i j U V B) (hx : ∀ m, 0 ≤ x m) :
    Wide x s u τ i j B :=
  ⟨h.first,h.second,⟨Shape.span0 B hx,by rw [← hr.rest_eq]; exact h.small⟩,
    by rw [← hr.rest_eq]; exact h.test⟩

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
