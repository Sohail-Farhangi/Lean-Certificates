module

public import PCoeff.PortsShear
public import PCoeff.PortsNonlast

/-! # A nonterminal principal letter forces a small total shear -/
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

theorem Deal.small_total (hf : Solitary p) (hj : j ∈ C)
    (hu : heavy p x z i j ε) (ht : ¬ Terminal p.bottom j) :
    alpha p x i j * (∑ l, z l) ≤ 3*ε := by
  have hh := T.nonlast hf hu.1 ht
  have hx := T.shear_overlap hf hj
  have he := T.dominant_gap hj
  rcases le_total (height p z i - ∑ l, z l) 0 with h|h
  · rw [max_eq_left h] at hx
    linarith only [hx,hh,hu.2]
  rw [max_eq_right h,height_roof p z i,roof] at hx
  linarith only [hx,hh,he]

end Ports

end Riding

end Defect

end PMix.Fixed
