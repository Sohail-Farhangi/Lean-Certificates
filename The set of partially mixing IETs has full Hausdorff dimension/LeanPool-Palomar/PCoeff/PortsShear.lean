module

public import PCoeff.PortsLevel

/-! # The same height loss weighted by the top overlap -/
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

theorem Deal.shear_overlap (hf : Solitary p) (hj : j ∈ C) :
    alpha p x i j * (height p z j - max 0 (height p z i - ∑ l, z l)) ≤ ε := by
  rcases le_total (height p z j) (max 0 (height p z i - ∑ l, z l)) with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg (sub_nonpos.mpr h)).trans T.positive
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (alpha_le (p:=p) T.pos i j) (sub_nonneg.mpr h)).trans (T.shear hf hj)

end Ports

end Riding

end Defect

end PMix.Fixed
