module

public import PCoeff.PortsThrough

/-! # A dominant suffix letter controls every preceding lower flag -/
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

theorem Deal.low_before (hf : Solitary p) (hj : j ∈ C)
    (h₁ : R p x i < R p x l) (h₂ : R p x l < R p x j) :
    low p z i j C ≤ -R p z l := by
  refine low_le (T.room.2 l) ?_
  intro y hy
  have hh : Barrier.Bot p z i j C y := hy.2
  have he : l ≠ i := by rintro rfl;exact (lt_irrefl _ h₁)
  have ht := Cord.lower_trace hf T.last hj hh
    (bottom_rank T.last.valid T.pos h₁ h₂) he
  linarith only [ht]

theorem Deal.lower_contour (hf : Solitary p) (hj : j ∈ C)
    (h₁ : R p x i < R p x l) (h₂ : R p x l < R p x j) :
    (height p z j + R p z l) * x j ≤ ε := by
  have he : height p z j + R p z l ≤ height p z j - low p z i j C := by
    linarith only [T.low_before hf hj h₁ h₂]
  exact (mul_le_mul_of_nonneg_right he (T.pos j).le).trans (T.suffix_loss hj)

end Ports

end Riding

end Defect

end PMix.Fixed
