module

public import PCoeff.PrincipalHit

/-! # Uniform products and narrow widths off the two anchors -/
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

variable {δ : ℝ} {S : Finset (Fin k)}

namespace Principal
variable (T : Principal p x z i j B C ε)
include T

theorem bottom (hl : l ∈ C) (hj : l ≠ j) :
    height p z i * x l ≤ 4*k*ε := by
  have hh := T.toDeal.bottom_thin T.seen hl hj T.missing
  linarith only [mul_le_mul_of_nonneg_right T.slope (T.pos l).le,hh]

theorem top (hl : l ≠ i) (hj : L p x j < L p x l) :
    height p z i * x l ≤ 4*ε := by
  have hh := T.toDeal.top_thin T.full T.high hl hj
  linarith only [mul_le_mul_of_nonneg_right T.slope (T.pos l).le,hh]

theorem exterior (hl : l ≠ i) (hj : l ≠ j) :
    height p z l * x l ≤ slack k * ε ∧ |z l| * x l ≤ slack k * ε := by
  have hp := T.toDeal.positive
  have hk := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hp
  obtain ⟨h₁,h₂⟩ := T.toDeal.products T.full hl (by positivity : 0 ≤ 4*k*ε)
    fun h ↦ T.bottom h hj
  unfold slack
  constructor <;> linarith only [h₁,h₂,hp,hk]

end Principal

end Ports

end Riding

end Defect

end PMix.Fixed
