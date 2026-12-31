module

public import PCoeff.PortsSelect

/-! # The visible part of a principal suffix hit -/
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

def slack (k : ℕ) : ℝ := 16*(k+1)

theorem slack_pos (k : ℕ) : 0 < slack k := by unfold slack; positivity

structure Principal (p : Rows (Fin k)) (x z : Fin k → ℝ) (i j : Fin k)
    (B C : List (Fin k)) (ε : ℝ) : Prop extends Deal p x z i B C ε where
  full : Solitary p
  start : 0 ≤ ∑ m, z m
  seen : j ∈ C
  high : heavy p x z i j ε
  missing : (spanLen C x - alpha p x i j) * L p z i ≤ 2*k*ε
  main : spanLen C x < 2*alpha p x i j

namespace Principal
variable (T : Principal p x z i j B C ε)
include T

theorem ne : j ≠ i := T.high.1

theorem close_width : x j ≤ spanLen C x ∧ spanLen C x < 2*x j :=
  ⟨T.toDeal.suffix_width T.seen,T.main.trans_le (by gcongr; exact alpha_le T.pos i j)⟩

theorem slope : height p z i ≤ 2 * L p z i := by
  have hl : -R p z i * alpha p x i j ≤ ε := (mul_comm ..).trans_le
    (T.toDeal.dominant_gap T.seen)
  have h₁ := T.high.2
  have hp : 0 < alpha p x i j := pos_of_mul_pos_left
    ((mul_nonneg (by norm_num) T.toDeal.positive).trans_lt h₁) (T.room.1 i)
  rw [height_roof,roof]
  apply le_of_mul_le_mul_right _ hp
  linarith only [h₁,hl,T.toDeal.positive]

end Principal

end Ports

end Riding

end Defect

end PMix.Fixed
