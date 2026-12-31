module

public import PCoeff.PortsUpperSize

/-! # If the principal letter is not last, its entire height is tested -/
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

theorem Deal.nonlast (hf : Solitary p) (_hj : j ≠ i) (ht : ¬ Terminal p.bottom j) :
    alpha p x i j * (L p z i - height p z j) ≤ ε := by
  have hm : high p z i j C ≤ height p z j :=
    high_le (height_nn T.room j) fun _ hh ↦ Cord.nonterminal hf T.last ht hh
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hm _) (show 0 ≤ alpha p x i j
    from measureReal_nonneg)).trans
      ((le_add_of_nonneg_left (burden_pos T.room x i j)).trans (T.up j))

theorem Deal.dominant_gap (hj : j ∈ C) : alpha p x i j * (-R p z i) ≤ ε := by
  have hm : x j ≤ spanLen C x := by
    have he := one_le hj
    rw [span_vector]
    exact (le_mul_of_one_le_right (T.pos _).le he).trans
      (Finset.single_le_sum (f:=fun l ↦ x l * vector C l)
        (fun l _ ↦ mul_nonneg (T.pos _).le (counts_nn ..)) (Finset.mem_univ _))
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left ((alpha_le (p:=p) T.pos i j).trans hm) (T.room.2 i)).trans T.winner

end Ports

end Riding

end Defect

end PMix.Fixed
