module

public import PCoeff.ClockArea
public import PCoeff.ClockObstruct

/-! # Transferring a large return fraction to the original exchange -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Clock
open PMix.Rauzy Suspend Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {l v : List (Arrow (Fin k))}
  {x y z : Fin k → ℝ} {i j : Fin k} {a b t : ℝ} {u w : List (Fin k)}

open PMix.SectionMap
variable {c d : ℝ}


theorem transfer [NeZero k] (h : Walk p l r) (hx : Widths l y x) (hy : Normalized y)
    (hc : Close z (direction l) d) (ha : 0 ≤ a)
    {E : Fin k → Set ℝ} (he : a * (z ⬝ᵥ x) ≤ z ⬝ᵥ size E) :
    a ≤ (1+d) * (tick l ⬝ᵥ size E) := by
  have hx' : 0 ≤ x := fun i ↦ ((h.width_iff.mp hx).1 i).le
  have hw : 0 ≤ size E := fun _ ↦ measureReal_nonneg
  have hh := close_dot hc hx' ha hw he
  rw [direction,smul_dotProduct,smul_dotProduct,area h hx hy,smul_eq_mul,smul_eq_mul,
    mul_one,mul_comm a,mul_left_comm (1+d)] at hh
  exact le_of_mul_le_mul_left hh (inv_pos.mpr (Speed.length_pos _))

def Aligned (r : Rows (Fin k)) (x z : Fin k → ℝ) (D : Finset (List (Fin k))) (a : ℝ) :=
  ∃ w ∈ D, w ≠ [] ∧ ∃ E, Covers r x D w E ∧ a * (z ⬝ᵥ x) ≤ z ⬝ᵥ size E

end Clock

end PMix.Fixed
