module

public import PCoeff.RayVolume

/-! # Disjoint copies of a thin linear slab -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

namespace Band
open Matrix Finset Metric
open scoped Matrix
variable {x y z : Space d} {i j : Fin d} {m n : ℕ} {t : ℝ}


def strip (y : Space d) (i : Fin d) (t : ℝ) : Set (Space d) :=
  {x | ‖x‖ ≤ 1 ∧ |x ⬝ᵥ y| ≤ t * |y i|}

def shift (i : Fin d) (t : ℝ) (n : ℕ) : Space d := Pi.single i (n*(3*t))

def moved (y : Space d) (i : Fin d) (t : ℝ) (n : ℕ) :=
  (fun x ↦ x + shift i t n) ⁻¹' strip y i t

theorem strip_meas (y : Space d) (i : Fin d) (t : ℝ) :
    MeasurableSet (strip y i t) := by
  have h : Continuous (fun x ↦ |x ⬝ᵥ y|) := by unfold dotProduct; fun_prop
  exact (measurableSet_le measurable_norm measurable_const).inter
    (measurableSet_le h.measurable measurable_const)

theorem next (hy : y i ≠ 0) (ht : 0 < t) (h : m < n) :
    Disjoint (moved y i t m) (moved y i t n) := by
  refine Set.disjoint_left.mpr fun x hx hx' ↦ ?_
  have h₁ := hx.2
  have h₂ := hx'.2
  simp only [add_dotProduct,shift,single_dotProduct] at h₁ h₂
  have hn : (m:ℝ)+1 ≤ n := by exact_mod_cast h
  have hp := mul_pos ht (abs_pos.mpr hy)
  have he := abs_sub _ _ |>.trans (add_le_add h₂ h₁)
  rw [add_sub_add_left_eq_sub,← sub_mul,← sub_mul,abs_mul,
    abs_of_pos (mul_pos (by linarith : 0 < (n:ℝ)-m) (by positivity))] at he
  linarith only [he,hp,mul_le_mul_of_nonneg_right hn hp.le]

end Band

end Radial

end PMix.Fixed
