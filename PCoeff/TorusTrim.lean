module

public import PCoeff.TorusPeriod

/-! # Exact loss on the trimmed intervals -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Torus
open PMix.Rauzy PMix.Fixed.Order Suspend PMix.Fixed.Clock Edge Matrix Finset
open scoped Matrix Classical
variable {k m n N : ℕ} {p : Rows (Fin k)} {a b i : Fin k} {A : List (Fin k)}
  {x y z v : Fin k → ℝ} {r s t : ℝ} {u w : List (Fin k)}


def trim (p : Rows (Fin k)) (x : Fin k → ℝ) (s : ℝ) (i : Fin k) :=
  Set.Ico (position p.top x i + |s|) (position p.top x i + x i - |s|)

theorem pair (ht : t ∈ trim p x s i) :
    t ∈ piece p.top x i ∧ t+s ∈ piece p.top x i := by
  have h₁ := ht.1
  have h₂ := ht.2
  rw [piece,Set.mem_Ico,Set.mem_Ico]
  constructor <;> constructor <;> linarith [abs_nonneg s,le_abs_self s,neg_le_abs s]

theorem trim_lower (hz : ∀ i, 0 ≤ z i) (hs : ∀ i, 2*|s| ≤ (1-r) * x i) :
    r * (z ⬝ᵥ x) ≤ z ⬝ᵥ size (trim p x s) := by
  simp only [dotProduct,mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hz i)
  rw [size,trim,measureReal_def,Real.volume_Ico,ENNReal.toReal_ofReal']
  exact le_max_of_le_left (by linarith only [hs i])

end Torus

end PMix.Fixed
