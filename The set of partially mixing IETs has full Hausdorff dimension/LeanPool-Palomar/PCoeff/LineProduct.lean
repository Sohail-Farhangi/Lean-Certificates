module

public import PCoeff.LineShift

/-! # Uniform estimate for the product of a flag and its excess -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Pencil
open PMix.Rauzy Suspend PMix.Fixed.Clock Edge Matrix Finset
open scoped Matrix Classical
variable {k m n N : ℕ} {p : Rows (Fin k)} {i j : Fin k}
  {x y z v : Fin k → ℝ} {s t : ℝ} {L u w : List (Fin k)}
  {a b : Fin k → ℤ} {F G : (Fin k → ℝ) → ℝ}

variable {x' y' : Fin k → ℝ} {U R : ℝ}


def changeBound (p : Rows (Fin k)) (N : ℕ) (R : ℝ)
    (x x' y y' : Fin k → ℝ) :=
  (↑(1+rate p N:ℕ)+1:ℝ) * ‖x'-x‖ + fee p * ‖y'-y‖ * R

theorem term_shift (hp : Standard p) (hx : ∀ i, 0 < x i) (hx' : ∀ i, 0 < x' i)
    (hn : ∀ w ∈ eligible p v, w.length ≤ N) (hL : L.length+1 ≤ fee p)
    (hu : U ∈ Set.Ioo (0:ℝ) 1) (i : Fin k)
    (hi : x i ≤ R) (hf : Line (fee p) F) (hy : F y' ∈ Set.Icc (0:ℝ) 1) (y : Fin k → ℝ) :
    F y' * excess p v U L i x' - F y * excess p v U L i x ≤
      changeBound p N R x x' y y' := by
  rw [changeBound,show F y' * excess p v U L i x' - F y * excess p v U L i x =
    F y' * (excess p v U L i x' - excess p v U L i x) +
    (F y'-F y) * excess p v U L i x by ring]
  refine add_le_add ((mul_le_mul_of_nonneg_left (excess_shift hp hx hx' hn hL hu i) hy.1).trans
    (mul_le_of_le_one_left (by positivity) hy.2)) ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul (hf.lip y' y) ((excess_abs hx hu p v L i).trans hi)
    (abs_nonneg _) (by positivity)

end Pencil

end PMix.Fixed
