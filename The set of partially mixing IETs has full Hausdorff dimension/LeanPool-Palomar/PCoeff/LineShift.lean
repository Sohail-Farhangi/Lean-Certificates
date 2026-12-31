module

public import PCoeff.LineControl

/-! # Variation of a single priced deficit across a return -/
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

def excess (p : Rows (Fin k)) (v : Fin k → ℝ) (U : ℝ) (L : List (Fin k)) (i : Fin k)
    (x : Fin k → ℝ) := miss p v L i x - U * x i

theorem excess_abs (hx : ∀ i, 0 < x i) (hu : U ∈ Set.Ioo (0:ℝ) 1)
    (p : Rows (Fin k)) (v : Fin k → ℝ) (L : List (Fin k)) (i : Fin k) :
    |excess p v U L i x| ≤ x i := by
  obtain ⟨h₁,h₂⟩ := miss_range p hx v L i
  unfold excess
  exact abs_le.mpr ⟨by linarith only [h₁,mul_le_of_le_one_left (hx i).le hu.2.le],
    (sub_le_self _ (mul_pos hu.1 (hx i)).le).trans h₂⟩

theorem excess_shift (hp : Standard p) (hx : ∀ i, 0 < x i) (hx' : ∀ i, 0 < x' i)
    (hn : ∀ w ∈ eligible p v, w.length ≤ N) (hL : L.length+1 ≤ fee p)
    (hu : U ∈ Set.Ioo (0:ℝ) 1) (i : Fin k) :
    excess p v U L i x' - excess p v U L i x ≤
      (↑(1+rate p N:ℕ)+1:ℝ) * ‖x'-x‖ := by
  have he : |x' i - x i| ≤ ‖x'-x‖ := by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (x'-x) i
  have hf := (mul_le_of_le_one_left (abs_nonneg (x' i-x i)) hu.2.le).trans he
  have hg := mul_le_mul_of_nonneg_left (neg_le_abs (x' i-x i)) hu.1.le
  unfold excess
  linarith only [hg,hf,miss_lip hp hx hx' hn hL i]

end Pencil

end PMix.Fixed
