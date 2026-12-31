module

public import PMix.TowerPhase
public import Mathlib.Algebra.Ring.GeomSum

/-! # Orthogonality of the discrete Fourier grid -/
@[expose] public section
noncomputable section
open PMix.Tower Finset Real
open scoped ComplexConjugate
namespace PMix.Sampling

theorem phase_ne_one {x : ℝ} (h : x ≠ 0) (hx : |x| < 1) : phase x ≠ 1 := by
  intro he
  have hf := phase_gap x 0
  rw [he,phase_zero,sub_zero,sub_self,norm_zero,Rounding.error] at hf
  have hz : x = round x := sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))
  have hu : |(round x:ℤ)| < 1 := by
    exact_mod_cast (show |((round x:ℤ):ℝ)| < 1 from hz ▸ hx)
  have hh : round x = 0 := by rw [abs_lt] at hu; omega
  exact h (by rw [hz,hh,Int.cast_zero])

theorem phase_conj (x : ℝ) : conj (phase x) = phase (-x) := by
  apply mul_left_cancel₀ (show phase x ≠ 0 from norm_ne_zero_iff.mp (by simp))
  rw [Complex.mul_conj',norm_phase,← phase_add]
  simp

theorem off_diag {i j G : ℕ} (hi : i < G) (hj : j < G) (hn : i ≠ j) :
    ∑ r ∈ range G, phase (r / (G:ℝ) * i) * conj (phase (r / (G:ℝ) * j)) = 0 := by
  have hG : 0 < (G:ℝ) := by exact_mod_cast (show 0 < G by omega)
  let x := ((i:ℝ) - j) / G
  have hx : x ≠ 0 := div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hn)) hG.ne'
  have hh : |x| < 1 := by
    unfold x
    rw [abs_div,abs_of_pos hG,div_lt_iff₀ hG,one_mul,abs_lt]
    constructor <;> linarith only [(Nat.cast_lt (α:=ℝ)).mpr hi,(Nat.cast_lt (α:=ℝ)).mpr hj,
      Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) j]
  have he (r : ℕ) : phase (r / (G:ℝ) * i) * conj (phase (r / (G:ℝ) * j)) =
      phase x ^ r := by
    rw [phase_conj, ← phase_add,phase_pow]
    congr 1
    unfold x
    ring
  simp_rw [he]
  apply mul_right_cancel₀ (sub_ne_zero.mpr (phase_ne_one hx hh))
  rw [geom_sum_mul,zero_mul,phase_pow]
  have he' : (G:ℝ)*x = ((i:ℤ)-j:ℤ) := by
    unfold x
    push_cast
    field_simp
  rw [he',phase_int,sub_self]

end PMix.Sampling
