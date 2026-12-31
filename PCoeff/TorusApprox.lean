module

public import PCoeff.TorusBins

/-! # A bounded approximation with two nonnegative coefficients -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Torus

theorem approx {P Q : ℝ} (hp : 0 < P) (hq : 0 < Q) {N : ℕ} (hn : 0 < N) :
    ∃ m n : ℕ, 0 < m+n ∧ m+n ≤ N ∧ |m*P - n*Q| ≤ (P+Q)/N := by
  obtain ⟨j,k,hk,hl,h⟩ := close_mod hn (P/(P+Q))
  have hh : 1 / (N:ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity)
  obtain ⟨h₁,h₂⟩ := abs_lt.mp (h.trans_le hh)
  have hpq := add_pos hp hq
  have hm : (k:ℝ) * (P/(P+Q)) ≤ k :=
    mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) hpq.le)
  have hj : 0 ≤ j := by
    have h₃ : (-1:ℝ) < j := by
      have : 0 ≤ (k:ℝ) * (P/(P+Q)) := by positivity
      linarith
    have : (-1:ℤ) < j := by exact_mod_cast h₃
    omega
  have hj' : j ≤ k := by
    have h₃ : (j:ℝ) < k+1 := by linarith
    have : j < k+1 := by exact_mod_cast h₃
    omega
  refine ⟨(k-j).toNat,j.toNat,by omega,by omega,?_⟩
  have he : ((k-j).toNat:ℝ)*P - (j.toNat:ℝ)*Q = (k*(P/(P+Q))-j)*(P+Q) := by
    have h₄ : ((k-j).toNat:ℝ) = (k:ℝ)-j := by exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hj')
    have h₅ : (j.toNat:ℝ) = (j:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hj
    rw [h₄,h₅]
    field_simp
    ring
  rw [he,abs_mul,abs_of_pos hpq]
  exact (mul_le_mul_of_nonneg_right h.le hpq.le).trans_eq (by ring)

end Torus

end PMix.Fixed
