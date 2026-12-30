module

public import Sharp.Edges
public import Sharp.Comparison

/-! # Density Frankl–Rödl with uniform error -/

@[expose] public section

noncomputable section
open Finset Real

namespace Sharp

variable {γ ρ : ℝ} {n : ℕ}

theorem noise_indicator (hr : |ρ| < 1) (B : Finset (Cube n)) :
    dens B ^ (2/(1-|ρ|)) ≤ dot (ind B) (noise ρ (ind B)) := by
  have h := reverse_hypercontractivity hr _ _ (ind_nonneg B) (ind_nonneg B)
  rw [pn_ind _ (sub_pos.mpr hr), ← Real.rpow_add_of_nonneg (dens_nn B)
    (by exact inv_nonneg.mpr (sub_pos.mpr hr).le) (by exact inv_nonneg.mpr (sub_pos.mpr hr).le), ← two_mul, ← div_eq_mul_inv] at h
  exact h

theorem form_id (d : ℕ) (B : Finset (Cube n)) :
    dot (ind B) (diffOp d (ind B)) = (edgeProb B d + edgeProb B (d+1))/2 -
      dot (ind B) (noise (rho n d) (ind B)) := by
  rw [← edge_id, ← edge_id]
  simp only [dot, avg, diffOp, mul_sub, ← mul_div_assoc, mul_add, sum_sub_distrib,
    sum_add_distrib, ← sum_div]
  ring


/-- Theorem 2.1 (proved in Appendix A), with the true cardinality of ordered pairs. -/
theorem density_Frankl_Rodl (hg : 0 < γ) (hg' : γ < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ d : ℕ, (d:ℝ) = (1-γ)*n → Even d →
      ∀ B : Finset (Cube n), 2 * (dens B/2) ^ (1/γ) - C * logErr n ≤ edgeProb B d := by
  obtain ⟨C,hC,N,hN⟩ := operator_comparison (half_pos hg) (by linarith)
  obtain ⟨M,hM⟩ := exists_nat_gt (2/γ)
  refine ⟨2*C,by positivity,max N M,?_⟩
  intro n hn d hd hev B
  have hbig : 2/γ < (n:ℝ) := hM.trans_le (by exact_mod_cast le_of_max_le_right hn)
  have hp : (0:ℝ) < n := lt_trans (by positivity) hbig
  have hlo : γ/2*n ≤ d := by nlinarith
  have hhi : (d:ℝ)+1 ≤ (1-γ/2)*n := by
    have := (div_lt_iff₀ hg).mp hbig
    linarith
  obtain ⟨E,he,hl,hh⟩ := parity_part B
  have hop := (hN n (le_of_max_le_left hn) d hlo hhi (ind E)).2
  have ho : Odd (d+1) := hev.add_one
  have ez : edgeProb E (d+1) = 0 := by simp [edgeProb, parity_avoid hh ho]
  rw [form_id, ez, add_zero, dot_ind, abs_le] at hop
  have hr : rho n d = 2*γ-1 := by rw [rho, hd]; field_simp; ring
  have ha : |rho n d| = 1-2*γ := by rw [hr,abs_of_neg (by linarith)]; ring
  have hb := noise_indicator (show |rho n d| < 1 by linarith) E
  rw [ha, show 2/(1-(1-2*γ)) = 1/γ by field_simp; ring] at hb
  have hpow := Real.rpow_le_rpow (div_nonneg (dens_nn B) (by norm_num)) hl (by positivity : 0 ≤ 1/γ)
  have hbound := mul_le_mul_of_nonneg_left (dens_le E) (mul_nonneg hC.le (logErr_nonneg n))
  linarith [edgeProb_mono he d]

end Sharp
