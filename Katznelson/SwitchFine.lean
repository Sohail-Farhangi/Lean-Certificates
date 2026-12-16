module
public import Katznelson.SwitchScalars

/-! Linear growth of the number of grid coordinates leaves ample room for the sample and accuracy bounds. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {K d t J H r T : ℕ} {ε η ν : ℝ} (D : Reducer (Fin r) t η)

theorem separated (D : Reducer (Fin r) t η) :
    0 < ‖1-ch 1 (root D.s)‖ := by
  apply norm_pos_iff.mpr
  apply sub_ne_zero.mpr
  exact (ch_one_ne (by simpa using root_nonzero (n:=1) (q:=D.s) (by decide) D.order)).symm

theorem fine {m N : ℕ} (hN : 6 ≤ N) (hm : 4*m ≤ N^2) :
    (4*m:ℕ)*(3/((N^5:ℕ):ℝ)) ≤ 1 := by
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  have he : 4*m*3 ≤ N^5 := (Nat.mul_le_mul hm (show 3 ≤ N^3 by
    exact le_trans (by omega) (Channels.base_power hN 3 (by decide)))).trans
    (le_of_eq (pow_add N 2 3).symm)
  exact_mod_cast he

theorem above (U : ℕ) :
    ∃ N : ℕ, U < N ∧ 6 ≤ N ∧ π ≤ (N^5:ℕ) ∧
      3/((N^5:ℕ):ℝ) < ‖1-ch 1 (root D.s)‖ := by
  have hp := separated D
  obtain ⟨N,hb,hN,hπ,ht⟩ := denominator U (show 0 < ‖1-ch 1 (root D.s)‖/6 by positivity)
  have h5 : (N:ℝ) ≤ (N^5:ℕ) := by exact_mod_cast Channels.base_power hN 5 (by decide)
  refine ⟨N,hb,hN,hπ.trans h5,?_⟩
  apply lt_of_le_of_lt (div_le_div_of_nonneg_left (by norm_num) (by positivity) h5)
  rw [show (3:ℝ)/(N:ℝ) = 3*(1/(N:ℝ)) by ring]
  linarith

theorem count_grid {H J T c d N : ℕ} (hc : 0 < c) (hd : d < N)
    (hb : (1+H+T*(64*(H+4*J)))*c ≤ N) :
    d < c*N ∧ c*N ≤ N^2 ∧ H*(c*N) ≤ N^2 ∧ T*(64*((H+4*J)*(c*N))) ≤ N^2 := by
  have he := Nat.mul_le_mul_right N hb
  refine ⟨hd.trans_le (Nat.le_mul_of_pos_left _ hc),?_⟩
  rw [sq]
  simp only [add_mul,one_mul,mul_assoc] at he ⊢
  omega

end Katznelson.Switches
end
