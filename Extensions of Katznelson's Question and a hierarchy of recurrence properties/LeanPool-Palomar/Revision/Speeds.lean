module
public import Revision.Shell
public import Katznelson.Sphere
public import Katznelson.Signed

/-! A short shift on one clock and a full grid on the other. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sampler
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory


variable {m N : ℕ}
def grid {m : ℕ} (i : Fin m) := i.val • root m

def short (N : ℕ) (i : Fin m) := i.val • root (m*N)

theorem short_eq (hm : 0 < m) (hN : 0 < N) (i : Fin m) :
    N • short N i = grid i := by rw [short,grid,smul_comm,root_link hm hN]

theorem short_bound (hN : 0 < N) (i : Fin m) : ‖short N i‖ < 1/(N:ℝ) := by
  have hm : 0 < m := Nat.zero_lt_of_lt i.isLt
  rw [short,root,← AddCircle.coe_nsmul,nsmul_eq_mul,mul_one_div,Nat.cast_mul]
  apply (Tower.torus_bound _).trans_lt
  rw [abs_of_nonneg (by positivity),div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast i.isLt) (by positivity)

theorem choose_speed (hm : 0 < m) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ (∀ i : Fin m, N • grid i = 0) ∧
      ∀ i : Fin m, ‖short N i‖ < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/ε)
  have hn' : 0 < n := by exact_mod_cast (show (0:ℝ) < n from lt_trans (by positivity) hn)
  refine ⟨n*m,by positivity,fun i => ?_,fun i => (short_bound (by positivity) _).trans ?_⟩
  · rw [grid,mul_smul,smul_comm m,root_order hm,smul_zero,smul_zero]
  rw [div_lt_iff₀ (by positivity),mul_comm]
  have hi := hn.trans_le (by exact_mod_cast Nat.le_mul_of_pos_right n hm : (n:ℝ) ≤ ↑(n*m))
  exact (div_lt_iff₀ he).mp hi

end Katznelson.Sampler
end
