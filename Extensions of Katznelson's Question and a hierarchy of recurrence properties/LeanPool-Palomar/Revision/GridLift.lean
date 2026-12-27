module
public import Revision.TheoremA
public import Revision.HaarPhase

/-! Dyadic blocks of squares. Lipschitz interpolation includes the endpoints. -/
@[expose] public section
noncomputable section
namespace Katznelson.Square
open Finset
open Set TopologicalSpace Filter Topology Function MeasureTheory
open scoped NNReal ENNReal


open Tower
theorem lift_small (x : Torus) : ∃ t : ℝ, (t : Torus) = x ∧ |t| ≤ 1/2 := by
  obtain ⟨u,hu⟩ : ∃ u : ℝ, (u : Torus) = x := QuotientAddGroup.mk_surjective _
  exact ⟨u-round u,(torus_sub_integer u _).trans hu,abs_sub_round u⟩

def rep (x : Torus) : ℝ := (lift_small x).choose
theorem reduce (x : Torus) : (rep x : Torus) = x := (lift_small x).choose_spec.1
theorem ly (x : Torus) : |rep x| ≤ 1/2 := (lift_small x).choose_spec.2

theorem interp {N : ℕ} (hN : 0 < N) (b : ℕ → Torus) :
    ∃ c : ℕ → ℝ, (∀ n, |c (n+1) - c n| ≤ 1/N) ∧
      (∀ j < N, c (j^2) = 0) ∧ c ((2*N)^2) = 0 ∧
      ∀ j, N ≤ j → j < 2*N → (c (j^2) : Torus) = b (j^2) := by
  let u (n : ℕ) := if N^2 ≤ n ∧ n < (2*N)^2 then rep (b n) else 0
  let K : ℝ≥0 := ⟨1/N,by positivity⟩
  have hz {j : ℕ} (hj : j < N) : u (j^2) = 0 :=
    ite_eq_right (fun h => (not_le.mpr (Nat.pow_lt_pow_left hj (by decide : 2 ≠ 0))) h.1)
  have hu (n) : |u n| ≤ 1/2 := by
    unfold u
    split
    · exact ly _
    norm_num
  have hl {i j : ℕ} (hi : i ≤ j) :
      dist (u (i^2)) (u (j^2)) ≤ K * dist (i^2) (j^2) := by
    rcases hi.eq_or_lt with rfl|hj
    · simp
    by_cases h : j < N
    · rw [hz h,hz (hj.trans h),dist_self]; positivity
    have hd : N + i^2 ≤ j^2 := by
      nlinarith [Nat.mul_le_mul_right j (show i+1 ≤ j by omega),Nat.mul_le_mul_left i hj.le]
    have hd' : (N:ℝ) + (i:ℝ)^2 ≤ (j:ℝ)^2 := by exact_mod_cast hd
    calc
      dist (u (i^2)) (u (j^2)) ≤ (1:ℝ) := by
        rw [Real.dist_eq]
        exact (abs_sub _ _).trans ((add_le_add (hu _) (hu _)).trans (by norm_num))
      _ ≤ (K:ℝ) * dist (i^2) (j^2) := by
        rw [Nat.dist_eq,abs_sub_comm]
        push_cast
        change 1 ≤ 1/(N:ℝ) * _
        rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity : (0:ℝ) < N)]
        exact le_trans (by linarith) (le_abs_self _)
  have hk : LipschitzOnWith K u (Set.range fun i : ℕ => i^2) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rcases le_total i j with h|h
    · exact hl h
    rw [dist_comm,dist_comm (i^2)]
    exact hl h
  obtain ⟨c,hc,he⟩ := hk.extend_real
  have hb (i : ℕ) : c (i^2) = u (i^2) := (he (Set.mem_range_self i)).symm
  refine ⟨c,fun n => ?_,fun i hi => (hb i).trans (hz hi),?_,fun j hj hy => ?_⟩
  · have hh := hc.dist_le_mul (n+1) n
    rw [show (K:ℝ) = 1/N from rfl] at hh
    simpa [Real.dist_eq,Nat.dist_eq] using hh
  · rw [hb]
    exact ite_eq_right (fun h => (lt_irrefl _) h.2)
  rw [hb,show u (j^2) = rep (b (j^2)) from ite_eq_left
    ⟨Nat.pow_le_pow_left hj _,Nat.pow_lt_pow_left hy (by decide)⟩,reduce]

end Katznelson.Square
end
