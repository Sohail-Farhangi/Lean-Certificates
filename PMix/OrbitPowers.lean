module

public import PMix.OrbitSphere

/-! # A common finite bound on powers nearly returning a unit phase to one -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


theorem power_close (z : ℂ) (hz : ‖z‖ = 1) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ‖z^n-1‖ < ε := by
  have h (n : ℕ) : z^n ∈ UnitPhases := by simp [UnitPhases,norm_pow,hz]
  obtain ⟨c,_,a,ha,ht⟩ := (isCompact_sphere (0:ℂ) 1).tendsto_subseq h
  obtain ⟨j,hj⟩ := Metric.tendsto_atTop.mp ht (ε/2) (half_pos he)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (ha (Nat.lt_succ_self j)).le
  have hp : 0 < k := by have := ha (Nat.lt_succ_self j); omega
  have hu := (dist_triangle_right (z^(a (j+1))) (z^(a j)) c).trans_lt
    (add_lt_add (hj (j+1) (by omega)) (hj j le_rfl))
  refine ⟨k,hp,?_⟩
  rw [add_halves,dist_eq_norm,hk,pow_add,← mul_sub_one,norm_mul,norm_pow,hz,one_pow,one_mul] at hu
  exact hu

theorem uniform_power {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ z : ℂ, ‖z‖ = 1 → ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ ‖z^k-1‖ < ε := by
  by_contra! hn
  choose z hz h using hn
  have hs (j : ℕ) : z j ∈ UnitPhases := by simp [UnitPhases,hz]
  obtain ⟨c,hc,a,ha,ht⟩ := (isCompact_sphere (0:ℂ) 1).tendsto_subseq hs
  obtain ⟨k,hk,hu⟩ := power_close c (by simpa using hc) he
  have hv := ((ht.pow k).sub (tendsto_const_nhds (x:=(1:ℂ)))).norm
  obtain ⟨j,hj,h'⟩ := ((ha.tendsto_atTop.eventually (eventually_ge_atTop k)).and
    (hv.eventually (gt_mem_nhds hu))).exists
  exact not_lt_of_ge (h (a j) k hk hj) h'

end PMix.Twist
