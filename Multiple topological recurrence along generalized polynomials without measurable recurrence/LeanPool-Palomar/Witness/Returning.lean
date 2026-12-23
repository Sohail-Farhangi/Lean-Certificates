module
public import Witness.Stages
/-! The irregular placement rules out all non-invariant rigid vectors. -/
@[expose] public section
noncomputable section
namespace Witness
open MeasureTheory Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Returns (U : Rep H) (x : H) : Prop :=
  ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ Tendsto (fun i => U (atTime (m i)) x) atTop (𝓝 x)

theorem double_error (U : Rep H) (x : H) (n : ℕ) :
    ‖U (atTime (2*n)) x - x‖ ≤ 2*‖U (atTime n) x - x‖ := by
  rw [two_mul,atTime_add,map_mul]
  let v := U (atTime n)
  have h := dist_triangle (v (v x)) (v x) x
  rw [v.isometry.dist_eq,← two_mul,dist_eq_norm,dist_eq_norm] at h
  exact h

namespace Tower
variable {X : Type*} [MeasurableSpace X] {C : Clock X}
  {B : Plan C} {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

theorem Irregular.invariant (hi : Irregular B T ε) (hr : Ready C T ε η)
    {x : Lp ℂ 2 C.law} (hx : Returns (B.towerU T) x) : B.towerU T step x = x := by
  apply Plan.invariant hr.toSpaceRoom
  intro k e he
  obtain ⟨m,hm,ht⟩ := hx
  obtain ⟨i,hi₁,hi₂⟩ := ((hm.eventually (eventually_ge_atTop (C.P k))).and
    (Metric.tendsto_nhds.mp ht _ (half_pos he))).exists
  rw [dist_eq_norm] at hi₂
  obtain ⟨j,hj,hj'|hj'⟩ := hi.choose_lag hr hi₁
  · refine ⟨j,m i,1,hj,hj',norm_one,?_⟩
    rw [one_smul]
    exact hi₂.trans (half_lt_self he)
  · refine ⟨j,2*m i,1,hj,hj',norm_one,?_⟩
    rw [one_smul]
    exact (double_error _ _ _).trans_lt (by linarith)
end Tower
end Witness
