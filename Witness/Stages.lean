module
public import Witness.FlatAligned
public import Witness.Invariance
/-! Locating the comparison times for the two different placements. -/
@[expose] public section
noncomputable section
namespace Witness.Tower
open Filter MeasureTheory
open scoped Topology
variable {X : Type*} [MeasurableSpace X] {C : Clock X}
  {B : Plan C} {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ}

theorem flat_invariant (hr : Ready C T ε η) {x : Lp ℂ 2 C.law}
    (hx : Eigen ((rigidPlan C T).towerU T) x) :
    (rigidPlan C T).towerU T step x = x := by
  apply Plan.invariant hr.toSpaceRoom
  intro k e he
  obtain ⟨z,hz,h⟩ := hx
  let n := C.P k * (T k).len
  refine ⟨k,n,z^n,le_rfl,⟨_,0,C.positive k,rfl,flat_aligned _ _ (hr.copies k),
    Or.inl rfl⟩,by rw [norm_pow,hz,one_pow],?_⟩
  rwa [powers_scalar h,sub_self,norm_zero]

theorem locate (C : Clock X) {k n : ℕ} (hn : C.P k ≤ n) :
    ∃ j ≥ k, C.P j ≤ n ∧ n < C.P (j+1) := by
  have ex : ∃ j : ℕ, k ≤ j ∧ n < C.P (j+1) := by
    obtain ⟨m,hm⟩ := eventually_atTop.mp (C.grows.eventually (eventually_gt_atTop n))
    exact ⟨max k m,le_max_left _ _,hm _ (by omega)⟩
  obtain ⟨ha,hb⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,ha,?_,hb⟩
  by_cases he : Nat.find ex = k
  · rwa [he]
  by_contra! h
  exact Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega)
    ⟨by omega,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find ex)]⟩

theorem Irregular.lag (hi : Irregular B T ε) {j n : ℕ} (h1 : C.P j ≤ n)
    (h2 : 2*n ≤ C.P (j+1)) : B.AtLag T j n := by
  let d := n/C.P j
  have hp := C.positive j
  have hd : 0 < d := Nat.div_pos h1 hp
  have hu : 2*d ≤ C.radix j := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [← mul_assoc,mul_comm (C.P j),mul_assoc,C.factor]
    exact (Nat.mul_le_mul_left 2 (Nat.mul_div_le n (C.P j))).trans h2
  exact ⟨d,n%C.P j,Nat.mod_lt n hp,(Nat.div_add_mod n (C.P j)).symm,
    (hi j d hd (by omega)).2,Or.inr (hi j (d+1) (by omega) (by omega)).2⟩

theorem Irregular.choose_lag (hi : Irregular B T ε) (hr : Ready C T ε η)
    {k n : ℕ} (hn : C.P k ≤ n) : ∃ j ≥ k, B.AtLag T j n ∨ B.AtLag T j (2*n) := by
  obtain ⟨j,hj,h1,h2⟩ := locate C hn
  by_cases hh : 2*n ≤ C.P (j+1)
  · exact ⟨j,hj,Or.inl (hi.lag h1 hh)⟩
  refine ⟨j+1,by omega,Or.inr (hi.lag (by omega) ?_)⟩
  have hh' := Nat.mul_le_mul_left (C.P (j+1)) (hr.tall (j+1))
  rw [C.factor] at hh'
  omega
end Witness.Tower
