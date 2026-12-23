module
public import Witness.Independent
/-! Every tower base is ergodic. -/
@[expose] public section
noncomputable section
namespace Witness.Tower.Plan
open MeasureTheory Filter Set
open scoped Topology symmDiff
variable {X : Type*} [MeasurableSpace X] {C : Clock X}
  {B : Plan C} {T : ℕ → Tile} {ε : ℕ → ℝ} {η : ℝ} {A : Set X}


theorem invariant_trivial (hr : SpaceRoom C T ε η) (ha : MeasurableSet A)
    (hh : B.base.act step ⁻¹' A = A) :
    C.R.measure.real A ≤ C.R.measure.real A * C.R.measure.real A := by
  by_contra! h
  let d := (C.R.measure.real A - C.R.measure.real A * C.R.measure.real A)/4
  have hd : 0 < d := div_pos (sub_pos.mpr h) (by norm_num)
  obtain ⟨k,D,he⟩ := B.exhausts.approx C.R.measure ha hd
  obtain ⟨j,hj,hq⟩ := ((eventually_ge_atTop k).and
    (hr.heights.sum.tendsto_atTop_zero.eventually (gt_mem_nhds hd))).exists
  obtain ⟨u,hu⟩ := B.exhausts.refines hj
  have hm := invariant_bound hr ha hh j (u ⁻¹' D)
  rw [← preimage_comp,← hu,← mul_one_div (2:ℝ)] at hm
  let F := B.level k ⁻¹' D
  have h1 := (abs_lt.mp ((set_inter_distance C.R.measure A F A).trans_lt he)).2
  rw [inter_self] at h1
  have h2 := (abs_lt.mp ((set_distance C.R.measure A F).trans_lt he)).1
  have h3 := mul_le_mul_of_nonneg_right h2.le
    (measureReal_nonneg (μ := C.R.measure) (s := A))
  have h4 := mul_le_of_le_one_right hd.le (measureReal_le_one (μ := C.R.measure) (s := A))
  change 1/(C.P j : ℝ) < d at hq
  unfold F at *
  unfold d at *
  linarith

theorem base_ergodic (B : Plan C) (hr : SpaceRoom C T ε η) :
    Ergodic (B.base.act step) C.R.measure := by
  refine Ergodic.of_preimage_eq (B.base.preserves _) ?_
  intro A ha hh
  rw [eventuallyEmptyOrUniv_iff',ae_eq_empty,ae_eq_univ]
  have hu := invariant_trivial hr ha hh
  have h : C.R.measure.real A * C.R.measure.real Aᶜ = 0 := by
    refine le_antisymm ?_ (mul_nonneg measureReal_nonneg measureReal_nonneg)
    rw [measureReal_compl ha,probReal_univ]
    linarith
  exact (mul_eq_zero.mp h).imp (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
end Witness.Tower.Plan
