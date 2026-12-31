module

public import PMix.Frostman

/-!
# From induction cylinders to metric balls (§6.4)

A fixed level of a coding is allowed to be countable, with overlaps on
background-null sets. No restriction on cylinder shape or eccentricity is
needed. The measure whose dimension is sought need not be absolutely
continuous with respect to the background measure.
-/

@[expose] public section
open Set MeasureTheory Metric
open scoped ENNReal

namespace PMix

variable {E : Type*} [MetricSpace E] [MeasurableSpace E]
  {V ν : Measure E}

section Level

variable {ι : Type*} [Countable ι] {U : ι → Set E} {r : ℝ}

/-- In a family whose members all meet the ball, every member lies inside
the ball of twice the radius. Only the overlaps for the volume V matter. -/
theorem cylinder_volume_sum (x : E) (hr : 0 < r)
    (hm : ∀ i, MeasurableSet (U i))
    (hd : Pairwise (fun i j => AEDisjoint V (U i) (U j)))
    (hs : ∀ i, ediam (U i) ≤ ENNReal.ofReal r)
    (hh : ∀ i, (U i ∩ ball x r).Nonempty) :
    (∑' i, V (U i)) ≤ V (ball x (2*r)) := by
  rw [← measure_iUnion₀ (μ := V) (f := U) hd (fun i => (hm i).nullMeasurableSet)]
  apply measure_mono
  intro y hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp hy
  obtain ⟨z, hz, hz'⟩ := hh i
  have hf : ediam (U i) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hs i)
  have hdist : dist y z ≤ r :=
    (dist_le_diam_of_mem' hf hi hz).trans (ENNReal.toReal_le_of_le_ofReal hr.le (hs i))
  rw [mem_ball, two_mul]
  exact (dist_triangle y z x).trans_lt (add_lt_add_of_le_of_lt hdist (mem_ball.mp hz'))

/-- A bound in terms of ordinary real diameters, with boundedness explicit
as the real-valued diameter of an unbounded set is defined to be zero. -/
theorem cylinder_volume_sum_of_diam (x : E) (hr : 0 < r)
    (hm : ∀ i, MeasurableSet (U i))
    (hd : Pairwise (fun i j => AEDisjoint V (U i) (U j)))
    (hb : ∀ i, Bornology.IsBounded (U i))
    (hs : ∀ i, diam (U i) ≤ r)
    (hh : ∀ i, (U i ∩ ball x r).Nonempty) :
    (∑' i, V (U i)) ≤ V (ball x (2*r)) := by
  refine cylinder_volume_sum x hr hm hd (fun i => ?_) hh
  exact ediam_le_of_forall_dist_le (fun _ hy _ hz =>
    (dist_le_diam_of_mem (hb i) hy hz).trans (hs i))

/-- Sum the cylinder mass comparison only over cylinders meeting the ball.
No pairwise disjointness for the measure ν is assumed. -/
theorem cylinder_ball_bound (x : E) (hr : 0 < r) {L : ℝ≥0∞}
    (hm : ∀ i, MeasurableSet (U i))
    (hd : Pairwise (fun i j => AEDisjoint V (U i) (U j)))
    (hs : ∀ i, ediam (U i) ≤ ENNReal.ofReal r)
    (hcover : ∀ᵐ y ∂ν, y ∈ ⋃ i, U i)
    (hcost : ∀ i, ν (U i) ≤ L * V (U i)) :
    ν (ball x r) ≤ L * V (ball x (2*r)) := by
  let J := {i // (U i ∩ ball x r).Nonempty}
  have hsub : ball x r ≤ᵐ[ν] ⋃ i : J, U i.val := by
    filter_upwards [hcover] with y hy hy'
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨⟨i, y, hi, hy'⟩, hi⟩
  have hvol : (∑' i : J, V (U i.val)) ≤ V (ball x (2*r)) :=
    cylinder_volume_sum (U := fun i : J => U i.val) x hr (fun i => hm i.val)
      (fun _ _ h => hd (Subtype.coe_injective.ne h)) (fun i => hs i.val) fun i => i.property
  calc
    ν (ball x r) ≤ ν (⋃ i : J, U i.val) := measure_mono_ae hsub
    _ ≤ ∑' i : J, ν (U i.val) := measure_iUnion_le _
    _ ≤ ∑' i : J, L * V (U i.val) := ENNReal.tsum_le_tsum fun i => hcost i.val
    _ = L * ∑' i : J, V (U i.val) := ENNReal.tsum_mul_left
    _ ≤ L * V (ball x (2*r)) := mul_le_mul_right hvol L

end Level

theorem cylinder_volume_finset {ι : Type*} [Fintype ι] {U : ι → Set E} {r : ℝ}
    (x : E) (hr : 0 < r)
    (hm : ∀ i, MeasurableSet (U i))
    (hd : Pairwise (fun i j => AEDisjoint V (U i) (U j)))
    (hb : ∀ i, Bornology.IsBounded (U i))
    (hs : ∀ i, diam (U i) ≤ r)
    (hh : ∀ i, (U i ∩ ball x r).Nonempty) :
    (∑ i, V (U i)) ≤ V (ball x (2*r)) := by
  simpa only [tsum_fintype] using cylinder_volume_sum_of_diam x hr hm hd hb hs hh

/-- The first integer depth guaranteed to have diameter at most r. -/
theorem cylinder_depth_bound {a M r : ℝ} (ha : 0 < a) (hM : 0 < M) (hr : 0 < r) :
    M * Real.exp (-a * ↑⌈Real.log (M / r) / a⌉₊) ≤ r := by
  let n := ⌈Real.log (M / r) / a⌉₊
  have h : Real.log (M / r) ≤ a * (n : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp (Nat.le_ceil _)
  have h' := (Real.log_le_iff_le_exp (div_pos hM hr)).mp h
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm r]
  exact (div_le_iff₀ hr).mp h'

variable [BorelSpace E]

/-- If the pushed-forward measure charges the set s, the exponential loss b at
each level and contraction rate a give a dimension loss of at most b/a.
The background bound is needed only at small radii. A fixed extra constant K
in the comparison has no effect on the exponent. -/
theorem dimH_of_cylinder_bound
    {ι : ℕ → Type*} [∀ n, Countable (ι n)] (U : ∀ n, ι n → Set E)
    {s : Set E} {d C r₀ M a b K : ℝ} (hs : 0 < ν s)
    (hC : 0 < C) (hr₀ : 0 < r₀) (hM : 0 < M) (ha : 0 < a)
    (hb : 0 ≤ b) (hK : 0 < K)
    (hvol : ∀ x : E, ∀ r : ℝ, 0 < r → r < r₀ →
      V (ball x r) ≤ ENNReal.ofReal (C * r ^ d))
    (hm : ∀ n, 0 < n → ∀ i, MeasurableSet (U n i))
    (hd : ∀ n, 0 < n → Pairwise (fun i j => AEDisjoint V (U n i) (U n j)))
    (hdiam : ∀ n, 0 < n → ∀ i, ediam (U n i) ≤
      ENNReal.ofReal (M * Real.exp (-a * n)))
    (hcover : ∀ n, 0 < n → ∀ᵐ y ∂ν, y ∈ ⋃ i, U n i)
    (hcost : ∀ n, 0 < n → ∀ i,
      ν (U n i) ≤ ENNReal.ofReal (K * Real.exp (b * n)) * V (U n i)) :
    ENNReal.ofReal (d - b / a) ≤ dimH s := by
  have h2 : (0 : ℝ) < 2 := zero_lt_two
  refine dimH_of_exponential_ball_bound (d := d) hs
    (mul_pos (mul_pos hK hC) (Real.rpow_pos_of_pos h2 d))
    (lt_min (half_pos hr₀) hM) hM ha hb ?_
  intro x r hr hr'
  obtain ⟨hr₂, hrM⟩ := lt_min_iff.mp hr'
  have hr₂' : 2 * r < r₀ := by
    rw [mul_comm]
    exact (lt_div_iff₀ h2).mp hr₂
  let n := ⌈Real.log (M / r) / a⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (div_pos (Real.log_pos ((one_lt_div hr).mpr hrM)) ha)
  have hdiam' (i) : ediam (U n i) ≤ ENNReal.ofReal r :=
    (hdiam n hn i).trans (ENNReal.ofReal_le_ofReal (cylinder_depth_bound ha hM hr))
  refine (cylinder_ball_bound x hr (hm n hn) (hd n hn) hdiam'
    (hcover n hn) (hcost n hn)).trans ?_
  refine (mul_le_mul_right (hvol x _ (mul_pos h2 hr) hr₂') _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (mul_pos hK (Real.exp_pos _)).le, Real.mul_rpow h2.le hr.le]
  congr 1
  dsimp [n]
  ring

end PMix
