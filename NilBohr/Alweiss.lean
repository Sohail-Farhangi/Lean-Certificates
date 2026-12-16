module

public import NilBohr.QuantitativeBohrEnergy
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# A binary obstruction on the phase set of Alweiss

This file gives a direct proof of the coloring obstruction using squared
circle distances. The recurrence property needed for this construction
is isolated here and proved in the subsequent modules using circle towers.
-/

@[expose] public section
noncomputable section
namespace NilBohr.Alweiss

open Filter Topology QuantitativeBohr

/-- Phase restrictions sufficient for the binary obstruction. All finite
partial sums are bounded, so the definition does not depend on the value
of an infinite sum in a nonsummable case. -/
def PhaseSet (α : ℕ → ℝ) : Set ℕ :=
  {d | 0 < d ∧ ∃ (i : ℕ) (z : ℕ → ℤ) (w : ℕ → ℝ),
    (∀ j, (d : ℝ) * α j = w j + (z j : ℝ)) ∧
    |w i + 1 / 100| ≤ 1 / 1000000 ∧
    (∀ j, j ≠ i → |w j| ≤ 1 / 1000000) ∧
    ∀ s : Finset ℕ, ∑ j ∈ s, |w j| ≤ 1 / 32}

/-- The recurrence part of the construction, separated from the coloring. -/
def RecurrenceInput : Prop :=
  ∃ α : ℕ → ℝ, Summable α ∧ NilBohrRecurrent (PhaseSet α)

/-- The energy of a frequency family at an integer time. -/
def value (α : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' j, integerDistance ((n : ℝ) * α j) ^ 2

/-- The two colors of consecutive energy bands of width 1/10. -/
def color (α : ℕ → ℝ) (n : ℕ) : Fin 2 :=
  ⟨(⌊10 * value α n⌋ % 2).toNat, by omega⟩

theorem value_converges {α : ℕ → ℝ} (hα : Summable α) (n : ℕ) :
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, integerDistance ((n : ℝ) * α j) ^ 2)
      atTop (𝓝 (value α n)) := by
  have h : Summable (fun j => integerDistance ((n : ℝ) * α j) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (hα.mul_left (n : ℝ)).abs
    intro j
    have h₁ := integerDistance_le_half ((n : ℝ) * α j)
    have h₂ := integerDistance_nonneg ((n : ℝ) * α j)
    have h₃ := integerDistance_le_abs ((n : ℝ) * α j)
    nlinarith
  exact h.hasSum.tendsto_sum_nat

theorem phase_shift (a d t : ℕ) (β w : ℝ) (z : ℤ)
    (h : (d : ℝ) * β = w + z) :
    integerDistance (((a + t * d : ℕ) : ℝ) * β) =
      integerDistance ((a : ℝ) * β + (t : ℝ) * w) := by
  rw [show ((a + t * d : ℕ) : ℝ) * β =
      ((a : ℝ) * β + (t : ℝ) * w) + (((t : ℤ) * z : ℤ) : ℝ) by
        push_cast
        linear_combination (t : ℝ) * h]
  exact integerDistance_add_int _ _

theorem consecutive {α : ℕ → ℝ} (hα : Summable α) {d : ℕ}
    (hd : d ∈ PhaseSet α) (a : ℕ) :
    |value α (a + d) - value α a| ≤ 1 / 32 := by
  obtain ⟨_, _, z, w, h, _, _, hsum⟩ := hd
  apply le_of_tendsto ((value_converges hα (a + d)).sub (value_converges hα a)).abs
  filter_upwards with N
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum ?_).trans (hsum (Finset.range N)))
  intro j _
  have hshift := phase_shift a d 1 (α j) (w j) (z j) (h j)
  simp only [Nat.cast_one, one_mul] at hshift
  rw [hshift]
  simpa only [add_sub_cancel_left] using
    squared_integerDistance_lipschitz ((a : ℝ) * α j + w j) ((a : ℝ) * α j)

theorem equal_band {α : ℕ → ℝ} (hα : Summable α) {d : ℕ}
    (hd : d ∈ PhaseSet α) (a : ℕ) (hc : color α (a + d) = color α a) :
    ⌊10 * value α (a + d)⌋ = ⌊10 * value α a⌋ := by
  have h := abs_le.mp (consecutive hα hd a)
  have hup : ⌊10 * value α (a + d)⌋ < ⌊10 * value α a⌋ + 2 := by
    apply Int.cast_lt (R := ℝ) |>.mp
    push_cast
    linarith [Int.floor_le (10 * value α (a + d)), Int.lt_floor_add_one (10 * value α a)]
  have hdwn : ⌊10 * value α a⌋ < ⌊10 * value α (a + d)⌋ + 2 := by
    apply Int.cast_lt (R := ℝ) |>.mp
    push_cast
    linarith [Int.floor_le (10 * value α a), Int.lt_floor_add_one (10 * value α (a + d))]
  have hp := congrArg Fin.val hc
  simp only [color] at hp
  omega

/-- Squared distance to the integer lattice is the lower envelope of the
quadratics centered at integers, hence has this upper second difference. -/
theorem curvature (x w : ℝ) :
    integerDistance x ^ 2 - 2 * integerDistance (x + 50 * w) ^ 2 +
      integerDistance (x + 100 * w) ^ 2 ≤ 5000 * w ^ 2 := by
  let z := round (x + 50 * w)
  have h₁ : integerDistance x ^ 2 ≤ (x - (z : ℝ)) ^ 2 := by
    simpa only [integerDistance, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (round_le x z) 2
  have h₂ : integerDistance (x + 100 * w) ^ 2 ≤ (x + 100 * w - (z : ℝ)) ^ 2 := by
    simpa only [integerDistance, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (round_le (x + 100 * w) z) 2
  have hm : integerDistance (x + 50 * w) ^ 2 = (x + 50 * w - (z : ℝ)) ^ 2 :=
    sq_abs _
  rw [hm]
  linarith

/-- As the distinguished coordinate goes round the circle, three samples
fifty steps apart are near an integer, a half-integer and an integer. -/
theorem distinguished (x w : ℝ) (hw : |w + 1 / 100| ≤ 1 / 1000000) :
    ∃ t : ℕ, t < 100 ∧
      integerDistance (x + t * w) ^ 2 -
        2 * integerDistance (x + (t + 50 : ℝ) * w) ^ 2 +
        integerDistance (x + (t + 100 : ℝ) * w) ^ 2 ≤ -(2 / 5) := by
  let t := ⌊100 * Int.fract x⌋₊
  have ht : (t : ℝ) ≤ 100 * Int.fract x :=
    Nat.floor_le (mul_nonneg (by norm_num) (Int.fract_nonneg _))
  have ht' : 100 * Int.fract x < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hl : (t : ℝ) < 100 := by linarith [Int.fract_lt_one x]
  refine ⟨t, by exact_mod_cast hl, ?_⟩
  have hw' := abs_le.mp hw
  have htw : |(t : ℝ) * (w + 1 / 100)| ≤ 100 / 1000000 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul hl.le hw (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have htw' := abs_le.mp htw
  have ha : |Int.fract x + t * w - 0| ≤ 1 / 50 := by
    apply abs_le.mpr
    constructor <;> linarith
  have hb : |Int.fract x + (t + 50 : ℝ) * w - (-(1 / 2))| ≤ 1 / 50 := by
    apply abs_le.mpr
    constructor <;> linarith
  have hc : |Int.fract x + (t + 100 : ℝ) * w - (-1)| ≤ 1 / 50 := by
    apply abs_le.mpr
    constructor <;> linarith
  have ha' := (squared_integerDistance_lipschitz _ _).trans ha
  have hb' := (squared_integerDistance_lipschitz _ _).trans hb
  have hc' := (squared_integerDistance_lipschitz _ _).trans hc
  have h0 : integerDistance 0 = 0 := by norm_num [integerDistance]
  have h1 : integerDistance (-1) = 0 := by norm_num [integerDistance]
  have hh : integerDistance (-(1 / 2)) = 1 / 2 := by
    norm_num [integerDistance, round_eq, show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num]
  rw [h0] at ha'
  rw [hh] at hb'
  rw [h1] at hc'
  have hshift (v : ℝ) : integerDistance (x + v) = integerDistance (Int.fract x + v) := by
    rw [show x + v = Int.fract x + v + (⌊x⌋ : ℝ) by linarith [Int.fract_add_floor x]]
    exact integerDistance_add_int _ _
  rw [hshift, hshift, hshift]
  linarith [(abs_le.mp ha').2, (abs_le.mp hb').1, (abs_le.mp hc').2]

/-- An upper bound for the contribution of all the small phases. -/
theorem small_curvature (x w : ℝ) (hw : |w| ≤ 1 / 1000000) :
    integerDistance x ^ 2 - 2 * integerDistance (x + 50 * w) ^ 2 +
      integerDistance (x + 100 * w) ^ 2 ≤ |w| := by
  apply (curvature x w).trans
  nlinarith [mul_le_mul_of_nonneg_right hw (abs_nonneg w), abs_nonneg w, sq_abs w]

theorem negative_second_difference {α : ℕ → ℝ} (hα : Summable α) {d : ℕ}
    (hd : d ∈ PhaseSet α) (a : ℕ) :
    ∃ t : ℕ, t < 100 ∧
      value α (a + t * d) - 2 * value α (a + (t + 50) * d) +
        value α (a + (t + 100) * d) ≤ -(1 / 3) := by
  obtain ⟨_, i, z, w, h, hi, hsmall, hsum⟩ := hd
  obtain ⟨t, ht, hbig⟩ := distinguished ((a : ℝ) * α i) (w i) hi
  refine ⟨t, ht, ?_⟩
  apply le_of_tendsto (((value_converges hα (a + t * d)).sub
    ((value_converges hα (a + (t + 50) * d)).const_mul (2 : ℝ))).add
      (value_converges hα (a + (t + 100) * d)))
  filter_upwards [eventually_gt_atTop i] with N hN
  have hin : i ∈ Finset.range N := Finset.mem_range.mpr hN
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  let f := fun j : ℕ =>
    integerDistance (((a + t * d : ℕ) : ℝ) * α j) ^ 2 -
    2 * integerDistance (((a + (t + 50) * d : ℕ) : ℝ) * α j) ^ 2 +
    integerDistance (((a + (t + 100) * d : ℕ) : ℝ) * α j) ^ 2
  change ∑ j ∈ Finset.range N, f j ≤ _
  have hf (j : ℕ) :
      f j = integerDistance ((a : ℝ) * α j + t * w j) ^ 2 -
        2 * integerDistance ((a : ℝ) * α j + (t + 50 : ℝ) * w j) ^ 2 +
        integerDistance ((a : ℝ) * α j + (t + 100 : ℝ) * w j) ^ 2 := by
    unfold f
    rw [phase_shift a d t _ _ _ (h j), phase_shift a d (t + 50) _ _ _ (h j),
      phase_shift a d (t + 100) _ _ _ (h j)]
    push_cast
    rfl
  have hrest : ∑ j ∈ (Finset.range N).erase i, f j ≤ 1 / 32 := by
    refine (Finset.sum_le_sum ?_).trans (hsum ((Finset.range N).erase i))
    intro j hj
    rw [hf j, add_mul (t : ℝ) 50, add_mul (t : ℝ) 100, ← add_assoc, ← add_assoc]
    exact small_curvature ((a : ℝ) * α j + t * w j) (w j) (hsmall _ (Finset.mem_erase.mp hj).1)
  rw [← Finset.add_sum_erase _ f hin, hf i]
  linarith

/-- No 200-term monochromatic progression has a difference in this phase set. -/
theorem blocks {α : ℕ → ℝ} (hα : Summable α) {d : ℕ}
    (hd : d ∈ PhaseSet α) (a : ℕ)
    (hc : ∀ j : ℕ, j < 200 → color α (a + j * d) = color α a) : False := by
  have heq (j : ℕ) (hj : j < 200) :
      ⌊10 * value α (a + j * d)⌋ = ⌊10 * value α a⌋ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      refine (equal_band hα hd _ ?_).trans (ih (by omega))
      rw [Nat.add_assoc, ← Nat.succ_mul, hc _ hj, hc _ (by omega)]
  have hband (j : ℕ) (hj : j < 200) :
      (⌊10 * value α a⌋ : ℝ) ≤ 10 * value α (a + j * d) ∧
      10 * value α (a + j * d) < (⌊10 * value α a⌋ : ℝ) + 1 := by
    rw [← heq j hj]
    exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  obtain ⟨t, ht, hneg⟩ := negative_second_difference hα hd a
  linarith [(hband t (by omega)).1, (hband (t + 50) (by omega)).2,
    (hband (t + 100) (by omega)).1]

theorem not_twoLarge {α : ℕ → ℝ} (hα : Summable α) : ¬ TwoLarge (PhaseSet α) := by
  intro h
  obtain ⟨a, d, _, _, hd, hc⟩ := h 200 (by decide) (color α)
  exact blocks hα hd a hc

/-- The exact input needed for the modulo-three construction of Corollary 4.5. -/
theorem seed (h : RecurrenceInput) : ∃ E : Set ℕ, NilBohrRecurrent E ∧ ¬ TwoLarge E := by
  obtain ⟨α, hα, hrec⟩ := h
  exact ⟨PhaseSet α, hrec, not_twoLarge hα⟩

end NilBohr.Alweiss
