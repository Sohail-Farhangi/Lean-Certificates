module

public import PMix.ConeVolume
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Small-ball bounds for cone volume

If the normalization of `y` is in the ball of radius `r` around `x`, approximate
the mass of `y` from below by a multiple `n r`. The normalized vector has sup
norm at most one, so `y` is within `2r` of `n r • x`. At most `1/r + 1` such
ambient balls suffice. The loss of one exponent is precisely the radial
direction removed by normalization. No hypothesis on the center is needed.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Metric
open scoped ENNReal

namespace PMix.SectionMap

variable {k : ℕ} {r : ℝ}

private theorem norm_normalize_le_one {y : Fin k → ℝ} (hy : y ∈ cone k) :
    ‖normalize y‖ ≤ 1 := by
  have hs := normalize_mem_simplex hy
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Real.norm_eq_abs, abs_of_nonneg (hs.1 i)]
  exact (Finset.single_le_sum (f := normalize y) (fun j _ ↦ hs.1 j)
    (Finset.mem_univ i)).trans_eq hs.2

/-- A radial grid covers the inverse image even if `x` is outside the simplex. -/
theorem normalize_ball_cover (x : Fin k → ℝ) (hr : 0 < r) :
    normalize ⁻¹' ball x r ∩ cone k ⊆
      ⋃ n ∈ Finset.range (⌊1 / r⌋₊ + 1), closedBall (((n : ℝ) * r) • x) (2 * r) := by
  rintro y ⟨hx, hy⟩
  let s := ∑ i, y i
  have hs : 0 < s := hy.2.1
  have hs₁ : s ≤ 1 := hy.2.2
  let n := ⌊s / r⌋₊
  let t : ℝ := n * r
  have hn : n < ⌊1 / r⌋₊ + 1 :=
    Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hs₁ hr.le))
  have ht : 0 ≤ t := mul_nonneg (Nat.cast_nonneg n) hr.le
  have hts : t ≤ s := (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg hs.le hr.le))
  have hgap : s - t ≤ r := by
    have h := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (s / r))
    change s < ((n : ℝ) + 1) * r at h
    unfold t
    linarith
  have he : s • normalize y = y := smul_inv_smul₀ hs.ne' y
  refine mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hn, mem_closedBall.mpr ?_⟩
  change dist y (t • x) ≤ 2 * r
  rw [two_mul]
  refine (dist_triangle _ (t • normalize y) _).trans (add_le_add ?_ ?_)
  · calc
      dist y (t • normalize y) = dist (s • normalize y) (t • normalize y) :=
        congrArg (fun z ↦ dist z (t • normalize y)) he.symm
      _ = (s-t) * ‖normalize y‖ := by
        rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr hts)]
      _ ≤ r := (mul_le_of_le_one_right (sub_nonneg.mpr hts)
        (norm_normalize_le_one hy)).trans hgap
  · rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht,
      ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg (hts.trans hs₁)).trans (mem_ball.mp hx).le

private theorem grid_cost (hk : 1 ≤ k) (hr : 0 < r) (hr₁ : r < 1) :
    ((⌊1 / r⌋₊ + 1 : ℕ) : ℝ) * (2 * (2 * r)) ^ k ≤
      (2 * 4 ^ k) * r ^ (k-1) := by
  have hN : ((⌊1 / r⌋₊ + 1 : ℕ) : ℝ) * r ≤ 2 := by
    have h := (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg zero_le_one hr.le))
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  rw [show 2 * (2 * r) = 4 * r by ring, mul_pow]
  have hpow : r ^ k = r ^ (k-1) * r := by rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [hpow]
  calc
    _ = (((⌊1 / r⌋₊ + 1 : ℕ) : ℝ) * r) * (4 ^ k * r ^ (k-1)) := by ring
    _ ≤ 2 * (4 ^ k * r ^ (k-1)) := mul_le_mul_of_nonneg_right hN (by positivity)
    _ = _ := by ring

/-- The ambient sup metric on `Fin k → ℝ` gives the expected exponent
`k - 1` for the angular measure. -/
theorem coneVolume_ball_le (hk : 1 ≤ k) (x : Fin k → ℝ) (r : ℝ)
    (hr : 0 < r) (hr₁ : r < 1) :
    coneVolume k (ball x r) ≤ ENNReal.ofReal ((2 * 4 ^ k) * r ^ (k-1)) := by
  rw [coneVolume_apply measurableSet_ball]
  refine (measure_mono (normalize_ball_cover x hr)).trans
    ((measure_biUnion_finset_le _ _).trans ?_)
  simp only [Real.volume_pi_closedBall _ (mul_pos (by norm_num : (0 : ℝ) < 2) hr).le,
    Fintype.card_fin, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (grid_cost hk hr hr₁)

/-- The real-exponent form used in the coding data. -/
theorem coneVolume_hvol (hk : 1 ≤ k) (x : Fin k → ℝ) (r : ℝ)
    (hr : 0 < r) (hr₁ : r < 1) :
    coneVolume k (ball x r) ≤ ENNReal.ofReal ((2 * 4 ^ k) * r ^ ((k : ℝ) - 1)) := by
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hk, Real.rpow_natCast]
  exact coneVolume_ball_le hk x r hr hr₁

/-- Rescaling by a positive real constant gives the same exponent.
In particular one may divide by the volume of the initial section. -/
theorem coneVolume_smul_hvol (hk : 1 ≤ k) {c : ℝ} (hc : 0 ≤ c)
    (x : Fin k → ℝ) (r : ℝ) (hr : 0 < r) (hr₁ : r < 1) :
    (ENNReal.ofReal c • coneVolume k) (ball x r) ≤
      ENNReal.ofReal ((c * (2 * 4 ^ k)) * r ^ ((k : ℝ) - 1)) := by
  rw [Measure.smul_apply, smul_eq_mul, mul_assoc c, ENNReal.ofReal_mul hc]
  exact mul_le_mul_right (coneVolume_hvol hk x r hr hr₁) _

/-- The normalized restriction to any positive-volume section has the
same local upper bound, scaled by the reciprocal section volume. -/
theorem coneVolume_cond_hvol (hk : 1 ≤ k) {s : Set (Fin k → ℝ)}
    (hs : coneVolume k s ≠ 0) (x : Fin k → ℝ) (r : ℝ) (hr : 0 < r) (hr₁ : r < 1) :
    ((coneVolume k s)⁻¹ • (coneVolume k).restrict s) (ball x r) ≤
      ENNReal.ofReal ((((coneVolume k).real s)⁻¹ * (2 * 4 ^ k)) * r ^ ((k : ℝ) - 1)) := by
  have h : ENNReal.ofReal (((coneVolume k).real s)⁻¹) = (coneVolume k s)⁻¹ := by
    rw [measureReal_def, ← ENNReal.toReal_inv, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hs)]
  have he := coneVolume_smul_hvol hk (c := ((coneVolume k).real s)⁻¹)
    (inv_nonneg.mpr ENNReal.toReal_nonneg) x r hr hr₁
  rw [h, Measure.smul_apply, smul_eq_mul] at he
  rw [Measure.smul_apply, smul_eq_mul]
  exact (mul_le_mul_right (Measure.restrict_apply_le _ _) _).trans he

end PMix.SectionMap
