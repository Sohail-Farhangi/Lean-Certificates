module

public import NilBohr.Definitions
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Quantitative geometry of the torus shell energy

The elementary estimates here retain the dependence on the number of
frequencies. They are independent of the compactness arguments used for
general polynomial curves.
-/

@[expose] public section
noncomputable section

namespace NilBohr.QuantitativeBohr

open scoped BigOperators

theorem integerDistance_nonneg (x : ℝ) : 0 ≤ integerDistance x := abs_nonneg _

theorem integerDistance_le_half (x : ℝ) : integerDistance x ≤ 1 / 2 := abs_sub_round x

theorem integerDistance_le_abs (x : ℝ) : integerDistance x ≤ |x| := by
  simpa [integerDistance] using round_le x (0 : ℤ)

theorem integerDistance_add_int (x : ℝ) (z : ℤ) :
    integerDistance (x + z) = integerDistance x := by
  unfold integerDistance
  rw [round_add_intCast, Int.cast_add]
  congr 1
  ring

theorem integerDistance_triangle (x y : ℝ) :
    integerDistance x ≤ |x - y| + integerDistance y := by
  calc
    integerDistance x ≤ |x - (round y : ℝ)| := round_le x (round y)
    _ = |(x - y) + (y - (round y : ℝ))| := by congr 1; ring
    _ ≤ |x - y| + integerDistance y := abs_add_le _ _

theorem integerDistance_lipschitz (x y : ℝ) :
    |integerDistance x - integerDistance y| ≤ |x - y| := by
  have hxy := integerDistance_triangle x y
  have hyx := integerDistance_triangle y x
  rw [abs_sub_comm y x] at hyx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem squared_integerDistance_lipschitz (x y : ℝ) :
    |integerDistance x ^ 2 - integerDistance y ^ 2| ≤ |x - y| := by
  have hx0 := integerDistance_nonneg x
  have hy0 := integerDistance_nonneg y
  have hx := integerDistance_le_half x
  have hy := integerDistance_le_half y
  have heq : integerDistance x ^ 2 - integerDistance y ^ 2 =
      (integerDistance x - integerDistance y) * (integerDistance x + integerDistance y) := by ring
  rw [heq, abs_mul, abs_of_nonneg (add_nonneg hx0 hy0)]
  calc
    |integerDistance x - integerDistance y| * (integerDistance x + integerDistance y) ≤
        |x - y| * (integerDistance x + integerDistance y) :=
      mul_le_mul_of_nonneg_right (integerDistance_lipschitz x y) (add_nonneg hx0 hy0)
    _ ≤ |x - y| := mul_le_of_le_one_right (abs_nonneg _) (by linarith)

def energy {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i, integerDistance (x i) ^ 2

def speed {d : ℕ} (v : Fin d → ℝ) : ℝ := ∑ i, |v i|

def curveEnergy {d : ℕ} (x v : Fin d → ℝ) (t : ℝ) : ℝ :=
  energy (fun i => x i + t * v i)

theorem speed_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ speed v :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem abs_le_speed {d : ℕ} (v : Fin d → ℝ) (i : Fin d) : |v i| ≤ speed v :=
  Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)

theorem speed_sq_le {d : ℕ} (v : Fin d → ℝ) :
    speed v ^ 2 ≤ (d : ℝ) * ∑ i, v i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ => (1 : ℝ)) (fun i => |v i|)
  simpa [speed, sq_abs] using h

theorem energy_add_int {d : ℕ} (x : Fin d → ℝ) (z : Fin d → ℤ) :
    energy (fun i => x i + z i) = energy x := by
  simp only [energy, integerDistance_add_int]

theorem curveEnergy_lipschitz {d : ℕ} (x v : Fin d → ℝ) (s t : ℝ) :
    |curveEnergy x v t - curveEnergy x v s| ≤ |t - s| * speed v := by
  unfold curveEnergy energy speed
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i, (integerDistance (x i + t * v i) ^ 2 - integerDistance (x i + s * v i) ^ 2)| ≤
        ∑ i, |integerDistance (x i + t * v i) ^ 2 - integerDistance (x i + s * v i) ^ 2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |t - s| * |v i| := by
      apply Finset.sum_le_sum
      intro i hi
      have h := squared_integerDistance_lipschitz (x i + t * v i) (x i + s * v i)
      have heq : x i + t * v i - (x i + s * v i) = (t - s) * v i := by ring
      simpa only [heq, abs_mul] using h
    _ = |t - s| * ∑ i, |v i| := (Finset.mul_sum _ _ _).symm

theorem round_monotone_real : Monotone (round : ℝ → ℤ) := by
  intro x y hxy
  simp only [round_eq]
  exact Int.floor_mono (by linarith)

theorem round_difference_bound (x y : ℝ) :
    |(round y : ℝ) - (round x : ℝ)| ≤ |y - x| + 1 := by
  have hx := abs_sub_round x
  have hy := abs_sub_round y
  have hdecomp : (round y : ℝ) - (round x : ℝ) =
      ((round y : ℝ) - y) + (y - x) + (x - (round x : ℝ)) := by ring
  rw [hdecomp]
  calc
    |((round y : ℝ) - y) + (y - x) + (x - (round x : ℝ))| ≤
        |(round y : ℝ) - y| + |y - x| + |x - (round x : ℝ)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ |y - x| + 1 := by rw [abs_sub_comm (round y : ℝ) y]; linarith

/-- Rounding a real affine sequence has total variation at most its
Euclidean displacement plus one; the bound does not grow with the sample count. -/
theorem sum_round_increments_le (x u : ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N,
      |(round (x + (j + 1 : ℕ) * u) : ℝ) - (round (x + (j : ℝ) * u) : ℝ)|) ≤
      (N : ℝ) * |u| + 1 := by
  let f : ℕ → ℝ := fun j => (round (x + (j : ℝ) * u) : ℝ)
  have hend : |f N - f 0| ≤ (N : ℝ) * |u| + 1 := by
    have h := round_difference_bound x (x + (N : ℝ) * u)
    simpa [f, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] using h
  change (∑ j ∈ Finset.range N, |f (j + 1) - f j|) ≤ _
  by_cases hu : 0 ≤ u
  · have hf : Monotone f := by
      intro a b hab
      apply Int.cast_le.mpr
      apply round_monotone_real
      have hmul := mul_le_mul_of_nonneg_right
        (show (a : ℝ) ≤ b by exact_mod_cast hab) hu
      linarith
    have hsum : (∑ j ∈ Finset.range N, |f (j + 1) - f j|) = f N - f 0 := by
      simp_rw [abs_of_nonneg (sub_nonneg.mpr (hf (Nat.le_succ _)))]
      exact Finset.sum_range_sub f N
    rw [hsum]
    exact (le_abs_self _).trans hend
  · have hf : Antitone f := by
      intro a b hab
      apply Int.cast_le.mpr
      apply round_monotone_real
      have hmul := mul_le_mul_of_nonpos_right
        (show (a : ℝ) ≤ b by exact_mod_cast hab) (le_of_not_ge hu)
      linarith
    have hsum : (∑ j ∈ Finset.range N, |f (j + 1) - f j|) = -(f N - f 0) := by
      simp_rw [abs_of_nonpos (sub_nonpos.mpr (hf (Nat.le_succ _)))]
      rw [Finset.sum_neg_distrib, Finset.sum_range_sub]
    rw [hsum]
    exact (neg_le_abs _).trans hend

/-- If the number of mesh cells exceeds the total possible rounded-coordinate
variation, one cell has identical rounded coordinates at both endpoints. -/
theorem exists_constant_round_cell {d : ℕ} (x v : Fin d → ℝ)
    (N : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hcount : (N : ℝ) * δ * speed v + d < N) :
    ∃ j : ℕ, j < N ∧ ∀ i,
      round (x i + ((j + 1 : ℕ) : ℝ) * δ * v i) =
        round (x i + (j : ℝ) * δ * v i) := by
  classical
  let jump : ℕ → Fin d → ℝ := fun j i =>
    |(round (x i + ((j + 1 : ℕ) : ℝ) * δ * v i) : ℝ) -
      (round (x i + (j : ℝ) * δ * v i) : ℝ)|
  have htotal : (∑ j ∈ Finset.range N, ∑ i, jump j i) ≤
      (N : ℝ) * δ * speed v + d := by
    rw [Finset.sum_comm]
    calc
      (∑ i, ∑ j ∈ Finset.range N, jump j i) ≤
          ∑ i : Fin d, ((N : ℝ) * |δ * v i| + 1) := by
        apply Finset.sum_le_sum
        intro i hi
        simpa only [jump, mul_assoc] using sum_round_increments_le (x i) (δ * v i) N
      _ = (N : ℝ) * δ * speed v + d := by
        simp_rw [abs_mul, abs_of_nonneg hδ]
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [← Finset.mul_sum]
        simp only [speed, Finset.mul_sum, mul_assoc]
  by_contra! h
  have hlower : (N : ℝ) ≤ ∑ j ∈ Finset.range N, ∑ i, jump j i := by
    calc
      (N : ℝ) = ∑ _j ∈ Finset.range N, (1 : ℝ) := by simp
      _ ≤ ∑ j ∈ Finset.range N, ∑ i, jump j i := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨i, hi⟩ := h j (Finset.mem_range.mp hj)
        have hone : (1 : ℝ) ≤ jump j i := by
          have hne : round (x i + ((j + 1 : ℕ) : ℝ) * δ * v i) -
              round (x i + (j : ℝ) * δ * v i) ≠ 0 := sub_ne_zero.mpr hi
          have hpos := abs_pos.mpr hne
          have hz : (1 : ℤ) ≤ |round (x i + ((j + 1 : ℕ) : ℝ) * δ * v i) -
              round (x i + (j : ℝ) * δ * v i)| := by omega
          dsimp [jump]
          exact_mod_cast hz
        exact hone.trans (Finset.single_le_sum (fun i _ => abs_nonneg _) (Finset.mem_univ i))
  linarith

/-- A nonstationary torus line has a boundary-free interval of duration
`1/(4*speed)` before time `2*d/speed`. -/
theorem exists_long_constant_round_cell {d : ℕ} (hd : 0 < d)
    (x v : Fin d → ℝ) (hv : 0 < speed v) :
    ∃ j : ℕ, j < 8 * d ∧ ∀ i,
      round (x i + ((j + 1 : ℕ) : ℝ) * (1 / (4 * speed v)) * v i) =
        round (x i + (j : ℝ) * (1 / (4 * speed v)) * v i) := by
  apply exists_constant_round_cell x v (8 * d) (1 / (4 * speed v)) (by positivity)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have heq : ((8 * d : ℕ) : ℝ) * (1 / (4 * speed v)) * speed v = 2 * d := by
    push_cast
    field_simp
    ring
  rw [heq]
  push_cast
  linarith

theorem round_affine_constant_between (x v s t : ℝ) (_hst : s ≤ t)
    (heq : round (x + t * v) = round (x + s * v))
    (u : ℝ) (hu : u ∈ Set.Icc s t) :
    round (x + u * v) = round (x + s * v) := by
  by_cases hv : 0 ≤ v
  · have hlo : round (x + s * v) ≤ round (x + u * v) := by
      apply round_monotone_real
      nlinarith [mul_le_mul_of_nonneg_right hu.1 hv]
    have hhi : round (x + u * v) ≤ round (x + t * v) := by
      apply round_monotone_real
      nlinarith [mul_le_mul_of_nonneg_right hu.2 hv]
    omega
  · have hlo : round (x + t * v) ≤ round (x + u * v) := by
      apply round_monotone_real
      nlinarith [mul_le_mul_of_nonpos_right hu.2 (le_of_not_ge hv)]
    have hhi : round (x + u * v) ≤ round (x + s * v) := by
      apply round_monotone_real
      nlinarith [mul_le_mul_of_nonpos_right hu.1 (le_of_not_ge hv)]
    omega

/-- On a boundary-free cell the torus energy has exactly the Euclidean
quadratic second difference. -/
theorem curveEnergy_second_difference {d : ℕ} (x v : Fin d → ℝ)
    (s t : ℝ) (hst : s ≤ t)
    (heq : ∀ i, round (x i + t * v i) = round (x i + s * v i)) :
    curveEnergy x v s + curveEnergy x v t - 2 * curveEnergy x v ((s + t) / 2) =
      (t - s) ^ 2 / 2 * ∑ i, v i ^ 2 := by
  unfold curveEnergy energy integerDistance
  simp only [sq_abs]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hm := round_affine_constant_between (x i) (v i) s t hst (heq i)
    ((s + t) / 2) (by constructor <;> linarith)
  rw [heq i, hm]
  ring

/-- An explicit torus-line oscillation bound: a nonstationary line cannot
remain within `1/(256*d)` of a single energy level throughout time
`[0, 2*d/speed]`. This is the quantitative geometric step in Section 2. -/
theorem not_confined_curveEnergy {d : ℕ} (hd : 0 < d)
    (x v : Fin d → ℝ) (hv : 0 < speed v) (A : ℝ) :
    ¬ (∀ t ∈ Set.Icc (0 : ℝ) (2 * d / speed v),
      |curveEnergy x v t - A| ≤ 1 / (256 * d)) := by
  intro hconf
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let δ : ℝ := 1 / (4 * speed v)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨j, hj, hjround⟩ := exists_long_constant_round_cell hd x v hv
  let s : ℝ := (j : ℝ) * δ
  let t : ℝ := ((j + 1 : ℕ) : ℝ) * δ
  have hst : s ≤ t := by dsimp [s, t]; push_cast; nlinarith
  have hs0 : 0 ≤ s := mul_nonneg (Nat.cast_nonneg j) hδ.le
  have ht0 : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) hδ.le
  have htT : t ≤ 2 * d / speed v := by
    calc
      t ≤ ((8 * d : ℕ) : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show j + 1 ≤ 8 * d by omega)) hδ.le
      _ = 2 * d / speed v := by dsimp [δ]; push_cast; ring
  have hsT : s ≤ 2 * d / speed v := hst.trans htT
  have hm0 : 0 ≤ (s + t) / 2 := by positivity
  have hmT : (s + t) / 2 ≤ 2 * d / speed v := by linarith
  have hs := abs_le.mp (hconf s ⟨hs0, hsT⟩)
  have ht := abs_le.mp (hconf t ⟨ht0, htT⟩)
  have hm := abs_le.mp (hconf ((s + t) / 2) ⟨hm0, hmT⟩)
  have hdiff : t - s = δ := by dsimp [t, s]; push_cast; ring
  have heq := curveEnergy_second_difference x v s t hst hjround
  rw [hdiff] at heq
  have hupper : δ ^ 2 / 2 * (∑ i, v i ^ 2) ≤ 4 * (1 / (256 * d)) := by linarith
  have hcs := speed_sq_le v
  have hform : δ ^ 2 / 2 * (∑ i, v i ^ 2) = (∑ i, v i ^ 2) / (32 * speed v ^ 2) := by
    dsimp [δ]
    field_simp
    ring
  have hlower : 1 / (32 * d) ≤ δ ^ 2 / 2 * (∑ i, v i ^ 2) := by
    rw [hform]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  have hstrict : 4 * (1 / (256 * (d : ℝ))) < 1 / (32 * d) := by
    calc
      4 * (1 / (256 * (d : ℝ))) = (1 / 64 : ℝ) / d := by ring
      _ < (1 / 32 : ℝ) / d := div_lt_div_of_pos_right (by norm_num) hdR
      _ = 1 / (32 * d) := by ring
  linarith

end NilBohr.QuantitativeBohr
