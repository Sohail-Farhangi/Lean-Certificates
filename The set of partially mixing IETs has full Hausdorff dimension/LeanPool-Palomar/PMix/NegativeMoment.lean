module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Uniform negative moments from positive logarithmic drift (§5)

An observation can be an entire block. If its logarithmic increment has
mean at least `a > 0` and absolute value at most `B`, the same exponent
works at every initial state. The quadratic remainder in the exponential
costs at most half of the first order gain. Iteration on the positive
operator then gives the factor one half in the negative-moment estimate.
-/

@[expose] public section
noncomputable section

open MeasureTheory Finset

namespace PMix.NegativeMoment

variable {a B θ x : ℝ}

/-- A fixed choice that works even when no separate positive lower bound
on `B` has been specified. -/
def cutoff (a B : ℝ) : ℝ := a / (2 * (1 + a^2 + B^2))

def factor (a θ : ℝ) : ℝ := 1 - θ * a / 2

theorem cutoff_pos (ha : 0 < a) (B : ℝ) : 0 < cutoff a B := by
  unfold cutoff
  positivity

private theorem small_mul (hs : θ ≤ cutoff a B) (hx : 0 ≤ x)
    (hax : a * x ≤ 2 * (1 + a^2 + B^2)) : θ * x ≤ 1 := by
  refine (mul_le_mul_of_nonneg_right hs hx).trans ?_
  unfold cutoff
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
  exact hax

theorem factor_bounds (ha : 0 < a) (hθ : 0 < θ) (hs : θ ≤ cutoff a B) :
    1 / 2 ≤ factor a θ ∧ factor a θ < 1 := by
  have hh := small_mul hs ha.le (by nlinarith [sq_nonneg a, sq_nonneg B])
  unfold factor
  constructor
  · linarith
  · exact sub_lt_self _ (half_pos (mul_pos hθ ha))

theorem abs_scaled_le_one (hθ : 0 ≤ θ) (hs : θ ≤ cutoff a B) (hx : |x| ≤ B) :
    |-θ * x| ≤ 1 := by
  rw [abs_mul, abs_neg, abs_of_nonneg hθ]
  refine (mul_le_mul_of_nonneg_left hx hθ).trans ?_
  exact small_mul hs ((abs_nonneg x).trans hx)
    (by nlinarith [sq_nonneg (a-B), sq_nonneg a, sq_nonneg B])

/-- Pointwise upper Taylor envelope. Keeping it affine in `x` lets us
integrate first, without a Jensen inequality in the wrong direction. -/
theorem taylor (hθ : 0 ≤ θ) (hs : θ ≤ cutoff a B) (hx : |x| ≤ B) :
    Real.exp (-θ * x) ≤ 1 + θ * a / 2 - θ * x := by
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (abs_scaled_le_one hθ hs hx))).2
  have hsq : (-θ * x)^2 ≤ (θ * B)^2 := by
    rw [← sq_abs (-θ * x), abs_mul, abs_neg, abs_of_nonneg hθ]
    exact pow_le_pow_left₀ (mul_nonneg hθ (abs_nonneg x))
      (mul_le_mul_of_nonneg_left hx hθ) 2
  have hh := (le_div_iff₀ (by positivity : 0 < 2 * (1 + a^2 + B^2))).mp hs
  have hb : θ * B^2 ≤ a / 2 := by
    linarith only [hh, hθ, mul_nonneg hθ (sq_nonneg a)]
  linarith only [he, hsq, mul_le_mul_of_nonneg_left hb hθ]

/-- A finite law, possibly with zero weights, with a uniform logarithmic
drift lower bound. -/
theorem finite_bound {I : Type*} (s : Finset I) (p g : I → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (ht : ∑ i ∈ s, p i = 1)
    (hb : ∀ i ∈ s, |g i| ≤ B) (hm : a ≤ ∑ i ∈ s, p i * g i)
    (hθ : 0 ≤ θ) (hs : θ ≤ cutoff a B) :
    ∑ i ∈ s, p i * Real.exp (-θ * g i) ≤ factor a θ := by
  calc
    _ ≤ ∑ i ∈ s, p i * (1 + θ * a / 2 - θ * g i) :=
      sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (taylor hθ hs (hb i hi)) (hp i hi)
    _ = 1 + θ * a / 2 - θ * ∑ i ∈ s, p i * g i := by
      simp only [mul_sub, mul_left_comm (p _) θ, sum_sub_distrib, ← sum_mul,
        ← mul_sum, ht, one_mul]
    _ ≤ factor a θ := by unfold factor; linarith only [mul_le_mul_of_nonneg_left hm hθ]

/-- The estimate also holds for a general probability distribution, with
the bound on the observation required only almost everywhere. -/
theorem integral_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ}
    (hg : AEStronglyMeasurable g μ) (hb : ∀ᵐ i ∂μ, |g i| ≤ B)
    (hm : a ≤ ∫ i, g i ∂μ) (hθ : 0 ≤ θ) (hs : θ ≤ cutoff a B) :
    (∫ i, Real.exp (-θ * g i) ∂μ) ≤ factor a θ := by
  have hi : Integrable g μ := Integrable.of_bound hg B (by simpa only [Real.norm_eq_abs] using hb)
  have he : Integrable (fun i ↦ Real.exp (-θ * g i)) μ := by
    refine Integrable.of_bound
      (Real.continuous_exp.comp_aestronglyMeasurable (hi.const_mul (-θ)).aestronglyMeasurable)
      (Real.exp 1) ?_
    filter_upwards [hb] with i hbi
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_scaled_le_one hθ hs hbi))
  have hm' : (∫ i, Real.exp (-θ * g i) ∂μ) ≤
      ∫ i, 1 + θ * a / 2 - θ * g i ∂μ :=
    integral_mono_ae he ((integrable_const _).sub (hi.const_mul θ))
      (hb.mono fun _ hbi ↦ taylor hθ hs hbi)
  rw [integral_sub (integrable_const _) (hi.const_mul θ), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hm'
  unfold factor
  linarith only [hm', mul_le_mul_of_nonneg_left hm hθ]

/-- An explicit repetition count, independent of the initial state. -/
def repeats (a θ : ℝ) : ℕ := ⌊1 / (θ * a / 2)⌋₊ + 1

theorem repeats_pos (a θ : ℝ) : 0 < repeats a θ := Nat.succ_pos _

theorem factor_pow_le_half (ha : 0 < a) (hθ : 0 < θ) (hs : θ ≤ cutoff a B) :
    factor a θ ^ repeats a θ ≤ 1 / 2 := by
  let c := θ * a / 2
  let n := repeats a θ
  have hc : 0 < c := half_pos (mul_pos hθ ha)
  have hq : 0 ≤ factor a θ := (by norm_num : (0:ℝ) ≤ 1 / 2).trans (factor_bounds ha hθ hs).1
  have hn : 1 < (n : ℝ) * c := by
    apply (div_lt_iff₀ hc).mp
    exact Nat.lt_succ_floor (1 / c)
  have hh : 2 ≤ (1+c)^n :=
    (show 2 ≤ 1 + (n : ℝ) * c by linarith only [hn]).trans
      (one_add_mul_le_pow (by linarith only [hc] : -2 ≤ c) n)
  have hp : (1+c)^n * factor a θ ^ n ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ (mul_nonneg (by positivity) hq)
    change (1+c)*(1-c) ≤ 1
    nlinarith only [sq_nonneg c]
  have he := (mul_le_mul_of_nonneg_right hh (pow_nonneg hq _)).trans hp
  change factor a θ ^ n ≤ 1 / 2
  linarith only [he]

section Operators

variable {I X : Type*} [Fintype I] {q : ℝ}

/-- A finite positive operator. The state space may be infinite; both
the weights and the successors can depend on the state. -/
def transfer (p : X → I → ℝ) (move : X → I → X) (f : X → ℝ) (x : X) : ℝ :=
  ∑ i, p x i * f (move x i)

theorem transfer_iterate_le {p : X → I → ℝ} {move : X → I → X} {f : X → ℝ}
    (hp : ∀ x i, 0 ≤ p x i) (hq : 0 ≤ q)
    (hstep : ∀ x, transfer p move f x ≤ q * f x) (n : ℕ) (x : X) :
    (transfer p move)^[n] f x ≤ q ^ n * f x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc
      _ ≤ ∑ i, p x i * (q ^ n * f (move x i)) :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ih _) (hp x i)
      _ = q ^ n * transfer p move f x := by
        rw [transfer, mul_sum]
        exact sum_congr rfl (fun i _ ↦ mul_left_comm _ _ _)
      _ ≤ q ^ n * (q * f x) :=
        mul_le_mul_of_nonneg_left (hstep x) (pow_nonneg hq _)
      _ = q ^ (n+1) * f x := by rw [pow_succ, mul_assoc]

theorem transfer_half {p : X → I → ℝ} {move : X → I → X} {f : X → ℝ}
    (hp : ∀ x i, 0 ≤ p x i) (hf : ∀ x, 0 ≤ f x)
    (ha : 0 < a) (hθ : 0 < θ) (hs : θ ≤ cutoff a B)
    (hstep : ∀ x, transfer p move f x ≤ factor a θ * f x) (x : X) :
    (transfer p move)^[repeats a θ] f x ≤ (1 / 2) * f x := by
  have hq : 0 ≤ factor a θ := (by norm_num : (0:ℝ) ≤ 1 / 2).trans (factor_bounds ha hθ hs).1
  exact (transfer_iterate_le hp hq hstep _ x).trans
    (mul_le_mul_of_nonneg_right (factor_pow_le_half ha hθ hs) (hf x))

/-- The exponentially tilted transfer operator sends the constant one
below one half after a uniform number of blocks. -/
theorem tilted_half (p g : X → I → ℝ) (move : X → I → X)
    (hp : ∀ x i, 0 ≤ p x i) (ht : ∀ x, ∑ i, p x i = 1)
    (hb : ∀ x i, |g x i| ≤ B) (hm : ∀ x, a ≤ ∑ i, p x i * g x i)
    (ha : 0 < a) (hθ : 0 < θ) (hs : θ ≤ cutoff a B) (x : X) :
    (transfer (fun y i ↦ p y i * Real.exp (-θ * g y i)) move)^[repeats a θ]
      (fun _ ↦ 1) x ≤ 1 / 2 := by
  let w (y : X) (i : I) := p y i * Real.exp (-θ * g y i)
  have hw (y i) : 0 ≤ w y i := mul_nonneg (hp y i) (Real.exp_pos _).le
  have hstep (y : X) : transfer w move (fun _ ↦ 1) y ≤ factor a θ * 1 := by
    simpa only [transfer, w, mul_one] using finite_bound univ (p y) (g y)
      (fun i _ ↦ hp y i) (ht y) (fun i _ ↦ hb y i) (hm y) hθ.le hs
  exact (transfer_half hw (fun _ ↦ zero_le_one) ha hθ hs hstep x).trans_eq (mul_one _)

/-- Direct form for a positive distance function: the increments are the
logarithmic distance differences over a block. After `repeats a θ` blocks,
the moment of the new distance is at most half that of the old distance. -/
theorem distance_half (p : X → I → ℝ) (move : X → I → X) (d : X → ℝ)
    (hp : ∀ x i, 0 ≤ p x i) (ht : ∀ x, ∑ i, p x i = 1) (hd : ∀ x, 0 < d x)
    (hb : ∀ x i, |Real.log (d (move x i)) - Real.log (d x)| ≤ B)
    (hm : ∀ x, a ≤ ∑ i, p x i * (Real.log (d (move x i)) - Real.log (d x)))
    (ha : 0 < a) (hθ : 0 < θ) (hs : θ ≤ cutoff a B) (x : X) :
    (transfer p move)^[repeats a θ] (fun z ↦ d z ^ (-θ)) x ≤ (1 / 2) * d x ^ (-θ) := by
  refine transfer_half hp (fun z ↦ (Real.rpow_pos_of_pos (hd z) _).le) ha hθ hs ?_ x
  intro y
  let g (i : I) := Real.log (d (move y i)) - Real.log (d y)
  have he (i : I) : d (move y i) ^ (-θ) = Real.exp (-θ * g i) * d y ^ (-θ) := by
    rw [Real.rpow_def_of_pos (hd _), Real.rpow_def_of_pos (hd _), ← Real.exp_add]
    unfold g
    congr 1
    ring
  have h := finite_bound univ (p y) g (fun i _ ↦ hp y i) (ht y)
    (fun i _ ↦ hb y i) (hm y) hθ.le hs
  unfold transfer
  simp only [he, ← mul_assoc, ← sum_mul]
  exact mul_le_mul_of_nonneg_right h (Real.rpow_pos_of_pos (hd _) _).le

end Operators

end PMix.NegativeMoment
