module

public import NilBohr.FiniteDifferences
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Polynomial interpolation estimates

Scalar interpolation estimates used in Lemma 3.6 of Alweiss--Farhangi,
arXiv:2610.16605v4. The top-coefficient estimate keeps the explicit constant
`2^w * w^w / w!` appearing in the paper.
-/

public section

namespace NilBohr

open Polynomial

/-- The order-`d` unit-step difference of a polynomial of degree at most `d`.
The statement includes polynomials whose actual degree is smaller than `d`. -/
theorem polynomial_fwdDiff_iter_eq_coeff (p : Polynomial ℝ) (d : ℕ)
    (hdeg : p.natDegree ≤ d) (x : ℝ) :
    ((fwdDiff (1 : ℝ))^[d]) p.eval x = (d.factorial : ℝ) * p.coeff d := by
  rcases lt_or_eq_of_le hdeg with hlt | heq
  · rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hlt,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    simp
  · subst d
    rw [Polynomial.fwdDiff_iter_degree_eq_factorial]
    simp [Polynomial.coeff_natDegree, mul_comm]

/-- Scaling the input does not increase a polynomial's degree. -/
theorem natDegree_comp_C_mul_X_le (p : Polynomial ℝ) (h : ℝ) :
    (p.comp (C h * X)).natDegree ≤ p.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp only [Polynomial.comp_C_mul_X_coeff,
    Polynomial.coeff_eq_zero_of_natDegree_lt hn, zero_mul]

/-- Arbitrary-step finite differences at zero extract the top coefficient. -/
theorem polynomial_fwdDiff_iter_eq_coeff_step (p : Polynomial ℝ) (d : ℕ)
    (hdeg : p.natDegree ≤ d) (h : ℝ) :
    ((fwdDiff h)^[d]) p.eval 0 = (d.factorial : ℝ) * h ^ d * p.coeff d := by
  let q : Polynomial ℝ := p.comp (C h * X)
  have hq : q.natDegree ≤ d := (natDegree_comp_C_mul_X_le p h).trans hdeg
  have hscale : ((fwdDiff h)^[d]) p.eval 0 =
      ((fwdDiff (1 : ℝ))^[d]) q.eval 0 := by
    rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
    apply Finset.sum_congr rfl
    intro i hi
    apply congrArg (fun y : ℝ => ((-1 : ℤ) ^ (d - i) * d.choose i) • y)
    simp only [zero_add, nsmul_eq_mul, mul_one, q, Polynomial.eval_comp,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [mul_comm h (i : ℝ)]
  rw [hscale, polynomial_fwdDiff_iter_eq_coeff q d hq 0]
  simp [q, Polynomial.comp_C_mul_X_coeff]
  ring

/-- The factorial-scaled top coefficient is bounded using `d+1` equally spaced samples. -/
theorem abs_coeff_mul_factorial_mul_pow_le_of_samples
    (p : Polynomial ℝ) (d : ℕ) (hdeg : p.natDegree ≤ d) (h B : ℝ)
    (hh : 0 ≤ h) (hsamples : ∀ i ≤ d, |p.eval (i * h)| ≤ B) :
    (d.factorial : ℝ) * h ^ d * |p.coeff d| ≤ 2 ^ d * B := by
  have hbound := abs_fwdDiff_iter_le_of_samples p.eval h 0 B d (by
    intro i hi
    simpa only [zero_add, nsmul_eq_mul] using hsamples i hi)
  rw [polynomial_fwdDiff_iter_eq_coeff_step p d hdeg h] at hbound
  simpa only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (d.factorial : ℝ) by positivity),
    abs_of_nonneg (pow_nonneg hh d)] using hbound

/-- Lemma 3.6(ii): an explicit bound for the top coefficient from a bound on
the real interval `[0,J]`. All degree, positivity and endpoint hypotheses
are explicit. -/
theorem abs_coeff_le_of_bounded_interval
    (p : Polynomial ℝ) (w : ℕ) (hdeg : p.natDegree ≤ w) (hw : 0 < w)
    (J B : ℝ) (hJ : 0 < J)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) J, |p.eval t| ≤ B) :
    |p.coeff w| ≤ ((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) *
      B / J ^ w := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hs : 0 < J / (w : ℝ) := div_pos hJ hwR
  have hfac : (0 : ℝ) < (w.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos w
  have hest := abs_coeff_mul_factorial_mul_pow_le_of_samples p w hdeg
    (J / (w : ℝ)) B hs.le (by
      intro i hi
      apply hbound
      constructor
      · positivity
      · have hiR : (i : ℝ) ≤ (w : ℝ) := by exact_mod_cast hi
        calc
          (i : ℝ) * (J / (w : ℝ)) ≤ (w : ℝ) * (J / (w : ℝ)) :=
            mul_le_mul_of_nonneg_right hiR hs.le
          _ = J := by field_simp [hwR.ne'])
  have hden : 0 < (w.factorial : ℝ) * (J / (w : ℝ)) ^ w :=
    mul_pos hfac (pow_pos hs w)
  have hquot : |p.coeff w| ≤ (2 : ℝ) ^ w * B /
      ((w.factorial : ℝ) * (J / (w : ℝ)) ^ w) := by
    apply (le_div_iff₀ hden).2
    nlinarith [hest]
  calc
    |p.coeff w| ≤ (2 : ℝ) ^ w * B /
        ((w.factorial : ℝ) * (J / (w : ℝ)) ^ w) := hquot
    _ = ((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) * B / J ^ w := by
      rw [div_pow]
      field_simp [hJ.ne', hwR.ne', hfac.ne']

/-- Lagrange interpolation at the fixed integer nodes `0,...,D`, evaluated at a real point. -/
theorem eval_eq_sum_lagrange_integer_nodes (p : Polynomial ℝ) (D : ℕ)
    (hdeg : p.natDegree ≤ D) (u : ℝ) :
    p.eval u = ∑ j ∈ Finset.range (D + 1), p.eval (j : ℝ) *
      (Lagrange.basis (Finset.range (D + 1)) (fun n : ℕ => (n : ℝ)) j).eval u := by
  have hinj : Set.InjOn (fun n : ℕ => (n : ℝ)) (↑(Finset.range (D + 1))) := by
    intro i hi j hj hij
    change (i : ℝ) = (j : ℝ) at hij
    exact_mod_cast hij
  have hd : p.degree < ((Finset.range (D + 1)).card : WithBot ℕ) := by
    simp only [Finset.card_range]
    exact p.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hdeg)
  have hp := Lagrange.eq_interpolate hinj hd
  have he := congrArg (fun q : Polynomial ℝ => q.eval u) hp
  simpa only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C] using he

/-- Fixed-node Lagrange interpolation bounds oscillation near zero uniformly over
all degree-`D` polynomials whose integer-node values are bounded by `1/2`. -/
theorem exists_near_zero_uniform_eval_sub_lt (D : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ δ > (0 : ℝ), ∀ (p : Polynomial ℝ), p.natDegree ≤ D →
      (∀ j ≤ D, |p.eval (j : ℝ)| ≤ 1 / 2) →
      ∀ u : ℝ, |u| < δ → |p.eval u - p.eval 0| < ρ := by
  let b : ℕ → Polynomial ℝ :=
    fun j => Lagrange.basis (Finset.range (D + 1)) (fun n : ℕ => (n : ℝ)) j
  let S : ℝ → ℝ := fun u => ∑ j ∈ Finset.range (D + 1), |(b j).eval u - (b j).eval 0|
  have hc : Continuous S := by
    apply continuous_finsetSum
    intro j hj
    exact ((b j).continuous.sub continuous_const).abs
  have hc0 : ContinuousAt S 0 := hc.continuousAt
  have hS0 : S 0 = 0 := by simp [S]
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hc0 (2 * ρ) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro p hdeg hnode u hu
  have hSu : S u < 2 * ρ := by
    have hh := hnear (by simpa [Real.dist_eq] using hu)
    rw [Real.dist_eq, hS0, sub_zero] at hh
    exact (le_abs_self (S u)).trans_lt hh
  have heq : p.eval u - p.eval 0 =
      ∑ j ∈ Finset.range (D + 1), p.eval (j : ℝ) * ((b j).eval u - (b j).eval 0) := by
    rw [eval_eq_sum_lagrange_integer_nodes p D hdeg u,
      eval_eq_sum_lagrange_integer_nodes p D hdeg 0, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [b]
    ring
  have hsum : |p.eval u - p.eval 0| ≤ (1 / 2 : ℝ) * S u := by
    rw [heq]
    calc
      |∑ j ∈ Finset.range (D + 1), p.eval (j : ℝ) * ((b j).eval u - (b j).eval 0)| ≤
          ∑ j ∈ Finset.range (D + 1), |p.eval (j : ℝ) * ((b j).eval u - (b j).eval 0)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (D + 1), (1 / 2 : ℝ) * |(b j).eval u - (b j).eval 0| := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hnode j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
          (abs_nonneg _)
      _ = (1 / 2 : ℝ) * S u := by rw [Finset.mul_sum]
  linarith

/-- Lemma 3.6(i): bounded consecutive integer samples force uniformly small
displacement on any prescribed initial real interval. The sample count depends
only on the degree bound, the interval and the requested displacement. -/
theorem exists_samples_force_initial_flatness (D : ℕ) (T ρ : ℝ) (hρ : 0 < ρ) :
    ∃ M : ℕ, D + 2 ≤ M ∧ ∀ p : Polynomial ℝ, p.natDegree ≤ D →
      (∀ n : ℕ, n < M → |p.eval (n : ℝ)| ≤ 1 / 2) →
      ∀ t ∈ Set.Icc (0 : ℝ) T, |p.eval t - p.eval 0| < ρ := by
  obtain ⟨δ, hδ, hflat⟩ := exists_near_zero_uniform_eval_sub_lt D ρ hρ
  obtain ⟨H, hH⟩ := exists_nat_gt (max 1 (T / δ))
  have hHone : (1 : ℝ) < H := lt_of_le_of_lt (le_max_left _ _) hH
  have hHpos : (0 : ℝ) < H := lt_trans zero_lt_one hHone
  have hscale : T < (H : ℝ) * δ := by
    exact (div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_max_right _ _) hH)
  refine ⟨max (D + 2) (D * H + 1), le_max_left _ _, ?_⟩
  intro p hdeg hnode t ht
  let q : Polynomial ℝ := p.comp (C (H : ℝ) * X)
  have hq : q.natDegree ≤ D := (natDegree_comp_C_mul_X_le p (H : ℝ)).trans hdeg
  have hqnode : ∀ j ≤ D, |q.eval (j : ℝ)| ≤ 1 / 2 := by
    intro j hj
    have hjH : j * H < max (D + 2) (D * H + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.mul_le_mul_right H hj)) (le_max_right _ _)
    simpa [q, Polynomial.eval_comp, Nat.cast_mul, mul_comm] using hnode (j * H) hjH
  have hu : |t / (H : ℝ)| < δ := by
    rw [abs_of_nonneg (div_nonneg ht.1 hHpos.le)]
    apply (div_lt_iff₀ hHpos).mpr
    nlinarith [ht.2, hscale]
  have hf := hflat q hq hqnode (t / (H : ℝ)) hu
  simpa [q, Polynomial.eval_comp, hHpos.ne', mul_div_cancel₀] using hf

/-- A bound on the unit interval bounds every polynomial coefficient by one
constant depending only on the degree bound. This is the coefficient-boundedness
ingredient in the compactness argument preceding Lemma 3.5. -/
theorem exists_uniform_coeff_bound_on_unit_interval (D : ℕ) :
    ∃ C > (0 : ℝ), ∀ (p : Polynomial ℝ), p.natDegree ≤ D →
      ∀ B : ℝ, (∀ t ∈ Set.Icc (0 : ℝ) 1, |p.eval t| ≤ B) →
      ∀ j : ℕ, |p.coeff j| ≤ C * B := by
  let nodes : ℕ → ℝ := fun i => (i : ℝ) / (D + 1 : ℕ)
  let b : ℕ → Polynomial ℝ := Lagrange.basis (Finset.range (D + 1)) nodes
  let c : ℕ → ℝ := fun j => ∑ i ∈ Finset.range (D + 1), |(b i).coeff j|
  let C : ℝ := 1 + ∑ j ∈ Finset.range (D + 1), c j
  have hc : ∀ j, 0 ≤ c j := by
    intro j
    exact Finset.sum_nonneg fun i hi => abs_nonneg _
  have hC : 0 < C := by
    have hs : 0 ≤ ∑ j ∈ Finset.range (D + 1), c j := Finset.sum_nonneg fun j hj => hc j
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro p hdeg B hbound j
  have hB : 0 ≤ B := (abs_nonneg (p.eval 0)).trans (hbound 0 (by simp))
  by_cases hj : j ≤ D
  · have hD : (0 : ℝ) < (D + 1 : ℕ) := by positivity
    have hinj : Set.InjOn nodes (↑(Finset.range (D + 1))) := by
      intro i hi k hk hik
      dsimp [nodes] at hik
      have heq : (i : ℝ) = (k : ℝ) := (div_left_inj' hD.ne').mp hik
      exact_mod_cast heq
    have hd : p.degree < ((Finset.range (D + 1)).card : WithBot ℕ) := by
      simp only [Finset.card_range]
      exact p.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hdeg)
    have hpoly := Lagrange.eq_interpolate hinj hd
    have hcoeff : p.coeff j = ∑ i ∈ Finset.range (D + 1), p.eval (nodes i) * (b i).coeff j := by
      have he := congrArg (fun q : Polynomial ℝ => q.coeff j) hpoly
      simpa only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul] using he
    have hnode : ∀ i ∈ Finset.range (D + 1), |p.eval (nodes i)| ≤ B := by
      intro i hi
      apply hbound
      have hiR : (i : ℝ) ≤ (D + 1 : ℕ) := by exact_mod_cast (Nat.le_of_lt (Finset.mem_range.mp hi))
      dsimp [nodes]
      constructor
      · positivity
      · exact (div_le_one hD).mpr hiR
    have hsmall : |p.coeff j| ≤ B * c j := by
      rw [hcoeff]
      calc
        |∑ i ∈ Finset.range (D + 1), p.eval (nodes i) * (b i).coeff j| ≤
            ∑ i ∈ Finset.range (D + 1), |p.eval (nodes i) * (b i).coeff j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (D + 1), B * |(b i).coeff j| := by
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hnode i hi) (abs_nonneg _)
        _ = B * c j := by rw [Finset.mul_sum]
    have hjmem : j ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have hcC : c j ≤ C := by
      have hs := Finset.single_le_sum (fun k hk => hc k) hjmem
      dsimp [C]
      linarith
    exact hsmall.trans (by nlinarith)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (Nat.lt_of_not_ge hj)),
      abs_zero]
    exact mul_nonneg hC.le hB

end NilBohr
