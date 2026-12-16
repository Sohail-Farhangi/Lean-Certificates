module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.ComputeDegree
public import Lean.Elab.Tactic.NormCast
public import Lean.Elab.Tactic.Omega

/-!
# Scalar finite differences for the nil-Bohr recurrence argument

This file formalizes scalar ingredients used in Section 3.4 and the polynomial-rounding
argument of Alweiss--Farhangi, arXiv:2610.16605v4. In particular, integrality is always
integrality of a real value, not integrality of all polynomial coefficients.
-/

@[expose] public section

namespace NilBohr

/-- A real number is integral if it is the image of an integer. -/
def IsIntegralReal (x : ℝ) : Prop := ∃ z : ℤ, (z : ℝ) = x

namespace IsIntegralReal

theorem zero : IsIntegralReal 0 := ⟨0, by norm_num⟩

theorem intCast (z : ℤ) : IsIntegralReal (z : ℝ) := ⟨z, rfl⟩

theorem add {x y : ℝ} (hx : IsIntegralReal x) (hy : IsIntegralReal y) :
    IsIntegralReal (x + y) := by
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  exact ⟨a + b, by push_cast; rfl⟩

theorem neg {x : ℝ} (hx : IsIntegralReal x) : IsIntegralReal (-x) := by
  rcases hx with ⟨a, rfl⟩
  exact ⟨-a, by push_cast; rfl⟩

theorem sub {x y : ℝ} (hx : IsIntegralReal x) (hy : IsIntegralReal y) :
    IsIntegralReal (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem mul {x y : ℝ} (hx : IsIntegralReal x) (hy : IsIntegralReal y) :
    IsIntegralReal (x * y) := by
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  exact ⟨a * b, by push_cast; rfl⟩

theorem zsmul {x : ℝ} (hx : IsIntegralReal x) (z : ℤ) :
    IsIntegralReal (z • x) := by
  simpa only [zsmul_eq_mul] using (intCast z).mul hx

theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, IsIntegralReal (f i)) : IsIntegralReal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- The elementary rigidity fact used in the rounding lemma. -/
theorem eq_zero_of_abs_lt_one {x : ℝ} (hx : IsIntegralReal x) (hsmall : |x| < 1) :
    x = 0 := by
  rcases hx with ⟨z, rfl⟩
  have hz : (-1 : ℝ) < (z : ℝ) ∧ (z : ℝ) < 1 := abs_lt.mp hsmall
  have hz' : (-1 : ℤ) < z ∧ z < 1 := by exact_mod_cast hz
  have : z = 0 := by omega
  simp [this]

end IsIntegralReal

/-- Integrality of the finitely many samples implies integrality of their finite difference. -/
theorem fwdDiff_iter_integral_of_samples (f : ℝ → ℝ) (h x : ℝ) (n : ℕ)
    (hf : ∀ i ≤ n, IsIntegralReal (f (x + i • h))) :
    IsIntegralReal (((fwdDiff h)^[n]) f x) := by
  rw [fwdDiff_iter_eq_sum_shift]
  apply IsIntegralReal.sum
  intro i hi
  exact (hf i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).zsmul _

/-- Explicit forward-difference recursion, with the shift outside the iterated operator. -/
theorem fwdDiff_iter_succ_apply (f : ℝ → ℝ) (h x : ℝ) (n : ℕ) :
    ((fwdDiff h)^[n + 1]) f x =
      ((fwdDiff h)^[n]) f (x + h) - ((fwdDiff h)^[n]) f x := by
  rw [Function.iterate_succ_apply']
  rfl

/-- A uniform sample bound gives the standard power-of-two bound for a finite difference. -/
theorem abs_fwdDiff_iter_le_of_samples (f : ℝ → ℝ) (h x B : ℝ) (n : ℕ)
    (hf : ∀ i ≤ n, |f (x + i • h)| ≤ B) :
    |((fwdDiff h)^[n]) f x| ≤ (2 : ℝ) ^ n * B := by
  induction n generalizing x with
  | zero => simpa using hf 0 (Nat.zero_le 0)
  | succ n ih =>
      rw [fwdDiff_iter_succ_apply]
      have hleft : |((fwdDiff h)^[n]) f (x + h)| ≤ (2 : ℝ) ^ n * B := by
        apply ih
        intro i hi
        have hs := hf (i + 1) (by omega)
        simpa only [add_nsmul, one_nsmul, add_assoc, add_left_comm, add_comm] using hs
      have hright : |((fwdDiff h)^[n]) f x| ≤ (2 : ℝ) ^ n * B :=
        ih x fun i hi => hf i (by omega)
      calc
        |((fwdDiff h)^[n]) f (x + h) - ((fwdDiff h)^[n]) f x| ≤
            |((fwdDiff h)^[n]) f (x + h)| + |((fwdDiff h)^[n]) f x| := abs_sub _ _
        _ ≤ 2 ^ n * B + 2 ^ n * B := add_le_add hleft hright
        _ = 2 ^ (n + 1) * B := by ring

/-- A positive-order finite difference is unchanged by subtracting a constant. -/
theorem fwdDiff_iter_sub_const (f : ℝ → ℝ) (h c : ℝ) (n : ℕ) (hn : 0 < n) :
    ((fwdDiff h)^[n]) (fun x => f x - c) = ((fwdDiff h)^[n]) f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
  congr 1
  funext x
  simp only [fwdDiff]
  ring

/-- Interval bounds give a power-of-two bound independently of the interval's location. -/
theorem abs_fwdDiff_iter_le_of_interval (f : ℝ → ℝ) (h x a ξ : ℝ) (n : ℕ)
    (hn : 0 < n) (hf : ∀ i ≤ n, f (x + i • h) ∈ Set.Icc a (a + ξ)) :
    |((fwdDiff h)^[n]) f x| ≤ (2 : ℝ) ^ n * ξ := by
  rw [← fwdDiff_iter_sub_const f h a n hn]
  apply abs_fwdDiff_iter_le_of_samples
  intro i hi
  obtain ⟨hlo, hhi⟩ := hf i hi
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

/-- An integral finite difference of samples in a sufficiently short interval vanishes. -/
theorem fwdDiff_iter_eq_zero_of_integral_of_interval (f : ℝ → ℝ)
    (h x a ξ : ℝ) (n : ℕ) (hn : 0 < n)
    (hint : IsIntegralReal (((fwdDiff h)^[n]) f x))
    (hf : ∀ i ≤ n, f (x + i • h) ∈ Set.Icc a (a + ξ))
    (hsmall : (2 : ℝ) ^ n * ξ < 1) :
    ((fwdDiff h)^[n]) f x = 0 := by
  apply hint.eq_zero_of_abs_lt_one
  exact lt_of_le_of_lt (abs_fwdDiff_iter_le_of_interval f h x a ξ n hn hf) hsmall

/-- A degree upper bound, including the zero polynomial, forces the next difference to vanish. -/
theorem polynomial_fwdDiff_iter_eq_zero (p : Polynomial ℝ) (d : ℕ)
    (hdeg : p.natDegree ≤ d) :
    ((fwdDiff (1 : ℝ))^[d + 1]) p.eval = 0 := by
  exact Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by omega)

/-- Iterated differences respect subtraction. -/
theorem fwdDiff_iter_sub (f g : ℝ → ℝ) (h : ℝ) (n : ℕ) :
    ((fwdDiff h)^[n]) (fun x => f x - g x) =
      fun x => ((fwdDiff h)^[n]) f x - ((fwdDiff h)^[n]) g x := by
  have heq : (fun x => f x - g x) = f + (-1 : ℝ) • g := by
    ext x
    simp [sub_eq_add_neg]
  rw [heq, fwdDiff_iter_add, fwdDiff_iter_const_smul]
  ext x
  simp [sub_eq_add_neg]

/-- The scalar rigidity step in Lemma 3.2: integral errors against a degree-`d`
polynomial make the next difference integral, and a short common interval makes it zero. -/
theorem polynomial_rounding_difference_eq_zero (p : Polynomial ℝ) (d : ℕ)
    (hdeg : p.natDegree ≤ d) (r : ℝ → ℝ) (x a ξ : ℝ)
    (herr : ∀ i ≤ d + 1, IsIntegralReal (r (x + i) - p.eval (x + i)))
    (hbox : ∀ i ≤ d + 1, r (x + i) ∈ Set.Icc a (a + ξ))
    (hsmall : (2 : ℝ) ^ (d + 1) * ξ < 1) :
    ((fwdDiff (1 : ℝ))^[d + 1]) r x = 0 := by
  have hint := fwdDiff_iter_integral_of_samples (fun y => r y - p.eval y) 1 x
    (d + 1) (by simpa using herr)
  rw [fwdDiff_iter_sub, polynomial_fwdDiff_iter_eq_zero p d hdeg] at hint
  simp only [Pi.zero_apply, sub_zero] at hint
  apply fwdDiff_iter_eq_zero_of_integral_of_interval r 1 x a ξ (d + 1)
    (by omega) hint
  · simpa using hbox
  · exact hsmall

/-- Integrality of the first degree-plus-one values forces factorial integrality of the
leading coefficient. This is equation (3.12), with the actual degree. -/
theorem factorial_mul_leadingCoeff_integral (p : Polynomial ℝ)
    (hp : ∀ i ≤ p.natDegree, IsIntegralReal (p.eval (i : ℝ))) :
    IsIntegralReal ((p.natDegree.factorial : ℝ) * p.leadingCoeff) := by
  have hint := fwdDiff_iter_integral_of_samples p.eval 1 0 p.natDegree (by
    intro i hi
    simpa using hp i hi)
  rw [Polynomial.fwdDiff_iter_degree_eq_factorial] at hint
  simpa [mul_comm] using hint

/-- The same factorial integrality statement for a prescribed degree upper bound. -/
theorem factorial_mul_coeff_integral (p : Polynomial ℝ) (d : ℕ)
    (hdeg : p.natDegree ≤ d)
    (hp : ∀ i ≤ d, IsIntegralReal (p.eval (i : ℝ))) :
    IsIntegralReal ((d.factorial : ℝ) * p.coeff d) := by
  rcases lt_or_eq_of_le hdeg with hlt | heq
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    exact IsIntegralReal.zero
  · subst d
    simpa only [Polynomial.coeff_natDegree] using factorial_mul_leadingCoeff_integral p hp

/-- An integral initial value and integral first differences propagate in both directions
along the integers. In particular, negative integer arguments are not omitted. -/
theorem integral_on_int_of_integral_fwdDiff (f : ℝ → ℝ)
    (hzero : IsIntegralReal (f 0))
    (hdiff : ∀ z : ℤ, IsIntegralReal (fwdDiff (1 : ℝ) f (z : ℝ))) :
    ∀ z : ℤ, IsIntegralReal (f (z : ℝ)) := by
  intro z
  refine Int.inductionOn' z 0 ?_ ?_ ?_
  · simpa using hzero
  · intro k _ hk
    have heq : f ((k + 1 : ℤ) : ℝ) = f (k : ℝ) + fwdDiff 1 f (k : ℝ) := by
      simp only [fwdDiff, Int.cast_add, Int.cast_one]
      ring
    rw [heq]
    exact hk.add (hdiff k)
  · intro k _ hk
    have heq : f ((k - 1 : ℤ) : ℝ) =
        f (k : ℝ) - fwdDiff 1 f ((k - 1 : ℤ) : ℝ) := by
      simp only [fwdDiff, Int.cast_sub, Int.cast_one, sub_add_cancel]
      ring
    rw [heq]
    exact hk.sub (hdiff (k - 1))

/-- Vanishing high differences and an integral initial block imply integrality on all
integers. This form does not assume that `f` itself is an ordinary polynomial. -/
theorem integral_on_int_of_vanishing_difference (f : ℝ → ℝ) (d : ℕ)
    (hvanish : ((fwdDiff (1 : ℝ))^[d + 1]) f = 0)
    (hsamples : ∀ i ≤ d, IsIntegralReal (f (i : ℝ))) :
    ∀ z : ℤ, IsIntegralReal (f (z : ℝ)) := by
  induction d generalizing f with
  | zero =>
      apply integral_on_int_of_integral_fwdDiff f (by simpa using hsamples 0 (by omega))
      intro z
      have hz := congrFun hvanish (z : ℝ)
      simp only [Nat.zero_add, Function.iterate_one, Pi.zero_apply] at hz
      rw [hz]
      exact IsIntegralReal.zero
  | succ d ih =>
      apply integral_on_int_of_integral_fwdDiff f (by simpa using hsamples 0 (by omega))
      apply ih (fwdDiff (1 : ℝ) f)
      · simpa only [Function.iterate_succ_apply] using hvanish
      · intro i hi
        have hnext := hsamples (i + 1) (by omega)
        have hcurrent := hsamples i (by omega)
        simpa only [fwdDiff, Nat.cast_add, Nat.cast_one] using hnext.sub hcurrent

/-- A real polynomial of degree at most `d` which is integral at `0,...,d` is integral
at every integer. This includes the negative integers and requires no assumption on
the integrality of its monomial coefficients. -/
theorem polynomial_integral_on_int_of_initial_samples (p : Polynomial ℝ) (d : ℕ)
    (hdeg : p.natDegree ≤ d)
    (hsamples : ∀ i ≤ d, IsIntegralReal (p.eval (i : ℝ))) :
    ∀ z : ℤ, IsIntegralReal (p.eval (z : ℝ)) := by
  exact integral_on_int_of_vanishing_difference p.eval d
    (polynomial_fwdDiff_iter_eq_zero p d hdeg) hsamples

/-- Separate the last sample in the finite-difference formula. Its coefficient is one. -/
theorem fwdDiff_iter_eq_partial_sum (f : ℝ → ℝ) (x : ℝ) (n : ℕ) :
    ((fwdDiff (1 : ℝ))^[n]) f x =
      (∑ i ∈ Finset.range n,
        ((-1 : ℤ) ^ (n - i) * n.choose i) • f (x + i)) + f (x + n) := by
  rw [fwdDiff_iter_eq_sum_shift, Finset.sum_range_succ]
  simp

/-- A finite sequence is determined by its first `d + 1` values and its vanishing
differences of order `d + 1`. This is the uniqueness step in finite interpolation. -/
theorem finite_sequence_zero_of_differences (f : ℝ → ℝ) (d M : ℕ)
    (hstart : ∀ i ≤ d, f (i : ℝ) = 0)
    (hdiff : ∀ i : ℕ, i + d + 1 < M →
      ((fwdDiff (1 : ℝ))^[d + 1]) f (i : ℝ) = 0) :
    ∀ i < M, f (i : ℝ) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hnd : n ≤ d
      · exact hstart n hnd
      · let b := n - (d + 1)
        have hbn : b + (d + 1) = n := by dsimp [b]; omega
        have hz := hdiff b (by omega)
        rw [fwdDiff_iter_eq_partial_sum] at hz
        have hsum : (∑ i ∈ Finset.range (d + 1),
            ((-1 : ℤ) ^ (d + 1 - i) * (d + 1).choose i) • f ((b : ℝ) + i)) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hin : b + i < n := by have := Finset.mem_range.mp hi; omega
          have hfi := ih (b + i) hin (by omega)
          rw [← Nat.cast_add, hfi, smul_zero]
        rw [hsum, zero_add, ← Nat.cast_add, hbn] at hz
        exact hz

/-- Two finite sequences with the same initial block and vanishing high differences agree. -/
theorem finite_sequences_eq_of_differences (f g : ℝ → ℝ) (d M : ℕ)
    (hstart : ∀ i ≤ d, f (i : ℝ) = g (i : ℝ))
    (hf : ∀ i : ℕ, i + d + 1 < M →
      ((fwdDiff (1 : ℝ))^[d + 1]) f (i : ℝ) = 0)
    (hg : ∀ i : ℕ, i + d + 1 < M →
      ((fwdDiff (1 : ℝ))^[d + 1]) g (i : ℝ) = 0) :
    ∀ i < M, f (i : ℝ) = g (i : ℝ) := by
  have hzero := finite_sequence_zero_of_differences (fun x => f x - g x) d M
    (by intro i hi; simp [hstart i hi]) (by
      intro i hi
      rw [fwdDiff_iter_sub]
      simp only [hf i hi, hg i hi, sub_self])
  intro i hi
  exact sub_eq_zero.mp (hzero i hi)

/-- A finite block with vanishing differences of order `d + 1` agrees with an ordinary
polynomial of degree at most `d`. -/
theorem finite_polynomial_interpolation (f : ℝ → ℝ) (d M : ℕ)
    (hdiff : ∀ i : ℕ, i + d + 1 < M →
      ((fwdDiff (1 : ℝ))^[d + 1]) f (i : ℝ) = 0) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ i < M, q.eval (i : ℝ) = f (i : ℝ) := by
  classical
  let q := Lagrange.interpolate (Finset.range (d + 1)) (fun i : ℕ => (i : ℝ))
    (fun i => f (i : ℝ))
  have hinj : Set.InjOn (fun i : ℕ => (i : ℝ)) (Finset.range (d + 1)) := by
    intro i _ j _ hij
    change (i : ℝ) = (j : ℝ) at hij
    exact_mod_cast hij
  have hdegree : q.degree ≤ (d : WithBot ℕ) := by
    simpa only [q, Finset.card_range, Nat.add_sub_cancel] using
      Lagrange.degree_interpolate_le (fun i : ℕ => f (i : ℝ)) hinj
  have hnat : q.natDegree ≤ d := Polynomial.natDegree_le_of_degree_le hdegree
  refine ⟨q, hnat, ?_⟩
  apply finite_sequences_eq_of_differences q.eval f d M
  · intro i hi
    exact Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_range.mpr (by omega))
  · intro i _
    have hz := congrFun (polynomial_fwdDiff_iter_eq_zero q d hnat) (i : ℝ)
    simpa using hz
  · exact hdiff

/-- The scalar polynomial-rounding construction: a short-interval representative sequence
modulo an ordinary polynomial has an ordinary polynomial lift, with globally integer-valued
correction and factorial-integral top coefficient. -/
theorem scalar_polynomial_rounding (p : Polynomial ℝ) (d M : ℕ)
    (hdeg : p.natDegree ≤ d) (hM : d < M) (r : ℝ → ℝ) (a ξ : ℝ)
    (herr : ∀ i < M, IsIntegralReal (r (i : ℝ) - p.eval (i : ℝ)))
    (hbox : ∀ i < M, r (i : ℝ) ∈ Set.Icc a (a + ξ))
    (hsmall : (2 : ℝ) ^ (d + 1) * ξ < 1) :
    ∃ q c : Polynomial ℝ,
      q.natDegree ≤ d ∧ c.natDegree ≤ d ∧ p + c = q ∧
      (∀ i < M, q.eval (i : ℝ) = r (i : ℝ)) ∧
      (∀ z : ℤ, IsIntegralReal (c.eval (z : ℝ))) ∧
      IsIntegralReal ((d.factorial : ℝ) * c.coeff d) := by
  have hdiff : ∀ i : ℕ, i + d + 1 < M →
      ((fwdDiff (1 : ℝ))^[d + 1]) r (i : ℝ) = 0 := by
    intro i hi
    apply polynomial_rounding_difference_eq_zero p d hdeg r (i : ℝ) a ξ
    · intro j hj
      simpa only [← Nat.cast_add] using herr (i + j) (by omega)
    · intro j hj
      simpa only [← Nat.cast_add] using hbox (i + j) (by omega)
    · exact hsmall
  obtain ⟨q, hq, hmatch⟩ := finite_polynomial_interpolation r d M hdiff
  let c := q - p
  have hc : c.natDegree ≤ d := (Polynomial.natDegree_sub_le _ _).trans (max_le hq hdeg)
  have hcinit : ∀ i ≤ d, IsIntegralReal (c.eval (i : ℝ)) := by
    intro i hi
    simpa only [c, Polynomial.eval_sub, hmatch i (by omega)] using herr i (by omega)
  refine ⟨q, c, hq, hc, ?_, hmatch,
    polynomial_integral_on_int_of_initial_samples c d hc hcinit,
    factorial_mul_coeff_integral c d hc hcinit⟩
  dsimp [c]
  ring

/-- Regression example for the distinction emphasized in Section 3.4:
`(t²-t)/2` is integer-valued at every integer, including negative integers. -/
theorem binomial_two_values_integral (z : ℤ) :
    IsIntegralReal (((z : ℝ) ^ 2 - (z : ℝ)) / 2) := by
  let p : Polynomial ℝ := (Polynomial.X ^ 2 - Polynomial.X) * Polynomial.C (1 / 2)
  have hp : p.natDegree ≤ 2 := by
    dsimp [p]
    compute_degree
  have hinit : ∀ i : ℕ, i ≤ 2 → IsIntegralReal (p.eval (i : ℝ)) := by
    intro i hi
    interval_cases i <;> norm_num [p, IsIntegralReal]
  have hz := polynomial_integral_on_int_of_initial_samples p 2 hp hinit z
  simpa [p, div_eq_mul_inv] using hz

/-- The leading coefficient in the preceding integer-valued example is not integral. -/
theorem half_not_integral : ¬ IsIntegralReal (1 / 2 : ℝ) := by
  intro h
  have hz := h.eq_zero_of_abs_lt_one (by norm_num)
  norm_num at hz

end NilBohr
