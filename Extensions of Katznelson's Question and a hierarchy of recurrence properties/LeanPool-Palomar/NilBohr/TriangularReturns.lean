module

public import NilBohr.ArithmeticFilter
public import NilBohr.SizeFunction
public import NilBohr.WeightedInverse
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Polynomial returns on the unitriangular quotient

Right multiplication by a matrix of integer corrections reduces an arbitrary
polynomial unitriangular orbit based at the identity to an orbit converging
to the identity along the arithmetic filter. This proves the neighborhood
containment directly for continuous observables on the quotient. Neither
minimality nor the general nilsystem characterization is used.
-/

@[expose] public section
noncomputable section

namespace NilBohr.TriangularReturns

open Arithmetic WeightedMatrices PolynomialRounding SizeFunction WeightedInverse
open Filter Polynomial Matrix
open scoped Topology

variable {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Each scalar entry has a polynomial expression on the nonnegative integers. -/
def PolynomialEntries (A : ℕ → Mat n) : Prop :=
  ∀ i j, ∃ p : ℝ[X], ∀ d : ℕ, A d i j = p.eval (d : ℝ)

/-- The off-diagonal contribution of a row can be corrected using only
the previously available rounded special expressions. -/
theorem row_correctable {A C : ℕ → Mat n} (hA : PolynomialEntries A)
    (h0 : A 0 = 1) (hC : ∀ i j, Span (fun d => C d i j)) (i j : Fin n) :
    Correctable (fun d => (A d * C d) i j - C d i j) := by
  have heq : (fun d => (A d * C d) i j - C d i j) =
      (fun d => ∑ k, (A d i k - (1 : Mat n) i k) * C d k j) := by
    funext d
    change _ = ((A d - 1) * C d) i j
    rw [sub_mul, one_mul, Matrix.sub_apply]
  rw [heq]
  apply Correctable.sum _ (fun k d => (A d i k - (1 : Mat n) i k) * C d k j)
  intro k _
  obtain ⟨p, hp⟩ := hA i k
  have hp0 : p.eval 0 = (1 : Mat n) i k := by
    simpa only [h0, Nat.cast_zero] using (hp 0).symm
  have hz : (p - Polynomial.C ((1 : Mat n) i k)).eval 0 = 0 := by
    simp only [eval_sub, eval_C, hp0, sub_self]
  simpa only [hp, eval_sub, eval_C] using
    Correctable.polynomial_mul_span _ hz (hC k j)

/-- A single global sequence of integral right corrections works for every
entry. The induction runs from the bottom row to the top row. -/
theorem exists_corrections {A : ℕ → Mat n} (hA : PolynomialEntries A)
    (hu : ∀ d, UnitUpper (A d)) (h0 : A 0 = 1) :
    ∃ C : ℕ → Mat n, (∀ d, UnitUpper (C d)) ∧ (∀ d, IntegralMatrix (C d)) ∧
      Tendsto (fun d => A d * C d) arithmeticFilter (𝓝 1) := by
  have stage : ∀ g : ℕ, ∃ C : ℕ → Mat n, (∀ d, UnitUpper (C d)) ∧
      (∀ i j, Span (fun d => C d i j)) ∧
      ∀ i j : Fin n, n ≤ i.val + g → i < j →
        Tendsto (fun d => (A d * C d) i j) arithmeticFilter (𝓝 0) := by
    intro g
    induction g with
    | zero =>
      refine ⟨fun _ => 1, fun _ => unitUpper_one, ?_, ?_⟩
      · intro i j
        by_cases h : i = j
        · simp only [Matrix.one_apply, ite_eq_left h]
          exact .one
        · simp only [Matrix.one_apply, ite_eq_right h]
          exact .zero
      · intro i j hi
        have := i.isLt
        omega
    | succ g ih =>
      obtain ⟨C, hc, hs, ht⟩ := ih
      have hex : ∀ i j : Fin n, ∃ z : ℕ → ℝ, Span z ∧
          Tendsto (fun d => ((A d * C d) i j - C d i j) + z d)
            arithmeticFilter (𝓝 0) := fun i j => row_correctable hA h0 hs i j
      choose z hz hconv using hex
      let D : ℕ → Mat n := fun d i j =>
        if i.val + (g+1) = n ∧ i < j then z i j d else C d i j
      refine ⟨D, ?_, ?_, ?_⟩
      · intro d
        constructor
        · intro i j hji
          simpa only [D, ite_eq_right (show ¬ (i.val + (g+1) = n ∧ i < j)
            from fun h => lt_asymm h.2 hji)] using (hc d).1 i j hji
        · intro i
          simp [D, (hc d).2 i]
      · intro i j
        by_cases h : i.val + (g+1) = n ∧ i < j
        · simp only [D, ite_eq_left h]
          exact hz i j
        · simp only [D, ite_eq_right h]
          exact hs i j
      · intro i j hrow hij
        have split (d : ℕ) : (A d * D d) i j - D d i j = (A d * C d) i j - C d i j := by
          apply mul_entry_sub_eq _ _ _ (hu d)
          intro k hik
          have hv : i.val < k.val := hik
          have hn : k.val + (g+1) ≠ n := by omega
          simp [D, hn]
        by_cases he : i.val + (g+1) = n
        · have heq : (fun d => (A d * D d) i j) =
              fun d => ((A d * C d) i j - C d i j) + z i j d := by
            funext d
            rw [← split d, show D d i j = z i j d from ite_eq_left ⟨he, hij⟩, sub_add_cancel]
          rw [heq]
          exact hconv i j
        · have heq : (fun d => (A d * D d) i j) = fun d => (A d * C d) i j := by
            funext d
            have h := split d
            rw [show D d i j = C d i j from ite_eq_right (fun h => he h.1)] at h
            linarith [h]
          rw [heq]
          exact ht i j (by omega) hij
  obtain ⟨C, hc, hs, ht⟩ := stage n
  refine ⟨C, hc, fun d i j => (hs i j).integral d, ?_⟩
  change Tendsto (fun d i j => (A d * C d) i j) arithmeticFilter
    (𝓝 (fun i j => (1 : Mat n) i j))
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have hu' (d : ℕ) := unitUpper_mul _ _ (hu d) (hc d)
  rcases lt_trichotomy i j with h | rfl | h
  · simpa only [Matrix.one_apply, ite_eq_right h.ne] using ht i j (by omega) h
  · simp only [fun d => (hu' d).2 i, Matrix.one_apply, ite_true]
    exact tendsto_const_nhds
  · simp only [fun d => (hu' d).1 i j h, Matrix.one_apply, ite_eq_right h.ne']
    exact tendsto_const_nhds

/-- Products of polynomial sequences have polynomial entries. -/
theorem PolynomialEntries.mul {A B : ℕ → Mat n}
    (hA : PolynomialEntries A) (hB : PolynomialEntries B) :
    PolynomialEntries (fun d => A d * B d) := by
  choose p hp using hA
  choose q hq using hB
  intro i j
  refine ⟨∑ k, p i k * q k j, fun d => ?_⟩
  simp only [Matrix.mul_apply, hp, hq, Polynomial.eval_finsetSum, eval_mul]

theorem polynomialEntries_const (B : Mat n) : PolynomialEntries (fun _ => B) :=
  fun i j => ⟨Polynomial.C (B i j), fun _ => (eval_C).symm⟩

theorem unitUpper_pow (B : Mat n) (hB : UnitUpper B) (k : ℕ) : UnitUpper (B ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact unitUpper_one
  | succ k ih => rw [pow_succ]; exact unitUpper_mul _ _ ih hB

/-- The binomial series for a unipotent matrix terminates after the
ambient dimension, uniformly in the exponent. -/
theorem power_formula (B : Mat n) (hB : UnitUpper B) (d : ℕ) :
    B ^ d = ∑ k ∈ Finset.range n, d.choose k • (B - 1) ^ k := by
  let N := B - 1
  have hn : N ^ n = 0 := by
    apply strict_upper_pow_dimension_eq_zero
    intro i j h
    rw [show N = -(1-B) from (neg_sub _ _).symm, Matrix.neg_apply,
      one_sub_strictUpper B hB i j h, neg_zero]
  have he : B ^ d = ∑ k ∈ Finset.range (d+1), d.choose k • N ^ k := by
    calc
      B ^ d = (N + 1) ^ d := by simp [N]
      _ = _ := by
        rw [(Commute.one_right N).add_pow]
        apply Finset.sum_congr rfl
        intro k _
        rw [one_pow, mul_one, nsmul_eq_mul, Nat.cast_comm]
  rw [he]
  rcases le_total (d+1) n with h | h
  · apply Finset.sum_subset (Finset.range_mono h)
    intro k _ hk
    have hdk : d < k := by simp only [Finset.mem_range] at hk; omega
    rw [Nat.choose_eq_zero_of_lt hdk, zero_smul]
  · symm
    apply Finset.sum_subset (Finset.range_mono h)
    intro k _ hk
    have hnk : n ≤ k := le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
    rw [pow_eq_zero_of_le hnk hn, smul_zero]

/-- All nonnegative powers of a real unitriangular matrix are described
entrywise by ordinary real polynomials. -/
theorem polynomialEntries_pow (B : Mat n) (hB : UnitUpper B) :
    PolynomialEntries (fun d => B ^ d) := by
  intro i j
  refine ⟨∑ k ∈ Finset.range n, descPochhammer ℝ k *
      Polynomial.C ((k.factorial : ℝ)⁻¹) * Polynomial.C (((B - 1) ^ k) i j), fun d => ?_⟩
  change (B ^ d) i j = _
  rw [power_formula B hB d, Matrix.sum_apply, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.smul_apply, nsmul_eq_mul, Nat.cast_choose_eq_descPochhammer_div,
      eval_mul, eval_mul, eval_C, eval_C, div_eq_mul_inv]

/-- The orbit projected to the integer quotient converges to its basepoint
along the arithmetic filter. The map q can be the quotient map itself,
or any continuous map that identifies lattice translates. -/
theorem tendsto_projection {Y : Type*} [TopologicalSpace Y] {A : ℕ → Mat n}
    (hA : PolynomialEntries A) (hu : ∀ d, UnitUpper (A d)) (h0 : A 0 = 1)
    (q : Unitriangular n → Y) (hq : Continuous q)
    (hinv : ∀ (B : Mat n) (hB : UnitUpper B) (C : Lattice n),
      q ⟨B * C.val, unitUpper_mul _ _ hB C.property.1⟩ = q ⟨B, hB⟩) :
    Tendsto (fun d => q ⟨A d, hu d⟩) arithmeticFilter (𝓝 (q ⟨1, unitUpper_one⟩)) := by
  obtain ⟨C, hc, hi, ht⟩ := exists_corrections hA hu h0
  let r : ℕ → Unitriangular n := fun d => ⟨A d * C d, unitUpper_mul _ _ (hu d) (hc d)⟩
  have hr : Tendsto r arithmeticFilter (𝓝 (⟨1, unitUpper_one⟩ : Unitriangular n)) :=
    tendsto_subtype_rng.mpr ht
  apply (hq.continuousAt.tendsto.comp hr).congr'
  exact Eventually.of_forall fun d => hinv _ (hu d) ⟨C d, hc d, hi d⟩

/-- A continuous map from the real unitriangular group, constant on right
lattice cosets, carries left translations to a system on its image. At
every starting point the system has special-polynomial return neighborhoods. -/
theorem hasSpecialReturnNeighborhoods_of_left_translation
    {Y : Type*} [TopologicalSpace Y] (T : Y → Y)
    (G : Mat n) (hG : UnitUpper G)
    (q : Unitriangular n → Y) (hq : Continuous q)
    (hinv : ∀ (B : Mat n) (hB : UnitUpper B) (C : Lattice n),
      q ⟨B * C.val, unitUpper_mul _ _ hB C.property.1⟩ = q ⟨B, hB⟩)
    (hcomm : ∀ (B : Mat n) (hB : UnitUpper B),
      q ⟨G * B, unitUpper_mul _ _ hG hB⟩ = T (q ⟨B, hB⟩)) (x : Unitriangular n) :
    TopologicalReturnTimes.HasSpecialReturnNeighborhoods T (q x) := by
  let B := x.val
  let I := inverseSeries B
  have hB : UnitUpper B := x.property
  have hI : UnitUpper I := inverseSeries_unitUpper _ hB
  have hi : I * B = 1 := inverseSeries_mul _ hB
  have hi' : B * I = 1 := mul_inverseSeries _ hB
  let A : ℕ → Mat n := fun d => I * G ^ d * B
  have ha : PolynomialEntries A :=
    ((polynomialEntries_const I).mul (polynomialEntries_pow G hG)).mul
      (polynomialEntries_const B)
  have hu (d : ℕ) : UnitUpper (A d) :=
    unitUpper_mul _ _ (unitUpper_mul _ _ hI (unitUpper_pow G hG d)) hB
  have h0 : A 0 = 1 := by simp only [A, pow_zero, mul_one, hi]
  let lift : Unitriangular n → Unitriangular n :=
    fun R => ⟨B * R.val, unitUpper_mul _ _ hB R.property⟩
  have hcont : Continuous lift :=
    (continuous_const.mul continuous_subtype_val).subtype_mk _
  have hq' : Continuous (q ∘ lift) := hq.comp hcont
  have hinv' : ∀ (D : Mat n) (hD : UnitUpper D) (C : Lattice n),
      (q ∘ lift) ⟨D * C.val, unitUpper_mul _ _ hD C.property.1⟩ =
        (q ∘ lift) ⟨D, hD⟩ := by
    intro D hD C
    apply Eq.trans _ (hinv _ (unitUpper_mul _ _ hB hD) C)
    apply congrArg q
    exact Subtype.ext (mul_assoc B D C.val).symm
  have ht := tendsto_projection ha hu h0 _ hq' hinv'
  have horbit (d : ℕ) : q ⟨G ^ d * B, unitUpper_mul _ _ (unitUpper_pow G hG d) hB⟩ =
      T^[d] (q x) := by
    induction d with
    | zero =>
      apply congrArg q
      exact Subtype.ext (by change G ^ 0 * B = B; rw [pow_zero, one_mul])
    | succ d ih =>
      rw [Function.iterate_succ_apply', ← ih, ← hcomm]
      apply congrArg q
      exact Subtype.ext (by change G ^ (d+1) * B = G * (G ^ d * B)
                            rw [pow_succ', mul_assoc])
  have he : lift ⟨1, unitUpper_one⟩ = x := Subtype.ext (mul_one B)
  rw [Function.comp_apply, he] at ht
  apply hasSpecialReturnNeighborhoods_of_tendsto
  apply ht.congr'
  apply Eventually.of_forall
  intro d
  change q (lift ⟨A d, hu d⟩) = T^[d] (q x)
  rw [← horbit d]
  apply congrArg q
  apply Subtype.ext
  change B * (I * G ^ d * B) = G ^ d * B
  rw [← mul_assoc, ← mul_assoc, hi', one_mul]

end NilBohr.TriangularReturns
