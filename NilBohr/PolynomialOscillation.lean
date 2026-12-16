module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith

/-!
# Nonconstancy of finite polynomial selections

This file isolates the finite-root argument in Lemma 3.4 of
Alweiss--Farhangi, arXiv:2610.16605v4. A function selecting at each point
one of finitely many nonconstant polynomials cannot be constant on a
nondegenerate interval. In the paper the selecting function is a
finite minimum of squared-coordinate polynomials.
-/

public section

namespace NilBohr

open Polynomial

/-- A finite sum of squares of real polynomials is nonconstant whenever at
least one summand is nonconstant. The proof extracts the coefficient at twice
the largest coordinate degree, so no cancellation of the top degree is hidden. -/
theorem natDegree_sum_squares_pos {ι : Type*} (s : Finset ι)
    (p : ι → Polynomial ℝ) (h : ∃ i ∈ s, 0 < (p i).natDegree) :
    0 < (∑ i ∈ s, (p i) ^ 2).natDegree := by
  classical
  obtain ⟨i, hi, hiPos⟩ := h
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun k => (p k).natDegree) ⟨i, hi⟩
  have hD : 0 < (p j).natDegree := hiPos.trans_le (hmax i hi)
  have hpj : p j ≠ 0 := by
    intro hzero
    simp only [hzero, Polynomial.natDegree_zero] at hD
    exact (lt_irrefl 0) hD
  have htop : (p j).coeff (p j).natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hpj
  have hcoeff : (∑ k ∈ s, (p k) ^ 2).coeff ((p j).natDegree + (p j).natDegree) =
      ∑ k ∈ s, ((p k).coeff (p j).natDegree) ^ 2 := by
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro k hk
    rw [pow_two, Polynomial.coeff_mul_add_eq_of_natDegree_le (hmax k hk) (hmax k hk),
      pow_two]
  have hpos : 0 < (∑ k ∈ s, (p k) ^ 2).coeff ((p j).natDegree + (p j).natDegree) := by
    rw [hcoeff]
    apply Finset.sum_pos' (fun k hk => sq_nonneg _)
    exact ⟨j, hj, sq_pos_of_ne_zero htop⟩
  exact (Nat.add_pos_left hD _).trans_le (Polynomial.le_natDegree_of_ne_zero hpos.ne')

/-- A level set of a nonconstant real polynomial is finite. -/
theorem finite_polynomial_level_set (p : Polynomial ℝ) (hp : 0 < p.natDegree) (c : ℝ) :
    Set.Finite {t : ℝ | p.eval t = c} := by
  have hne : p - C c ≠ 0 := by
    intro heq
    have hpC : p = C c := sub_eq_zero.mp heq
    rw [hpC, Polynomial.natDegree_C] at hp
    exact (lt_irrefl 0) hp
  simpa only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
    using Polynomial.finite_setOfPred_isRoot hne

/-- Finitely many nonconstant polynomials cannot cover an interval with one
prescribed level set. The witnessing point lies in the open interval. -/
theorem exists_avoiding_finite_polynomial_levels {ι : Type*} (s : Finset ι)
    (p : ι → Polynomial ℝ) (hp : ∀ i ∈ s, 0 < (p i).natDegree)
    (a b c : ℝ) (hab : a < b) :
    ∃ t ∈ Set.Ioo a b, ∀ i ∈ s, (p i).eval t ≠ c := by
  classical
  let bad : Set ℝ := ⋃ i ∈ (↑s : Set ι), {t : ℝ | (p i).eval t = c}
  have hbad : bad.Finite := by
    apply s.finite_toSet.biUnion
    intro i hi
    exact finite_polynomial_level_set (p i) (hp i hi) c
  obtain ⟨t, ht, hnot⟩ := (Set.Ioo_infinite hab).exists_notMem_finite hbad
  refine ⟨t, ht, ?_⟩
  intro i hi heq
  apply hnot
  simp only [bad, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe]
  exact ⟨i, hi, heq⟩

/-- The abstract finite-minimum nonconstancy argument of Lemma 3.4.
No regularity of the selecting function is needed. -/
theorem finite_polynomial_selection_not_constant {ι : Type*} (s : Finset ι)
    (p : ι → Polynomial ℝ) (hp : ∀ i ∈ s, 0 < (p i).natDegree)
    (a b : ℝ) (hab : a < b) (F : ℝ → ℝ)
    (hselect : ∀ t ∈ Set.Icc a b, ∃ i ∈ s, F t = (p i).eval t) :
    ¬ ∃ c : ℝ, ∀ t ∈ Set.Icc a b, F t = c := by
  rintro ⟨c, hc⟩
  obtain ⟨t, ht, havoid⟩ := exists_avoiding_finite_polynomial_levels s p hp a b c hab
  have ht' : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2.le⟩
  obtain ⟨i, hi, heq⟩ := hselect t ht'
  exact havoid i hi (heq.symm.trans (hc t ht'))

/-- The compactness mechanism behind the uniform oscillation bound (3.17).
Continuity in the family parameter, and nonconstancy of each member, give one
positive oscillation lower bound for the entire compact family. The assumptions
are explicit: applying this to the paper's family still requires constructing
that family and proving its compactness. -/
theorem compact_family_uniform_oscillation {X : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (f : X → ℝ → ℝ)
    (hcont : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (fun x => f x t))
    (hvar : ∀ x ∈ K, ∃ u ∈ Set.Icc (0 : ℝ) 1,
      ∃ v ∈ Set.Icc (0 : ℝ) 1, f x u ≠ f x v) :
    ∃ η > (0 : ℝ), ∀ x ∈ K, ∃ u ∈ Set.Icc (0 : ℝ) 1,
      ∃ v ∈ Set.Icc (0 : ℝ) 1, η ≤ |f x u - f x v| := by
  classical
  let U : ℕ → Set X := fun n =>
    ⋃ (u : ℝ) (_ : u ∈ Set.Icc (0 : ℝ) 1),
    ⋃ (v : ℝ) (_ : v ∈ Set.Icc (0 : ℝ) 1),
      {x : X | 1 / (n + 1 : ℝ) < |f x u - f x v|}
  have hUopen : ∀ n, IsOpen (U n) := by
    intro n
    apply isOpen_iUnion
    intro u
    apply isOpen_iUnion
    intro hu
    apply isOpen_iUnion
    intro v
    apply isOpen_iUnion
    intro hv
    exact isOpen_lt continuous_const ((hcont u hu).sub (hcont v hv)).abs
  have hcover : K ⊆ ⋃ n, U n := by
    intro x hx
    obtain ⟨u, hu, v, hv, hne⟩ := hvar x hx
    have hpos : 0 < |f x u - f x v| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    simp only [U, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨n, u, hu, v, hv, hn⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hUopen hcover
  let N : ℕ := s.sup id
  refine ⟨1 / (N + 1 : ℝ), by positivity, ?_⟩
  intro x hx
  have hxU := hs hx
  simp only [U, Set.mem_iUnion, Set.mem_ofPred_eq] at hxU
  obtain ⟨n, hn, u, hu, v, hv, hlt⟩ := hxU
  refine ⟨u, hu, v, hv, ?_⟩
  have hnN : n ≤ N := Finset.le_sup (f := id) hn
  have hnR : (n : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnN 1
  exact (one_div_le_one_div_of_le (by positivity) hnR).trans hlt.le

end NilBohr
