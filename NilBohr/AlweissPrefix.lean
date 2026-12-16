module

public import NilBohr.Alweiss
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Passing from uniform finite phase tests to a single Alweiss example

Each stage keeps the previous frequencies fixed and chooses finitely many
new ones under a prescribed geometric bound. A stage handles all test
families of bounded size and syntactic complexity, with coefficients in
a bounded box. This file proves the infinite passage including the common
choice of frequencies for uncountably many real test families.

The finite extension estimate `PrefixInput` is an explicit hypothesis.
-/

@[expose] public section
noncomputable section
namespace NilBohr.Alweiss

open Finset

/-- An integer bound on every real coefficient and every exponent in a test. -/
def complexity : SpecialGP → ℕ
  | .atom a k _ => max ⌈|a|⌉₊ k
  | .nest a k _ P => max ⌈|a|⌉₊ (k + complexity P)

/-- Only the indices strictly below `len` are fixed. `cut` bounds witness times. -/
structure Prefix where
  len : ℕ
  cut : ℕ
  freq : ℕ → ℝ

def Prefix.Extends (s t : Prefix) : Prop :=
  s.len < t.len ∧ s.cut ≤ t.cut ∧
  (∀ j, j < s.len → t.freq j = s.freq j) ∧
  ∀ j, s.len ≤ j → j < t.len →
    ((s.cut : ℝ) + 1) * |t.freq j| ≤ (1 / 2 : ℝ) ^ j / 1000000

theorem Prefix.Extends.trans {s t u : Prefix} (h : s.Extends t) (g : t.Extends u) :
    s.Extends u := by
  refine ⟨h.1.trans g.1, h.2.1.trans g.2.1, ?_, ?_⟩
  · intro j hj
    rw [g.2.2.1 j (hj.trans h.1), h.2.2.1 j hj]
  · intro j hs hu
    by_cases ht : j < t.len
    · rw [g.2.2.1 j ht]
      exact h.2.2.2 j hs ht
    · refine le_trans ?_ (g.2.2.2 j (le_of_not_gt ht) hu)
      exact mul_le_mul_of_nonneg_right
        (add_le_add_left (Nat.cast_le.mpr h.2.1) _) (abs_nonneg _)

/-- A single finite test, including enough slack in the sum for the tail. -/
def Prefix.Good (s : Prefix) (d : ℕ) : Prop :=
  0 < d ∧ d ≤ s.cut ∧ ∃ (i : ℕ) (z : ℕ → ℤ) (w : ℕ → ℝ), i < s.len ∧
    (∀ j, j < s.len → (d : ℝ) * s.freq j = w j + (z j : ℝ)) ∧
    |w i + 1 / 100| ≤ 1 / 1000000 ∧
    (∀ j, j < s.len → j ≠ i → |w j| ≤ 1 / 1000000) ∧
    ∑ j ∈ range s.len, |w j| ≤ 1 / 40

/-- Uniformity is only required on a bounded coefficient box. -/
def Prefix.Hits (s : Prefix) (k : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ k → ∀ P : Fin m → SpecialGP, (∀ i, complexity (P i) ≤ k) →
    ∃ d : ℕ, s.Good d ∧
      ∀ i, integerDistance ((P i).eval (d : ℝ)) < 1 / ((k : ℝ) + 1)

/-- Finite extension estimate. Only finitely many phase coordinates and a
finite interval of witness times occur in each conclusion. No infinite
frequency family or binary coloring is postulated. -/
def PrefixInput : Prop :=
  ∀ (s : Prefix) (k : ℕ), ∃ t : Prefix, s.Extends t ∧ t.Hits k

def emptyPrefix : Prefix := ⟨0, 0, fun _ => 0⟩

theorem exists_tower (h : PrefixInput) : ∃ p : ℕ → Prefix,
    p 0 = emptyPrefix ∧
    (∀ n, (p n).Extends (p (n + 1)) ∧ (p (n + 1)).Hits n) := by
  choose next hn using h
  let p : ℕ → Prefix := Nat.rec emptyPrefix (fun n s => next s n)
  exact ⟨p, rfl, fun n => hn (p n) n⟩

theorem tower_extends {p : ℕ → Prefix} (h : ∀ n, (p n).Extends (p (n + 1)))
    {a b : ℕ} (hab : a < b) : (p a).Extends (p b) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with hlt | heq
    · exact (ih hlt).trans (h b)
    · subst b
      exact h a

def diagonal (p : ℕ → Prefix) (j : ℕ) := (p (j + 1)).freq j

theorem tower_long {p : ℕ → Prefix} (h : ∀ n, (p n).Extends (p (n + 1))) (n : ℕ) :
    n ≤ (p n).len := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (h n).1)

theorem diagonal_agrees {p : ℕ → Prefix} (h : ∀ n, (p n).Extends (p (n + 1)))
    {n j : ℕ} (hj : j < (p n).len) : diagonal p j = (p n).freq j := by
  unfold diagonal
  rcases lt_trichotomy n (j + 1) with hlt | heq | hgt
  · exact (tower_extends h hlt).2.2.1 j hj
  · rw [heq]
  · exact ((tower_extends h hgt).2.2.1 j (tower_long h (j + 1))).symm

theorem diagonal_control {p : ℕ → Prefix} (h : ∀ n, (p n).Extends (p (n + 1)))
    {n j : ℕ} (hj : (p n).len ≤ j) :
    (((p n).cut : ℝ) + 1) * |diagonal p j| ≤ (1 / 2 : ℝ) ^ j / 1000000 := by
  have hlt : n < j + 1 := Nat.lt_succ_of_le ((tower_long h n).trans hj)
  exact (tower_extends h hlt).2.2.2 j hj (tower_long h (j + 1))

theorem diagonal_summable {p : ℕ → Prefix} (hp : p 0 = emptyPrefix)
    (h : ∀ n, (p n).Extends (p (n + 1))) : Summable (diagonal p) := by
  apply summable_geometric_two.of_norm_bounded
  intro j
  have hj := diagonal_control h (n := 0) (j := j) (by rw [hp]; exact Nat.zero_le _)
  rw [hp] at hj
  simp only [emptyPrefix, Nat.cast_zero, zero_add, one_mul] at hj
  rw [Real.norm_eq_abs]
  exact hj.trans (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j by positivity])

theorem good_persists {p : ℕ → Prefix} (h : ∀ n, (p n).Extends (p (n + 1)))
    {n d : ℕ} (hd : (p n).Good d) : d ∈ PhaseSet (diagonal p) := by
  obtain ⟨hd, hcut, i, z, w, hi, he, hbig, hsmall, hsum⟩ := hd
  let s := p n
  let u (j : ℕ) : ℝ := if j < s.len then w j else (d : ℝ) * diagonal p j
  have htail (j : ℕ) (hj : ¬ j < s.len) :
      |u j| ≤ (1 / 2 : ℝ) ^ j / 1000000 := by
    simp only [u, ite_eq_right hj, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ d from Nat.cast_nonneg _)]
    refine le_trans ?_ (diagonal_control h (n := n) (le_of_not_gt hj))
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (show (d : ℝ) ≤ (p n).cut from Nat.cast_le.mpr hcut).trans (by linarith)
  refine ⟨hd, i, fun j => if j < s.len then z j else 0, u, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j < s.len
    · simp only [u, ite_eq_left hj]
      rw [diagonal_agrees h (n := n) hj]
      exact he _ hj
    · simp [u, hj]
  · simpa only [u, ite_eq_left (show i < s.len from hi)] using hbig
  · intro j hji
    by_cases hj : j < s.len
    · simpa only [u, ite_eq_left hj] using hsmall j hj hji
    · exact (htail j hj).trans (div_le_div_of_nonneg_right
        (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num))
  · intro t
    have hp : ∑ j ∈ t.filter (fun j => j < s.len), |u j| ≤ 1 / 40 := by
      refine le_trans (b := ∑ j ∈ t.filter (fun j => j < s.len), |w j|) ?_ ?_
      · apply le_of_eq
        exact sum_congr rfl fun j hj => by rw [show u j = w j from ite_eq_left (mem_filter.mp hj).2]
      · refine le_trans ?_ hsum
        exact sum_le_sum_of_subset_of_nonneg
          (fun j hj => mem_range.mpr (mem_filter.mp hj).2) (fun _ _ _ => abs_nonneg _)
    have ht : ∑ j ∈ t.filter (fun j => ¬ j < s.len), |u j| ≤ 2 / 1000000 := by
      refine (sum_le_sum fun j hj => htail j (mem_filter.mp hj).2).trans ?_
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact (summable_geometric_two.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq
        tsum_geometric_two
    rw [← Finset.sum_filter_add_sum_filter_not t (fun j => j < s.len)]
    linarith

/-- Diagonalization from bounded finite tests. The stage for a given test
is chosen after its coefficients, the family and the error have been fixed. -/
theorem fromPrefix (h : PrefixInput) : RecurrenceInput := by
  obtain ⟨p, hp, hs⟩ := exists_tower h
  have he := fun n => (hs n).1
  refine ⟨diagonal p, diagonal_summable hp he, ?_⟩
  intro m hm P ε hε
  obtain ⟨b, hb⟩ := exists_nat_one_div_lt hε
  let k := max b (max m (univ.sup fun i => complexity (P i)))
  have hmk : m ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk (i : Fin m) : complexity (P i) ≤ k :=
    (Finset.le_sup (f := fun j => complexity (P j)) (mem_univ i)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨d, hd, htest⟩ := (hs k).2 m hm hmk P hk
  refine ⟨d, hd.1, good_persists he hd, fun i => (htest i).trans_le ?_⟩
  refine le_trans ?_ hb.le
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr (show b ≤ k from le_max_left _ _)) _)

end NilBohr.Alweiss
