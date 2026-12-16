module

public import NilBohr.Definitions
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Modular deductions from the main coloring property

`twoLarge_nilBohrRecurrent` formalizes the deduction of Theorem 1.7(i) from
Theorem 1.9. The hypothesis `PolychromaticApproximation` is deliberately
visible in these modular lemmas. `MainTheorem.lean` proves that property,
and `Theorems.lean` supplies the unconditional versions of the consequences.

The finite color-deletion theorem is unconditional once its stated coloring
property is supplied, and applies to arbitrary sets of allowed differences.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace NilBohr

theorem monochromatic_omitsColor (c : ℕ → Fin 2) (a d k : ℕ)
    (hmono : ∀ j : ℕ, j < k → c (a + j * d) = c a) :
    OmitsColor c a d k := by
  let e : Fin 2 := ⟨1 - (c a).val, by have := (c a).isLt; omega⟩
  refine ⟨e, ?_⟩
  intro j hj he
  rw [hmono j hj] at he
  have hv := congrArg Fin.val he
  have hca := (c a).isLt
  dsimp [e] at hv
  omega

/-- A uniform elementary bound used to turn the quantitative estimate into
qualitative simultaneous recurrence. -/
theorem polynomial_decay_lt {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    {k w : ℕ} (hk : 2 ≤ k) (hw : 0 < w) (hsize : C / ε < (k : ℝ)) :
    C / (k : ℝ) ^ w < ε := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkone : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hpows : ∀ n : ℕ, (1 : ℝ) ≤ (k : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ]
        nlinarith
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  have hkpow : (k : ℝ) ≤ (k : ℝ) ^ (v + 1) := by
    rw [pow_succ]
    nlinarith [hpows v]
  have hsmall : C / (k : ℝ) < ε := by
    apply (div_lt_iff₀ hkpos).2
    have := (div_lt_iff₀ hε).1 hsize
    nlinarith
  have hcompare : C / (k : ℝ) ^ (v + 1) ≤ C / (k : ℝ) := by
    apply (div_le_div_iff₀ (pow_pos hkpos _) hkpos).2
    exact mul_le_mul_of_nonneg_left hkpow hC.le
  exact hcompare.trans_lt hsmall

/-- Theorem 1.7(i), conditional only on the explicitly stated Theorem 1.9.
The conclusion uses Definition 1.6, not the external nilmanifold bridge. -/
theorem twoLarge_nilBohrRecurrent (hmain : PolychromaticApproximation)
    {S : Set ℕ} (hS : TwoLarge S) : NilBohrRecurrent S := by
  intro m hm P ε hε
  let D : ℕ := 1 + ∑ i : Fin m, (P i).degree
  have hD : 0 < D := by dsimp [D]; omega
  have hdegree : ∀ i : Fin m, (P i).degree ≤ D := by
    intro i
    have hi := Finset.single_le_sum
      (s := Finset.univ) (f := fun j : Fin m => (P j).degree)
      (fun j _ => Nat.zero_le ((P j).degree)) (Finset.mem_univ i)
    dsimp [D]
    omega
  obtain ⟨C, hC, k₀, hk₀, hcolor⟩ := hmain 2 m D (by omega) hm hD
  obtain ⟨c, hc⟩ := hcolor P hdegree
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  let k := max k₀ N
  have hk₀k : k₀ ≤ k := Nat.le_max_left _ _
  have hNk : N ≤ k := Nat.le_max_right _ _
  have hk : 2 ≤ k := hk₀.trans hk₀k
  have hsize : C / ε < (k : ℝ) :=
    hN.trans_le (by exact_mod_cast hNk)
  obtain ⟨a, d, ha, hd, hdS, hmono⟩ := hS k hk c
  refine ⟨d, hd, hdS, ?_⟩
  intro i
  exact (hc a d k ha hd hk₀k (monochromatic_omitsColor c a d k hmono) i).trans_lt
    (polynomial_decay_lt hC hε hk (P i).degree_pos hsize)

@[simp] theorem integerDistance_add_intCast (x : ℝ) (z : ℤ) :
    integerDistance (x + (z : ℝ)) = integerDistance x := by
  unfold integerDistance
  rw [round_add_intCast, Int.cast_add]
  congr 1
  ring

/-- No wrap around the circle occurs when the scaled centered residual lies
strictly inside the centered unit interval. -/
theorem integerDistance_nat_mul_of_small (q : ℕ) (x : ℝ)
    (hsmall : |(q : ℝ) * (x - (round x : ℝ))| < 1 / 2) :
    integerDistance ((q : ℝ) * x) = (q : ℝ) * integerDistance x := by
  let u := (q : ℝ) * (x - (round x : ℝ))
  have hu : round u = 0 := by
    apply round_eq_zero_iff.2
    exact ⟨(abs_lt.1 hsmall).1.le, (abs_lt.1 hsmall).2⟩
  have heq : (q : ℝ) * x = u + ((q : ℤ) * round x : ℤ) := by
    dsimp [u]
    push_cast
    ring
  rw [heq, integerDistance_add_intCast]
  unfold integerDistance
  rw [hu]
  simp only [Int.cast_zero, sub_zero]
  dsimp [u]
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]

/-- Lemma 5.1, proved from the explicitly assumed main theorem, without
assuming any further arithmetic or dynamical statement. -/
theorem constant_bootstrap (hmain : PolychromaticApproximation) :
    ArbitrarilySmallPolychromaticApproximation := by
  intro r m D hr hm hD ε hε
  obtain ⟨C, hC, k₀, hk₀, hcolor⟩ :=
    hmain r (m + m) D hr (by omega) hD
  obtain ⟨q, hqbig⟩ := exists_nat_gt (C / ε)
  have hqR : (0 : ℝ) < q := (div_pos hC hε).trans hqbig
  have hqC : C < (q : ℝ) * ε := (div_lt_iff₀ hε).1 hqbig
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (q : ℝ) * C)
  let k₁ := max k₀ N
  refine ⟨k₁, hk₀.trans (Nat.le_max_left _ _), ?_⟩
  intro P hP
  let P' : Fin (m + m) → SpecialGP :=
    Fin.addCases P (fun i => (P i).scale (q : ℝ))
  have hP' : ∀ i, (P' i).degree ≤ D := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [P', Fin.addCases_left] using hP j
    · simpa only [P', Fin.addCases_right, SpecialGP.degree_scale] using hP j
  obtain ⟨c, hc⟩ := hcolor P' hP'
  refine ⟨c, ?_⟩
  intro a d k ha hd hk homit i
  have hk₀k : k₀ ≤ k := (Nat.le_max_left _ _).trans hk
  have hNk : N ≤ k := (Nat.le_max_right _ _).trans hk
  have hk2 : 2 ≤ k := hk₀.trans hk₀k
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hleft := hc a d k ha hd hk₀k homit (Fin.castAdd m i)
  have hright := hc a d k ha hd hk₀k homit (Fin.natAdd m i)
  simp only [P', Fin.addCases_left] at hleft
  simp only [P', Fin.addCases_right, SpecialGP.degree_scale,
    SpecialGP.eval_scale] at hright
  have hsize : ((q : ℝ) * C) / (1 / 4 : ℝ) < (k : ℝ) := by
    have hNkR : (N : ℝ) ≤ k := by exact_mod_cast hNk
    norm_num at ⊢
    nlinarith
  have hquarter := polynomial_decay_lt (mul_pos hqR hC)
    (by norm_num : (0 : ℝ) < 1 / 4) hk2 (P i).degree_pos hsize
  have hsmall : |(q : ℝ) * ((P i).eval (d : ℝ) -
      (round ((P i).eval (d : ℝ)) : ℝ))| < 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hqR.le]
    have hmul := mul_le_mul_of_nonneg_left hleft hqR.le
    change (q : ℝ) * integerDistance ((P i).eval (d : ℝ)) < 1 / 2
    have hmul' : (q : ℝ) * integerDistance ((P i).eval (d : ℝ)) ≤
        ((q : ℝ) * C) / (k : ℝ) ^ (P i).degree := by
      simpa only [mul_div_assoc] using hmul
    linarith
  rw [integerDistance_nat_mul_of_small q _ hsmall] at hright
  have hpow : (0 : ℝ) < (k : ℝ) ^ (P i).degree := pow_pos hkR _
  apply (le_div_iff₀ hpow).2
  have hright' := (le_div_iff₀ hpow).1 hright
  apply (mul_le_mul_iff_right₀ hqR).1
  nlinarith

private theorem card_filter_partition {α : Type*} [DecidableEq α]
    (A : Finset α) (p : α → Prop) [DecidablePred p] :
    (A.filter p).card + (A.filter fun x => ¬ p x).card = A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
      by_cases hpa : p a <;> simp [Finset.filter_insert, ha, hpa] <;> omega

/-- Delete a smallest color class. The remaining set is progression-free,
and at least the proportion `(r-1)/r` is retained. No recurrence or main
approximation theorem is assumed here. -/
theorem finite_color_deletion {r k : ℕ} (hr : 0 < r)
    (c : ℕ → Fin r) (B : Set ℕ) (hcolor : ColoringFor c B k)
    (A : Finset ℕ) (hA : RestrictedAPFree A B k) :
    ∃ A' : Finset ℕ, A' ⊆ A ∧ APFree A' k ∧
      ((r : ℝ) - 1) * (A.card : ℝ) ≤ (r : ℝ) * (A'.card : ℝ) := by
  classical
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hnonempty : (Finset.univ : Finset (Fin r)).Nonempty :=
    ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  have havg : (A.card : ℝ) ≤
      (Finset.univ : Finset (Fin r)).card • ((A.card : ℝ) / r) := by
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by field_simp [ne_of_gt hrR])
  obtain ⟨e, _, he⟩ := Finset.exists_card_fiber_le_of_card_le_nsmul
    (s := A) (t := Finset.univ) (f := c)
    (b := (A.card : ℝ) / r) hnonempty havg
  let A' := A.filter fun x => c x ≠ e
  refine ⟨A', Finset.filter_subset _ _, ?_, ?_⟩
  · intro a d ha hd hAP
    have homit : OmitsColor c a d k := by
      refine ⟨e, ?_⟩
      intro j hj
      exact (Finset.mem_filter.1 (hAP j hj)).2
    have hdB := hcolor a d ha hd homit
    apply hA a d ha hd hdB
    intro j hj
    exact (Finset.mem_filter.1 (hAP j hj)).1
  · have hpartition := card_filter_partition A (fun x => c x = e)
    have hpartitionR : ((A.filter fun x => c x = e).card : ℝ) +
        (A'.card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast hpartition
    have he' : ((A.filter fun x => c x = e).card : ℝ) * (r : ℝ) ≤
        (A.card : ℝ) := (le_div_iff₀ hrR).1 he
    nlinarith

theorem card_le_extremalNumber {A Ω : Finset ℕ} {k : ℕ}
    (hsub : A ⊆ Ω) (hfree : APFree A k) : A.card ≤ extremalNumber Ω k := by
  classical
  apply Finset.le_sup
  exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub, hfree⟩

theorem card_le_restrictedExtremalNumber {A Ω : Finset ℕ} {B : Set ℕ} {k : ℕ}
    (hsub : A ⊆ Ω) (hfree : RestrictedAPFree A B k) :
    A.card ≤ restrictedExtremalNumber Ω B k := by
  classical
  apply Finset.le_sup
  exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub, hfree⟩

theorem extremalNumber_le_restricted (Ω : Finset ℕ) (B : Set ℕ) (k : ℕ) :
    extremalNumber Ω k ≤ restrictedExtremalNumber Ω B k := by
  classical
  apply Finset.sup_le
  intro A hA
  obtain ⟨hsub, hfree⟩ := Finset.mem_filter.1 hA
  apply card_le_restrictedExtremalNumber (Finset.mem_powerset.1 hsub)
  intro a d ha hd _ hAP
  exact hfree a d ha hd hAP

private theorem exists_restricted_extremizer (Ω : Finset ℕ) (B : Set ℕ)
    {k : ℕ} (hk : 0 < k) :
    ∃ A : Finset ℕ, A ⊆ Ω ∧ RestrictedAPFree A B k ∧
      restrictedExtremalNumber Ω B k = A.card := by
  classical
  have hempty : RestrictedAPFree ∅ B k := by
    intro a d ha hd hdB hAP
    have := hAP 0 hk
    simp at this
  have hnonempty : (Ω.powerset.filter fun A => RestrictedAPFree A B k).Nonempty := by
    refine ⟨∅, Finset.mem_filter.2 ?_⟩
    exact ⟨Finset.mem_powerset.2 (Finset.empty_subset Ω), hempty⟩
  obtain ⟨A, hA, heq⟩ := Finset.exists_mem_eq_sup _ hnonempty Finset.card
  obtain ⟨hsub, hfree⟩ := Finset.mem_filter.1 hA
  exact ⟨A, Finset.mem_powerset.1 hsub, hfree, heq⟩

/-- The complete extremal-number comparison extracted from a given coloring.
This combinatorial theorem has no hypothesis about Theorem 1.9. -/
theorem restricted_extremal_le_of_coloring {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (c : ℕ → Fin r) (B : Set ℕ) (hcolor : ColoringFor c B k) (Ω : Finset ℕ) :
    ((r : ℝ) - 1) * (restrictedExtremalNumber Ω B k : ℝ) ≤
      (r : ℝ) * (extremalNumber Ω k : ℝ) := by
  obtain ⟨A, hsub, hfree, heq⟩ := exists_restricted_extremizer Ω B hk
  obtain ⟨A', hsub', hfree', hcard⟩ := finite_color_deletion hr c B hcolor A hfree
  have hbound := card_le_extremalNumber (hsub'.trans hsub) hfree'
  have hboundR : (A'.card : ℝ) ≤ extremalNumber Ω k := by exact_mod_cast hbound
  rw [heq]
  exact hcard.trans (mul_le_mul_of_nonneg_left hboundR (Nat.cast_nonneg r))

/-- Corollary 1.11, with the main theorem left as an explicit hypothesis.
Both bounds, the coefficient-uniform threshold, and arbitrary finite `Ω`
are retained in the statement. -/
theorem szemeredi_number_comparison (hmain : PolychromaticApproximation)
    (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c)
    (m D : ℕ) (hm : 0 < m) (hD : 0 < D) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ P : Fin m → SpecialGP, (∀ i, (P i).degree ≤ D) →
        ∀ k : ℕ, k₀ ≤ k → ∀ Ω : Finset ℕ,
          extremalNumber Ω k ≤
            restrictedExtremalNumber Ω (approximationNeighborhood P c k) k ∧
          (restrictedExtremalNumber Ω (approximationNeighborhood P c k) k : ℝ) ≤
            (1 + ε) * (extremalNumber Ω k : ℝ) := by
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / ε + 1)
  have hrone : (1 : ℝ) < r := by
    have := div_pos (by norm_num : (0 : ℝ) < 1) hε
    linarith
  have hr2 : 2 ≤ r := by exact_mod_cast (by linarith : (1 : ℝ) < r)
  have hrpos : 0 < r := by omega
  have hden : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hratio : (r : ℝ) ≤ ((r : ℝ) - 1) * (1 + ε) := by
    have hdiv : 1 / ε < (r : ℝ) - 1 := by linarith
    have := (div_lt_iff₀ hε).1 hdiv
    nlinarith
  obtain ⟨k₀, hk₀, hcolors⟩ := constant_bootstrap hmain r m D hr2 hm hD c hc
  refine ⟨k₀, hk₀, ?_⟩
  intro P hP k hk Ω
  refine ⟨extremalNumber_le_restricted Ω _ k, ?_⟩
  obtain ⟨col, hcol⟩ := hcolors P hP
  have hcolor : ColoringFor col (approximationNeighborhood P c k) k := by
    intro a d ha hd homit
    exact ⟨hd, hcol a d k ha hd hk homit⟩
  have hkpos : 0 < k := by omega
  have hbound := restricted_extremal_le_of_coloring hrpos hkpos
    col (approximationNeighborhood P c k) hcolor Ω
  apply (mul_le_mul_iff_right₀ hden).1
  apply hbound.trans
  have := mul_le_mul_of_nonneg_right hratio
    (Nat.cast_nonneg (extremalNumber Ω k) : (0 : ℝ) ≤ extremalNumber Ω k)
  nlinarith

private theorem finite_unbounded_pigeonhole {ι : Type*} [Fintype ι]
    (P : ι → ℕ → Prop) (hP : ∀ n : ℕ, ∃ i : ι, P i n) :
    ∃ i : ι, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ P i n := by
  classical
  by_contra! h
  choose M hM using h
  let N := ∑ i : ι, M i
  obtain ⟨i, hi⟩ := hP N
  have hle : M i ≤ N := Finset.single_le_sum
    (fun j _ => Nat.zero_le (M j)) (Finset.mem_univ i)
  exact hM i N hle hi

theorem UpperDensityAtLeast.mono {A : Set ℕ} {δ η : ℝ}
    (hA : UpperDensityAtLeast A δ) (hη : η ≤ δ) : UpperDensityAtLeast A η := by
  intro ε hε N₀
  obtain ⟨N, hN, hpos, hdensity⟩ := hA ε hε N₀
  refine ⟨N, hN, hpos, ?_⟩
  linarith

/-- The complement of one color class has upper density at least `1-1/r`.
The proof first counts on finite intervals and then uses finite pigeonhole
on arbitrarily large interval lengths. -/
theorem exists_color_complement_upperDensity {r : ℕ} (hr : 0 < r)
    (c : ℕ → Fin r) :
    ∃ e : Fin r, UpperDensityAtLeast {n | c n ≠ e} (1 - 1 / (r : ℝ)) := by
  classical
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  let P : Fin r → ℕ → Prop := fun e n =>
    (1 - 1 / (r : ℝ)) * ((n : ℝ) + 1) ≤
      (((Finset.Icc 1 (n + 1)).filter fun x => c x ≠ e).card : ℝ)
  have hall : ∀ n : ℕ, ∃ e : Fin r, P e n := by
    intro n
    let A := Finset.Icc 1 (n + 1)
    have hcard : A.card = n + 1 := by simp [A, Nat.card_Icc]
    have hnonempty : (Finset.univ : Finset (Fin r)).Nonempty :=
      ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    have havg : (A.card : ℝ) ≤
        (Finset.univ : Finset (Fin r)).card • ((A.card : ℝ) / r) := by
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by field_simp [ne_of_gt hrR])
    obtain ⟨e, _, he⟩ := Finset.exists_card_fiber_le_of_card_le_nsmul
      (s := A) (t := Finset.univ) (f := c)
      (b := (A.card : ℝ) / r) hnonempty havg
    refine ⟨e, ?_⟩
    have hpart := card_filter_partition A (fun x => c x = e)
    have hpartR : ((A.filter fun x => c x = e).card : ℝ) +
        ((A.filter fun x => c x ≠ e).card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast hpart
    have hcardR : (A.card : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hcard
    change (1 - 1 / (r : ℝ)) * ((n : ℝ) + 1) ≤
      ((A.filter fun x => c x ≠ e).card : ℝ)
    rw [← hcardR]
    have heq : (1 - 1 / (r : ℝ)) * (A.card : ℝ) =
        (A.card : ℝ) - (A.card : ℝ) / r := by ring
    rw [heq]
    linarith
  obtain ⟨e, he⟩ := finite_unbounded_pigeonhole P hall
  refine ⟨e, ?_⟩
  intro ε hε N₀
  obtain ⟨n, hn, hPn⟩ := he N₀
  refine ⟨n + 1, by omega, by omega, ?_⟩
  have hnpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hfrac : 1 - 1 / (r : ℝ) ≤
      (((Finset.Icc 1 (n + 1)).filter fun x => c x ≠ e).card : ℝ) /
        (n + 1 : ℕ) := by
    apply (le_div_iff₀ hnpos).2
    simpa only [P, Nat.cast_add, Nat.cast_one] using hPn
  simp only [Set.mem_ofPred_eq]
  exact (sub_le_self _ hε.le).trans hfrac

/-- Theorem 1.8, from the explicit Theorem 1.9 hypothesis. Upper density is
expressed by its epsilon--unbounded-subsequence definition above. -/
theorem densityLarge_nilBohrRecurrent (hmain : PolychromaticApproximation)
    {S : Set ℕ} {δ : ℝ} (hδpos : 0 < δ) (hδone : δ < 1)
    (hS : DensityLarge S δ) : NilBohrRecurrent S := by
  intro m hm P ε hε
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / (1 - δ))
  have hgap : 0 < 1 - δ := by linarith
  have hrecip : (1 : ℝ) < 1 / (1 - δ) := by
    apply (lt_div_iff₀ hgap).2
    linarith
  have hrone : (1 : ℝ) < r := hrecip.trans hr
  have hr2 : 2 ≤ r := by exact_mod_cast hrone
  have hrpos : 0 < r := by omega
  have hrR : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hδr : δ ≤ 1 - 1 / (r : ℝ) := by
    have hmul := (div_lt_iff₀ hgap).1 hr
    have hone : 1 / (r : ℝ) < 1 - δ := (div_lt_iff₀ hrR).2 (by nlinarith)
    linarith
  let D : ℕ := 1 + ∑ i : Fin m, (P i).degree
  have hD : 0 < D := by dsimp [D]; omega
  have hdegree : ∀ i : Fin m, (P i).degree ≤ D := by
    intro i
    have hi := Finset.single_le_sum
      (s := Finset.univ) (f := fun j : Fin m => (P j).degree)
      (fun j _ => Nat.zero_le ((P j).degree)) (Finset.mem_univ i)
    dsimp [D]
    omega
  obtain ⟨C, hC, k₀, hk₀, hcolors⟩ := hmain r m D hr2 hm hD
  obtain ⟨c, hc⟩ := hcolors P hdegree
  obtain ⟨e, he⟩ := exists_color_complement_upperDensity hrpos c
  have hdensity : UpperDensityAtLeast {n | c n ≠ e} δ := he.mono hδr
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  let k := max k₀ N
  have hk₀k : k₀ ≤ k := Nat.le_max_left _ _
  have hNk : N ≤ k := Nat.le_max_right _ _
  have hk : 2 ≤ k := hk₀.trans hk₀k
  obtain ⟨a, d, ha, hd, hdS, hAP⟩ := hS _ hdensity k hk
  have homit : OmitsColor c a d k := ⟨e, hAP⟩
  refine ⟨d, hd, hdS, ?_⟩
  intro i
  have hsize : C / ε < (k : ℝ) := hN.trans_le (by exact_mod_cast hNk)
  exact (hc a d k ha hd hk₀k homit i).trans_lt
    (polynomial_decay_lt hC hε hk (P i).degree_pos hsize)

/-- The relative count of `A` in `{1,...,N}`. At `N=0` it is zero. -/
def densityRatio (A : Set ℕ) (N : ℕ) : ℝ := by
  classical
  exact ((Finset.Icc 1 N).filter fun n => n ∈ A).card / (N : ℝ)

/-- The usual real upper asymptotic density. -/
def upperDensity (A : Set ℕ) : ℝ :=
  Filter.limsup (densityRatio A) Filter.atTop

theorem densityRatio_nonneg (A : Set ℕ) (N : ℕ) : 0 ≤ densityRatio A N := by
  unfold densityRatio
  positivity

theorem densityRatio_le_one (A : Set ℕ) (N : ℕ) : densityRatio A N ≤ 1 := by
  classical
  have hcount : ((Finset.Icc 1 N).filter fun n => n ∈ A).card ≤ N := by
    calc
      _ ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
      _ = N := by simp [Nat.card_Icc]
  by_cases hN : N = 0
  · simp [densityRatio, hN]
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.pos_of_ne_zero hN)
    apply (div_le_iff₀ hNpos).2
    simpa only [one_mul] using (show
      (((Finset.Icc 1 N).filter fun n => n ∈ A).card : ℝ) ≤ (N : ℝ) by
        exact_mod_cast hcount)

/-- The density predicate used in the theorem is equivalent to the standard
`limsup` inequality; this rules out a change of density notion in translation. -/
theorem upperDensityAtLeast_iff (A : Set ℕ) (δ : ℝ) :
    UpperDensityAtLeast A δ ↔ δ ≤ upperDensity A := by
  classical
  have hbounded : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (densityRatio A) :=
    Filter.isBoundedUnder_of ⟨1, densityRatio_le_one A⟩
  have hlower : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (densityRatio A) :=
    Filter.isBoundedUnder_of ⟨0, densityRatio_nonneg A⟩
  have hcobounded := hlower.isCoboundedUnder_le
  constructor
  · intro hA
    by_contra hnot
    have hlt : upperDensity A < δ := lt_of_not_ge hnot
    let ε := (δ - upperDensity A) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hfreq : ∃ᶠ N in Filter.atTop, δ - ε ≤ densityRatio A N := by
      apply Filter.frequently_atTop.2
      intro N₀
      obtain ⟨N, hN, hpos, hdensity⟩ := hA ε hε N₀
      exact ⟨N, hN, hdensity⟩
    have hlimsup := Filter.le_limsup_of_frequently_le hfreq hbounded
    change δ - ε ≤ upperDensity A at hlimsup
    dsimp [ε] at hlimsup
    linarith
  · intro hA ε hε N₀
    have hlt : δ - ε < upperDensity A := by linarith
    have hfreq := Filter.frequently_lt_of_lt_limsup hcobounded hlt
    obtain ⟨N, hN, hdensity⟩ := Filter.frequently_atTop.1 hfreq (max N₀ 1)
    refine ⟨N, (Nat.le_max_left _ _).trans hN, ?_, hdensity.le⟩
    omega

/-- Theorem 1.8 with the ordinary `limsup` definition of upper density visible
in the Szemeredi-largeness hypothesis. -/
theorem densityLarge_limsup_nilBohrRecurrent (hmain : PolychromaticApproximation)
    {S : Set ℕ} {δ : ℝ} (hδpos : 0 < δ) (hδone : δ < 1)
    (hS : ∀ A : Set ℕ, δ ≤ upperDensity A → ∀ k : ℕ, 2 ≤ k →
      ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
        ∀ j : ℕ, j < k → a + j * d ∈ A) : NilBohrRecurrent S := by
  apply densityLarge_nilBohrRecurrent hmain hδpos hδone
  intro A hA
  exact hS A ((upperDensityAtLeast_iff A δ).1 hA)

end NilBohr
