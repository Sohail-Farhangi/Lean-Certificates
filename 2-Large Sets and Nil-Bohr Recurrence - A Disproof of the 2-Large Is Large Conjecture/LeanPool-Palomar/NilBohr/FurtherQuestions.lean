module

public import NilBohr.Consequences

/-! # Upper density, finite colorings and largeness -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace NilBohr

/-- Szemeredi-largeness for every set of positive ordinary upper density. -/
def SzemerediLarge (S : Set ℕ) : Prop :=
  ∀ A : Set ℕ, 0 < upperDensity A → ∀ k : ℕ, 2 ≤ k →
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
      ∀ j : ℕ, j < k → a + j * d ∈ A

/-- Positive-density largeness supplies every fixed positive-density version. -/
theorem SzemerediLarge.densityLarge {S : Set ℕ} (hS : SzemerediLarge S)
    {η : ℝ} (hη : 0 < η) : DensityLarge S η := by
  intro A hA
  exact hS A (hη.trans_le ((upperDensityAtLeast_iff A η).1 hA))

/-- Equivalence with requiring every fixed-density threshold in `(0,1)`. -/
theorem szemerediLarge_iff_forall_densityLarge (S : Set ℕ) :
    SzemerediLarge S ↔ ∀ δ : ℝ, 0 < δ → δ < 1 → DensityLarge S δ := by
  constructor
  · intro hS δ hδ hδone
    exact hS.densityLarge hδ
  · intro hS A hA
    let δ := min (upperDensity A / 2) (1 / 2 : ℝ)
    have hδpos : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδone : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hδA : δ ≤ upperDensity A := (min_le_left _ _).trans (by linarith)
    exact hS δ hδpos hδone A ((upperDensityAtLeast_iff A δ).2 hδA)

private theorem finite_unbounded_choice {ι : Type*} [Fintype ι]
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

/-- A fixed color class has upper density at least the reciprocal of the
number of colors; the class is fixed along an unbounded sequence of intervals. -/
theorem exists_color_upperDensity {r : ℕ} (hr : 0 < r) (c : ℕ → Fin r) :
    ∃ e : Fin r, UpperDensityAtLeast {n | c n = e} (1 / (r : ℝ)) := by
  classical
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  let P : Fin r → ℕ → Prop := fun e n =>
    ((n : ℝ) + 1) / r ≤
      (((Finset.Icc 1 (n + 1)).filter fun x => c x = e).card : ℝ)
  have hall : ∀ n : ℕ, ∃ e : Fin r, P e n := by
    intro n
    let A := Finset.Icc 1 (n + 1)
    have hcard : A.card = n + 1 := by simp [A, Nat.card_Icc]
    have hnonempty : (Finset.univ : Finset (Fin r)).Nonempty :=
      ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    have havg : (Finset.univ : Finset (Fin r)).card • ((A.card : ℝ) / r) ≤
        (A.card : ℝ) := by
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by field_simp [ne_of_gt hrR])
    obtain ⟨e, _, he⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
      (s := A) (t := Finset.univ) (f := c)
      (b := (A.card : ℝ) / r) (fun _ _ => Finset.mem_univ _) hnonempty havg
    refine ⟨e, ?_⟩
    simpa only [P, hcard, Nat.cast_add, Nat.cast_one] using he
  obtain ⟨e, he⟩ := finite_unbounded_choice P hall
  refine ⟨e, ?_⟩
  intro ε hε N₀
  obtain ⟨n, hn, hPn⟩ := he N₀
  refine ⟨n + 1, by omega, by omega, ?_⟩
  have hnpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hfrac : 1 / (r : ℝ) ≤
      (((Finset.Icc 1 (n + 1)).filter fun x => c x = e).card : ℝ) /
        (n + 1 : ℕ) := by
    apply (le_div_iff₀ hnpos).2
    have heq : (1 / (r : ℝ)) * ((n + 1 : ℕ) : ℝ) = ((n : ℝ) + 1) / r := by
      push_cast
      ring
    rw [heq]
    exact hPn
  simp only [Set.mem_ofPred_eq]
  exact (sub_le_self _ hε.le).trans hfrac

/-- Largeness for every finite number of colors, with positive starts and steps. -/
def VanDerWaerdenLarge (S : Set ℕ) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ k : ℕ, 2 ≤ k → ∀ c : ℕ → Fin r,
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
      ∀ j : ℕ, j < k → c (a + j * d) = c a

/-- The standard implication used in the parenthetical conclusion of
Section 6: positive-density largeness implies finite-color largeness. -/
theorem SzemerediLarge.vanDerWaerdenLarge {S : Set ℕ} (hS : SzemerediLarge S) :
    VanDerWaerdenLarge S := by
  intro r hr k hk c
  obtain ⟨e, he⟩ := exists_color_upperDensity hr c
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hdensity : 0 < upperDensity {n | c n = e} :=
    (one_div_pos.mpr hrR).trans_le ((upperDensityAtLeast_iff _ _).1 he)
  obtain ⟨a, d, ha, hd, hdS, hAP⟩ := hS _ hdensity k hk
  have hstart : c a = e := by simpa using hAP 0 (by omega)
  exact ⟨a, d, ha, hd, hdS, fun j hj => (hAP j hj).trans hstart.symm⟩

end NilBohr
