module

public import NilBohr.GeneralDensity
public import Mathlib.Data.Set.Finite.Basic

/-!
# Finite subadditivity does not imply the color-complement property

This formalizes footnote 2 of arXiv:2610.16605v4. The set function is zero
on finite sets, one on cofinite sets, and one half otherwise. It is normalized,
monotone, translation invariant and finitely subadditive, but every complement
of a residue class modulo `r ≥ 3` has value one half.
-/

@[expose] public section
noncomputable section

namespace NilBohr.DensityCounterexample

open GeneralDensity

def density (A : Set ℕ) : ℝ := by
  classical
  exact if A.Finite then 0 else if Aᶜ.Finite then 1 else 1 / 2

theorem density_nonneg (A : Set ℕ) : 0 ≤ density A := by
  unfold density
  split_ifs <;> norm_num

theorem density_le_one (A : Set ℕ) : density A ≤ 1 := by
  unfold density
  split_ifs <;> norm_num

@[simp] theorem density_empty : density ∅ = 0 := by simp [density]

@[simp] theorem density_univ : density Set.univ = 1 := by
  simp [density, Set.infinite_univ]

theorem density_eq_zero_of_finite {A : Set ℕ} (hA : A.Finite) : density A = 0 := by
  simp [density, hA]

theorem density_eq_half {A : Set ℕ} (hA : A.Infinite) (hAc : Aᶜ.Infinite) :
    density A = 1 / 2 := by simp [density, hA, hAc]

theorem density_half_le_of_infinite {A : Set ℕ} (hA : A.Infinite) :
    1 / 2 ≤ density A := by
  simp only [density, ite_eq_right hA]
  split_ifs <;> norm_num

theorem density_mono : Monotone density := by
  intro A B hAB
  by_cases hA : A.Finite
  · rw [density_eq_zero_of_finite hA]
    exact density_nonneg B
  have hB : ¬ B.Finite := fun h => hA (h.subset hAB)
  by_cases hAc : Aᶜ.Finite
  · have hBc : Bᶜ.Finite := hAc.subset (Set.compl_subset_compl.mpr hAB)
    simp [density, hA, hB, hAc, hBc]
  · rw [density_eq_half hA hAc]
    exact density_half_le_of_infinite hB

theorem finite_union_density {A : Set ℕ} (hA : A.Finite) (B : Set ℕ) :
    density (A ∪ B) = density B := by
  have hfinite : (A ∪ B).Finite ↔ B.Finite :=
    ⟨fun h => h.subset Set.subset_union_right, fun h => hA.union h⟩
  have hcofinite : (A ∪ B)ᶜ.Finite ↔ Bᶜ.Finite := by
    constructor
    · intro h
      apply (hA.union h).subset
      intro n hn
      by_cases hnA : n ∈ A
      · exact Or.inl hnA
      · exact Or.inr (by simpa using And.intro hnA hn)
    · intro h
      exact h.subset (Set.compl_subset_compl.mpr Set.subset_union_right)
  unfold density
  split_ifs <;> simp_all

theorem density_subadditive (A B : Set ℕ) : density (A ∪ B) ≤ density A + density B := by
  by_cases hA : A.Finite
  · rw [finite_union_density hA B, density_eq_zero_of_finite hA]
    simp
  by_cases hB : B.Finite
  · rw [Set.union_comm, finite_union_density hB A, density_eq_zero_of_finite hB]
    simp
  have h₁ := density_half_le_of_infinite hA
  have h₂ := density_half_le_of_infinite hB
  have h₃ := density_le_one (A ∪ B)
  linarith

/-- The binary inequality extends to every finite union, including the
empty union. -/
theorem density_finset_union_le {ι : Type*} (s : Finset ι) (A : ι → Set ℕ) :
    density (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, density (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.set_biUnion_insert, Finset.sum_insert hi]
    have h := density_subadditive (A i) (⋃ j ∈ s, A j)
    linarith

theorem finite_shift_preimage_iff (A : Set ℕ) (t : ℕ) :
    ((fun n => n + t) ⁻¹' A).Finite ↔ A.Finite := by
  constructor
  · intro h
    apply ((Set.finite_lt_nat t).union (h.image (fun n => n + t))).subset
    intro n hn
    by_cases hnt : n < t
    · exact Or.inl hnt
    · right
      refine ⟨n - t, ?_, Nat.sub_add_cancel (by omega)⟩
      change n - t + t ∈ A
      rwa [Nat.sub_add_cancel (by omega)]
  · intro h
    exact h.preimage (fun a ha b hb hab => Nat.add_right_cancel hab)

theorem density_shift_preimage (A : Set ℕ) (t : ℕ) :
    density ((fun n => n + t) ⁻¹' A) = density A := by
  have hcompl : ((fun n => n + t) ⁻¹' A)ᶜ = (fun n => n + t) ⁻¹' Aᶜ := rfl
  have hf := finite_shift_preimage_iff A t
  have hc := finite_shift_preimage_iff Aᶜ t
  unfold density
  split_ifs <;> simp_all

theorem density_translate (A : Set ℕ) (t : ℕ) :
    density ((fun n => n + t) '' A) = density A := by
  have h := density_shift_preimage ((fun n => n + t) '' A) t
  have hinj : Function.Injective (fun n : ℕ => n + t) :=
    fun a b hab => Nat.add_right_cancel hab
  simpa only [Set.preimage_image_eq A hinj] using h.symm

theorem residue_infinite (r e : ℕ) (hr : 0 < r) (he : e < r) :
    Set.Infinite {n : ℕ | n % r = e} := by
  have hinj : Function.Injective (fun n : ℕ => r * n + e) := by
    intro a b hab
    exact Nat.eq_of_mul_eq_mul_left hr (Nat.add_right_cancel hab)
  apply (Set.infinite_range_of_injective hinj).mono
  rintro n ⟨k, rfl⟩
  simp [Nat.add_mod, Nat.mod_eq_of_lt he]

theorem residue_complement_infinite (r e : ℕ) (hr : 2 ≤ r) (_he : e < r) :
    Set.Infinite {n : ℕ | n % r ≠ e} := by
  let e' := if e = 0 then 1 else 0
  have he' : e' < r := by dsimp [e']; split_ifs <;> omega
  have hne : e' ≠ e := by dsimp [e']; split_ifs <;> omega
  apply (residue_infinite r e' (by omega) he').mono
  intro n hn
  exact fun h => hne (hn.symm.trans h)

theorem residue_complement_density (r e : ℕ) (hr : 2 ≤ r) (he : e < r) :
    density {n : ℕ | n % r ≠ e} = 1 / 2 := by
  apply density_eq_half (residue_complement_infinite r e hr he)
  convert residue_infinite r e (by omega) he using 1
  ext n
  simp

def residueColoring (r : ℕ) (hr : 0 < r) (n : ℕ) : Fin r :=
  ⟨n % r, Nat.mod_lt n hr⟩

theorem residueColoring_complement_density (r : ℕ) (hr : 3 ≤ r) (e : Fin r) :
    density {n | residueColoring r (by omega) n ≠ e} = 1 / 2 ∧
      density {n | residueColoring r (by omega) n ≠ e} < 1 - 1 / (r : ℝ) := by
  have hset : {n | residueColoring r (by omega) n ≠ e} = {n : ℕ | n % r ≠ e.val} := by
    ext n
    simp only [Set.mem_ofPred_eq, ne_eq, Fin.ext_iff, residueColoring]
  rw [hset, residue_complement_density r e.val (by omega) e.isLt]
  refine ⟨rfl, ?_⟩
  have hrR : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hrecip : 1 / (r : ℝ) < 1 / 2 := (div_lt_iff₀ hrR).2 (by nlinarith)
  linarith

theorem not_complementDensityProperty : ¬ ComplementDensityProperty density := by
  intro h
  obtain ⟨e, he⟩ := h 3 (by omega) (residueColoring 3 (by omega))
  exact (not_le_of_gt (residueColoring_complement_density 3 (by omega) e).2) he

end NilBohr.DensityCounterexample
