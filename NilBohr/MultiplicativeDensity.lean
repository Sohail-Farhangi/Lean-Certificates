module

public import NilBohr.GeneralDensity
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.PNat.Basic
public import Mathlib.Logic.Equiv.Prod

/-!
# The finite-test multiplicative translation-density formula

The density is `inf_F sup_d |{x∈F : x*d∈A}|/|F|`, where F ranges over
nonempty finite subsets of the POSITIVE integers and d is positive. Its
color-complement property is proved directly by finite product averaging.
The equivalence of this formula with invariant-mean or Følner formulations
of multiplicative upper Banach density is not assumed or proved here.
-/

@[expose] public section
noncomputable section

namespace NilBohr.MultiplicativeDensity

open GeneralDensity
open scoped BigOperators

abbrev Test := {F : Finset ℕ+ // F.Nonempty}

instance : Nonempty Test := ⟨⟨{1}, by simp⟩⟩

instance testNonempty (F : Test) : Nonempty ↥F.val := F.property.to_subtype

def testAverage (F : Test) (d : ℕ+) (A : Set ℕ) : ℝ := by
  classical
  exact 𝔼 x : ↥F.val, if ((x.val * d : ℕ+) : ℕ) ∈ A then 1 else 0

theorem testAverage_nonneg (F : Test) (d : ℕ+) (A : Set ℕ) :
    0 ≤ testAverage F d A := by
  apply Finset.expect_nonneg
  intro x hx
  split_ifs <;> norm_num

theorem testAverage_le_one (F : Test) (d : ℕ+) (A : Set ℕ) :
    testAverage F d A ≤ 1 := by
  apply Finset.expect_le Finset.univ_nonempty
  intro x hx
  split_ifs <;> norm_num

theorem testAverage_add_complement (F : Test) (d : ℕ+) (A : Set ℕ) :
    testAverage F d A + testAverage F d Aᶜ = 1 := by
  classical
  unfold testAverage
  rw [← Finset.expect_add_distrib]
  calc
    _ = 𝔼 _x : ↥F.val, (1 : ℝ) := by
      apply Finset.expect_congr rfl
      intro x hx
      simp only [Set.mem_compl_iff]
      split_ifs <;> norm_num
    _ = 1 := Fintype.expect_const 1

def testSup (F : Test) (A : Set ℕ) : ℝ := ⨆ d : ℕ+, testAverage F d A

theorem testAverage_le_sup (F : Test) (d : ℕ+) (A : Set ℕ) :
    testAverage F d A ≤ testSup F A := by
  exact le_ciSup (f := fun t : ℕ+ => testAverage F t A)
    ⟨1, by rintro _ ⟨t, rfl⟩; exact testAverage_le_one F t A⟩ d

theorem testSup_nonneg (F : Test) (A : Set ℕ) : 0 ≤ testSup F A :=
  (testAverage_nonneg F 1 A).trans (testAverage_le_sup F 1 A)

theorem testSup_le_one (F : Test) (A : Set ℕ) : testSup F A ≤ 1 :=
  ciSup_le (fun d => testAverage_le_one F d A)

/-- The finite-test translation-density formula on positive integers. -/
def translationDensity (A : Set ℕ) : ℝ := ⨅ F : Test, testSup F A

theorem expect_pi_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → Type*) [∀ i, Fintype (α i)] (e : ι) (f : (∀ i, α i) → ℝ) :
    (𝔼 ω : ∀ i, α i, f ω) =
      𝔼 y : ∀ j : {j // j ≠ e}, α j,
        𝔼 x : α e, f ((Equiv.piSplitAt e α).symm (x, y)) := by
  calc
    _ = 𝔼 p : α e × (∀ j : {j // j ≠ e}, α j),
        f ((Equiv.piSplitAt e α).symm p) :=
      Fintype.expect_equiv (Equiv.piSplitAt e α) f _
        (fun ω => congrArg f ((Equiv.piSplitAt e α).symm_apply_apply ω).symm)
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]

/-- Finite convolution prevents every color from occupying more than 1/r
in every multiplicative translate of its own test set. -/
theorem finite_product_complement {r : ℕ} (hr : 0 < r)
    (c : ℕ → Fin r) (F : Fin r → Test) :
    ∃ e : Fin r, ∃ d : ℕ+,
      1 - 1 / (r : ℝ) ≤ testAverage (F e) d {n | c n ≠ e} := by
  classical
  let α : Fin r → Type := fun e => ↥(F e).val
  let prod : (∀ e, α e) → ℕ+ := fun ω => ∏ e, (ω e).val
  let score : (∀ e, α e) → Fin r → ℝ :=
    fun ω e => if c (prod ω : ℕ) = e then 1 else 0
  by_contra! h
  have havg (e : Fin r) (d : ℕ+) :
      1 / (r : ℝ) < 𝔼 x : α e,
        (if c (((x.val * d : ℕ+) : ℕ)) = e then (1 : ℝ) else 0) := by
    have hsum := testAverage_add_complement (F e) d {n | c n ≠ e}
    have hlt := h e d
    simp only [testAverage, Set.mem_ofPred_eq, Set.mem_compl_iff, not_not] at hsum hlt
    linarith
  have hscore (e : Fin r) : 1 / (r : ℝ) < 𝔼 ω : ∀ e, α e, score ω e := by
    rw [expect_pi_split α e]
    have hinner (y : ∀ j : {j // j ≠ e}, α j) :
        1 / (r : ℝ) < 𝔼 x : α e,
          score ((Equiv.piSplitAt e α).symm (x, y)) e := by
      let d : ℕ+ := ∏ j : {j // j ≠ e}, (y j).val
      have hp (x : α e) :
          prod ((Equiv.piSplitAt e α).symm (x, y)) = x.val * d := by
        dsimp [prod, d]
        rw [Fintype.prod_eq_mul_prod_subtype_ne _ e]
        simp only [Equiv.piSplitAt, Equiv.coe_fn_symm_mk]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        simp [j.property]
      simpa only [score, hp] using havg e d
    apply Finset.lt_expect
    · intro y hy
      exact (hinner y).le
    · obtain ⟨y⟩ := (inferInstance : Nonempty (∀ j : {j // j ≠ e}, α j))
      exact ⟨y, Finset.mem_univ y, hinner y⟩
  have htotal : (∑ e : Fin r, 𝔼 ω : ∀ e, α e, score ω e) = 1 := by
    rw [← Finset.expect_sum_comm]
    have hs (ω : ∀ e, α e) : ∑ e : Fin r, score ω e = 1 := by
      simp [score]
    simp_rw [hs]
    exact Fintype.expect_const 1
  have hsum := Finset.sum_lt_sum_of_nonempty
    (s := (Finset.univ : Finset (Fin r)))
    ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun e _ => hscore e)
  rw [htotal] at hsum
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hone : (∑ _e : Fin r, 1 / (r : ℝ)) = 1 := by simp [hrR]
  rw [hone] at hsum
  exact (lt_irrefl (1 : ℝ)) hsum

theorem translationDensity_complementDensityProperty :
    ComplementDensityProperty translationDensity := by
  intro r hr c
  by_contra! h
  have hF : ∀ e : Fin r, ∃ F : Test,
      testSup F {n | c n ≠ e} < 1 - 1 / (r : ℝ) := by
    intro e
    exact exists_lt_of_ciInf_lt (h e)
  choose F hF using hF
  obtain ⟨e, d, he⟩ := finite_product_complement (by omega : 0 < r) c F
  exact (not_le_of_gt ((testAverage_le_sup (F e) d _).trans_lt (hF e))) he

theorem densityLargeFor_multiplicativeTranslation_nilBohrRecurrent
    {S : Set ℕ} {δ : ℝ} (hδpos : 0 < δ) (hδone : δ < 1)
    (hS : DensityLargeFor translationDensity S δ) : NilBohrRecurrent S :=
  densityLargeFor_nilBohrRecurrent translationDensity
    translationDensity_complementDensityProperty hδpos hδone hS

end NilBohr.MultiplicativeDensity
