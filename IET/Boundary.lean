module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic.Linarith

/-!
# Cancelling both boundary layers
The backward coefficient at a given index acts on the forward coefficient space by a
linear functional. For matrices this is the trace pairing against the backward coefficient.
No finite-support hypothesis is imposed on the backward coefficients.
-/

@[expose] public section

noncomputable section

namespace IET.Boundary

open Finset

variable {Δ Γ Z M : Type*} [AddCommGroup Δ] [AddCommGroup Γ]
  [AddCommGroup M] [Module ℂ M]

/-- Formal coefficient pairing on the projected lattice. -/
def pair (π : Δ →+ Γ) (w : Δ → ℂ) (j : Γ → M →ₗ[ℂ] ℂ) (K : Δ → M) (u : Γ) : ℂ :=
  ∑ᶠ v, w v * j (u - π v) (K v)

theorem pair_shift (π : Δ →+ Γ) (w : Δ → ℂ) (hw : ∀ a b, w (a+b) = w a * w b)
    (j : Γ → M →ₗ[ℂ] ℂ) (K : Δ → M) (u : Γ) (a : Δ) :
    pair π w j (fun v ↦ K (v - a)) u = w a * pair π w j K (u - π a) := by
  unfold pair
  rw [← finsum_comp_equiv (Equiv.addLeft a), mul_finsum]
  congr 1
  funext v
  simp only [Equiv.coe_addLeft, add_sub_cancel_left, hw, map_add, sub_add_eq_sub_sub, mul_assoc]

/-- A relation over all shifts, not merely over distinct values of the shifted arrays. -/
theorem cancel [Module.Finite ℂ M] (A E : Finset Δ) (K : Δ → M)
    (hc : E.card * Module.finrank ℂ M < A.card) :
    ∃ c : Δ → ℂ, Function.support c ⊆ (A : Set Δ) ∧ c ≠ 0 ∧
      ∀ v ∈ E, ∑ a ∈ A, c a • K (v-a) = 0 := by
  classical
  let f : A → (E → M) := fun a v ↦ K (v.val - a.val)
  have h : ¬ LinearIndependent ℂ f := by
    intro hf
    have hle := hf.fintype_card_le_finrank
    rw [Module.finrank_pi_fintype] at hle
    simp only [Fintype.card_coe, sum_const, card_univ, smul_eq_mul] at hle
    exact hc.not_ge hle
  obtain ⟨c, hsum, a, hne⟩ := Fintype.not_linearIndependent_iff.mp h
  let d : Δ → ℂ := Subtype.val.extend c 0
  have hd (b : A) : d b = c b := Subtype.val_injective.extend_apply c _ b
  refine ⟨d, ?_, ?_, ?_⟩
  · intro b hb
    by_contra hba
    apply hb
    apply Function.extend_apply'
    rintro ⟨⟨x,hx⟩,rfl⟩
    exact hba hx
  · intro heq
    apply hne
    rw [← hd, heq]
    rfl
  · intro v hv
    rw [← Finset.sum_finset_coe]
    have ev := congrFun hsum (⟨v,hv⟩ : E)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, f] at ev
    convert! ev using 1
    exact Finset.sum_congr rfl fun b _ ↦ by rw [hd]

variable [DecidableEq Γ]

/-- The scalar array specializes to a sum over all lifts. Multiple lifts need not be distinct
in the quotient. -/
def project (π : Δ →+ Γ) (w : Δ → ℂ) (q : Δ → ℂ) (u : Γ) : ℂ :=
  ∑ᶠ a, q a * (w a * if u - π a = 0 then 1 else 0)

/-- A finite cross-section of shifts with more variables than boundary constraints suffices.
The coefficient arrays are chosen *once*, independently of any family of good twists. -/
theorem truncate [Module.Finite ℂ M]
    (π : Δ →+ Γ) (r : Γ →+ ℝ) (K : Δ → M) (H R : ℝ)
    (A B : Finset Δ)
    (ha : ∀ a ∈ A, |r (π a)| ≤ R - H)
    (hb : ∀ a ∈ A, ∀ v, |r (π v)| ≤ R → K (v - a) ≠ 0 → v ∈ B)
    (hcard : #{v ∈ B | R - 2 * H ≤ |r (π v)|} * Module.finrank ℂ M < A.card) :
    ∃ (P : Δ → M) (q : Δ → ℂ), Function.support P ⊆ (B : Set Δ) ∧
      Function.support q ⊆ (A : Set Δ) ∧ q ≠ 0 ∧
      ∀ (w : Δ → ℂ) (j : Γ → M →ₗ[ℂ] ℂ), (∀ a b, w (a+b) = w a * w b) →
        (∀ t, j t ≠ 0 → |r t| ≤ H) →
        (∀ t, pair π w j K t = if t = 0 then 1 else 0) →
        ∀ u, pair π w j P u = project π w q u := by
  classical
  obtain ⟨q, hq, hne, hboundary⟩ := cancel A _ K hcard
  let P := fun v ↦ if |r (π v)| ≤ R then ∑ a ∈ A, q a • K (v-a) else 0
  have hp : Function.support P ⊆ (B : Set Δ) := by
    intro v hv
    change P v ≠ 0 at hv
    by_contra h
    apply hv
    unfold P
    split
    · rename_i hle
      apply sum_eq_zero
      intro a ha'
      have hk : K (v-a) = 0 := by
        by_contra hk
        exact h (hb a ha' v hle hk)
      rw [hk, smul_zero]
    · rfl
  refine ⟨P, q, hp, hq, hne, ?_⟩
  intro w j hw hj hdelta u
  have near (v : Δ) (hv : j (u - π v) ≠ 0) :
      |r u - r (π v)| ≤ H := by simpa only [map_sub] using hj _ hv
  have hp' : pair π w j P u = ∑ v ∈ B, w v * j (u - π v) (P v) := by
    apply finsum_eq_sum_of_support_subset
    intro v hv
    apply hp
    intro hz
    apply hv
    change P v = 0 at hz
    simp [hz]
  have hq' : project π w q u =
      ∑ a ∈ A, q a * (w a * if u - π a = 0 then 1 else 0) := by
    apply finsum_eq_sum_of_support_subset
    intro a hav
    apply hq
    intro hz
    apply hav
    change q a = 0 at hz
    simp [hz]
  rw [hp', hq']
  by_cases hu : |r u| ≤ R - H
  · have hle (v : Δ) (hv : j (u - π v) ≠ 0) : |r (π v)| ≤ R := by
      have hh := abs_le.mp (near v hv)
      have uu := abs_le.mp hu
      apply abs_le.mpr
      constructor <;> linarith
    calc
      _ = ∑ v ∈ B, ∑ a ∈ A, q a * (w v * j (u - π v) (K (v-a))) := by
        apply sum_congr rfl
        intro v _
        by_cases hv : j (u - π v) = 0
        · simp [hv]
        simp only [P, hle v hv, ite_true, map_sum, map_smul, smul_eq_mul, mul_sum]
        exact sum_congr rfl fun a _ ↦ mul_left_comm (w v) (q a) _
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro a ha'
        rw [← mul_sum, ← hdelta, ← pair_shift π w hw j K]
        congr 1
        symm
        apply finsum_eq_sum_of_support_subset
        intro v hv
        have hj' : j (u - π v) ≠ 0 := fun h ↦ hv (by simp [h])
        exact hb a ha' v (hle v hj') (fun h ↦ hv (by simp [h]))
  · trans 0
    · apply sum_eq_zero
      intro v hv
      by_cases hj' : j (u - π v) = 0
      · simp [hj']
      have hlow : R - 2 * H ≤ |r (π v)| := by
        by_contra hx
        replace hx := lt_of_not_ge hx
        apply hu
        have hh := abs_le.mp (near v hj')
        have uu := abs_lt.mp hx
        apply abs_le.mpr
        constructor <;> linarith
      have hz : P v = 0 := by
        unfold P
        rw [hboundary v (mem_filter.mpr ⟨hv, hlow⟩), ite_self]
      simp [hz]
    · symm
      apply sum_eq_zero
      intro a ha'
      have hz : u - π a ≠ 0 := fun h ↦ hu ((sub_eq_zero.mp h).symm ▸ ha a ha')
      simp [hz]

end IET.Boundary

end
