module

public import NilBohr.ComponentsDefs
public import Mathlib.Tactic.Group

/-!
# Polynomiality of a product of powers

The first difference of the word aⁿb⁻ⁿ is a conjugate of ab⁻¹.
Each further difference passes one step down the lower central series.
All the differences can be calculated in the ambient group.
-/

@[expose] public section
noncomputable section

namespace NilBohr.NilSystems.Components

open Function Subgroup
open scoped commutatorElement

variable {G : Type} [Group G]

/-- The displacement after n iterates, measured relative to the n-th
power of an element of the lattice. -/
def word (a b : G) (n : ℕ) := a ^ n * (b ^ n)⁻¹

theorem diff_word (a b : G) (n : ℕ) :
    diff (word a b) n = a ^ n * (a * b⁻¹) * (a ^ n)⁻¹ := by
  rw [diff, word, word, pow_succ, pow_succ' b, mul_inv_rev, mul_inv_rev, inv_inv]
  group

theorem iter_diff_word (a b : G) (k : ℕ) :
    ∃ c ∈ (⊤ : Subgroup G).lowerCentralSeries k,
      ∀ n, diff^[k+1] (word a b) n = a ^ n * c * (a ^ n)⁻¹ := by
  induction k with
  | zero => exact ⟨a * b⁻¹,mem_top _,diff_word a b⟩
  | succ k ih =>
    obtain ⟨c,hc,he⟩ := ih
    refine ⟨⁅a,c⁆,?_,fun n => ?_⟩
    · rw [lowerCentralSeries_succ, commutator_comm]
      exact commutator_mem_commutator (mem_top _) hc
    · rw [iterate_succ_apply',diff, he, he, pow_succ, commutatorElement_def]
      group

theorem polynomial_word [Group.IsNilpotent G] (a b : G) : PolynomialOrbit (word a b) := by
  obtain ⟨k,hk⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp
    (inferInstance : Group.IsNilpotent G)
  obtain ⟨c,hc,he⟩ := iter_diff_word a b k
  rw [hk,mem_bot] at hc
  refine ⟨k+1,fun n => ?_⟩
  rw [he,hc,mul_one,mul_inv_cancel]

/-- Polynomiality passes from an ambient group to a subgroup. -/
theorem polynomial_subgroup (H : Subgroup G) (f : ℕ → H)
    (hp : PolynomialOrbit (fun n => (f n : G))) : PolynomialOrbit f := by
  have he (k n : ℕ) :
      ((diff (G := H))^[k] f n : G) = diff^[k] (fun n => (f n : G)) n := by
    induction k generalizing n with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply',diff,diff]
      rw [Subgroup.coe_mul,Subgroup.coe_inv,ih,ih]
  obtain ⟨k,hk⟩ := hp
  exact ⟨k,fun n => Subtype.ext ((he k n).trans (hk n))⟩

/-- Every element of the word belongs to a fixed normal subgroup once
the one-step displacement does. -/
theorem word_mem (H : Subgroup G) [H.Normal] {a b : G} (h : a * b⁻¹ ∈ H) (n : ℕ) :
    word a b n ∈ H := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have hs : diff (word a b) n ∈ H := by
      rw [diff_word]
      exact (inferInstance : H.Normal).conj_mem _ h _
    rw [diff] at hs
    simpa only [inv_mul_cancel_right] using H.mul_mem hs ih

end NilBohr.NilSystems.Components
