module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Push

/-!
# Grouping the sparse correction terms (§3)

A bounded number of powers with coefficients in a finite alphabet can be
regrouped, on a subsequence, into a fixed number of powers whose exponents
separate. Each new exponent is one of the original exponents. We keep zero
coefficients, so cancellation inside a group presents no exception.
-/

@[expose] public section
noncomputable section

open Finset Filter

namespace PMix.Rounding

variable {K : Type*} [Field K]

/-- A subsequence on which the sparse sum has fixed coefficients and all
distinct positions separate. The exponent convention matches `trace_sparse`. -/
def Grouped (β : K) (B : ℕ) (J : ℕ → Finset ℕ) (z : ℕ → ℕ → K) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : ℕ, h ≤ B ∧
    ∃ (t : ℕ → Fin h → ℕ) (c : Fin h → K),
      (∀ n i, t n i ∈ J (φ n)) ∧ (∀ n, StrictMono (t n)) ∧
      (∀ i j, i < j → Tendsto (fun n ↦ t n j - t n i) atTop atTop) ∧
      (∀ n, ∑ j ∈ J (φ n), β⁻¹ ^ (j+1) * z (φ n) j =
        ∑ i, β⁻¹ ^ (t n i+1) * c i)

private theorem constant_subseq {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ c : α, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, f (φ n) = c := by
  have he : ∃ᶠ n in atTop, ∃ c, f n = c :=
    (Eventually.of_forall fun n ↦ ⟨f n, rfl⟩).frequently
  obtain ⟨c, hc⟩ := frequently_exists.mp he
  exact ⟨c, extraction_of_frequently_atTop hc⟩

private theorem group_of_separated (β : K) {B : ℕ} (J : ℕ → Finset ℕ)
    (z : ℕ → ℕ → K) (hJ : ∀ n, (J n).card ≤ B) {U : Set K} (hU : U.Finite)
    (hz : ∀ n, ∀ j ∈ J n, z n j ∈ U)
    (hsep : ∀ M : ℕ, ∀ᶠ n in atTop, ∀ i ∈ J n, ∀ j ∈ J n, i < j → M ≤ j - i) :
    Grouped β B J z := by
  let : Fintype U := hU.fintype
  obtain ⟨h, ψ, hψ, hc⟩ := constant_subseq (fun n ↦
    (⟨(J n).card, Nat.lt_succ_of_le (hJ n)⟩ : Fin (B+1)))
  have hsize : ∀ n, (J (ψ n)).card = h.val := fun n ↦ congrArg Fin.val (hc n)
  let e (n : ℕ) := (J (ψ n)).orderEmbOfFin (hsize n)
  have he (n : ℕ) (i : Fin h.val) : e n i ∈ J (ψ n) := orderEmbOfFin_mem _ _ _
  let val (n : ℕ) (i : Fin h.val) : U := ⟨z (ψ n) (e n i), hz _ _ (he n i)⟩
  obtain ⟨c, χ, hχ, hval⟩ := constant_subseq val
  refine ⟨ψ ∘ χ, hψ.comp hχ, h.val, Nat.le_of_lt_succ h.isLt,
    fun n i ↦ e (χ n) i, fun i ↦ (c i).val, fun n i ↦ he _ i,
    fun n ↦ (e (χ n)).strictMono, ?_, ?_⟩
  · intro i j hij
    apply tendsto_atTop.2
    intro M
    exact ((hψ.comp hχ).tendsto_atTop.eventually (hsep M)).mono fun n hn ↦
      hn _ (he (χ n) i) _ (he (χ n) j) ((e (χ n)).strictMono hij)
  · intro n
    have him : univ.image (e (χ n)) = J ((ψ ∘ χ) n) := image_orderEmbOfFin_univ _ _
    rw [← him, sum_image (e (χ n)).injective.injOn]
    apply sum_congr rfl
    intro i _
    exact congrArg (fun x : U ↦ β⁻¹ ^ (e (χ n) i + 1) * x.val) (congrFun (hval n) i)

/-- Move the term at `b` into the coefficient at `a`. -/
private theorem merge_sum (β : K) (S : Finset ℕ) (z : ℕ → K) {a b : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) :
    ∑ j ∈ S, β⁻¹ ^ (j+1) * z j =
      ∑ j ∈ S.erase b, β⁻¹ ^ (j+1) *
        (if j = a then z j + β⁻¹ ^ (b-a) * z b else z j) := by
  have ha' : a ∈ S.erase b := mem_erase.mpr ⟨hab.ne, ha⟩
  have hp : β⁻¹ ^ (b+1) = β⁻¹ ^ (a+1) * β⁻¹ ^ (b-a) := by
    rw [← pow_add, show a+1+(b-a) = b+1 by omega]
  rw [← add_sum_erase S _ hb, ← add_sum_erase (S.erase b) _ ha',
    ← add_sum_erase (S.erase b) (fun j ↦ β⁻¹ ^ (j+1) *
      (if j = a then z j + β⁻¹ ^ (b-a) * z b else z j)) ha']
  rw [ite_eq_left rfl, mul_add, ← mul_assoc, ← hp, add_left_comm, ← add_assoc]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [ite_eq_right (mem_erase.mp hj).1]

/-- Extract a subsequence of sums with uniformly bounded support and a finite
coefficient alphabet. If a bounded gap recurs, merge one such pair along a
subsequence. The alphabet stays finite since the gap is uniformly bounded;
the support bound decreases. Otherwise the positions already separate. -/
theorem group_gaps (β : K) {B : ℕ} (J : ℕ → Finset ℕ) (z : ℕ → ℕ → K)
    (hJ : ∀ n, (J n).card ≤ B) {U : Set K} (hU : U.Finite)
    (hz : ∀ n, ∀ j ∈ J n, z n j ∈ U) : Grouped β B J z := by
  induction B generalizing J z U with
  | zero =>
    apply group_of_separated β J z hJ hU hz
    intro M
    apply Eventually.of_forall
    intro n i hi
    have hzero : J n = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (hJ n))
    simp [hzero] at hi
  | succ B ih =>
    by_cases hsep : ∀ M : ℕ, ∀ᶠ n in atTop, ∀ i ∈ J n, ∀ j ∈ J n, i < j → M ≤ j - i
    · exact group_of_separated β J z hJ hU hz hsep
    obtain ⟨M, hM⟩ := not_forall.mp hsep
    have hpair : ∃ᶠ n in atTop, ∃ a b : ℕ, a ∈ J n ∧ b ∈ J n ∧ a < b ∧ b - a < M := by
      apply (not_eventually.mp hM).mono
      intro n hn
      push Not at hn
      obtain ⟨a, ha, b, hb, hab, hr⟩ := hn
      exact ⟨a, b, ha, hb, hab, hr⟩
    obtain ⟨ψ, hψ, hgood⟩ := extraction_of_frequently_atTop hpair
    choose a b ha hb hab hr using hgood
    let J' n := (J (ψ n)).erase (b n)
    let z' n j := if j = a n then z (ψ n) j + β⁻¹ ^ (b n - a n) * z (ψ n) (b n)
      else z (ψ n) j
    have hcard (n : ℕ) : (J' n).card ≤ B := by
      unfold J'
      rw [card_erase_of_mem (hb n)]
      have := hJ (ψ n)
      omega
    let : Fintype U := hU.fintype
    let combine : U × U × Fin M → K := fun p ↦ p.1.val + β⁻¹ ^ p.2.2.val * p.2.1.val
    have hfinite : (U ∪ Set.range combine).Finite := hU.union (Set.finite_range combine)
    have hz' (n : ℕ) (j : ℕ) (hj : j ∈ J' n) : z' n j ∈ U ∪ Set.range combine := by
      have hx := hz (ψ n) j (mem_of_mem_erase hj)
      unfold z'
      split
      · exact Or.inr ⟨(⟨_, hx⟩, ⟨_, hz _ _ (hb n)⟩, ⟨_, hr n⟩), rfl⟩
      · exact Or.inl hx
    obtain ⟨χ, hχ, h, hh, t, c, ht, hm, hg, hs⟩ := ih J' z' hcard hfinite hz'
    refine ⟨ψ ∘ χ, hψ.comp hχ, h, Nat.le_succ_of_le hh, t, c,
      fun n i ↦ mem_of_mem_erase (ht n i), hm, hg, ?_⟩
    intro n
    exact (merge_sum β _ (z (ψ (χ n))) (ha (χ n)) (hb (χ n)) (hab (χ n))).trans (hs n)

end PMix.Rounding
