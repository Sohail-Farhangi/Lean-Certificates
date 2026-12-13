module

public import Szemeredi.AppendixPacking

/-!
# Completing the packing to a probability with exact marginals

Project the packing density to its top interaction by subtracting the
fiber means in succession.  Every fiber of the resulting function has
mean zero.  Since the packing has all fiber means bounded by one, the
negative part is uniformly bounded.  This eliminates the need for an
absolute continuity variant of the support theorem in the removal proof.
-/
@[expose] public section
noncomputable section
open Set
open scoped BigOperators
namespace Szemeredi.Simplex

section
variable {I V : Type*} [DecidableEq I] [Fintype V] [Nonempty V]

omit [Nonempty V] in
def refresh (i : I) (f : (I → V) → ℝ) (x : I → V) :=
  𝔼 v, f (Function.update x i v)

omit [Nonempty V] in
def contrast : List I → ((I → V) → ℝ) → (I → V) → ℝ
  | [], f => f
  | i :: l, f => fun x => contrast l f x - refresh i (contrast l f) x

theorem refresh_contrast (l : List I) (f : (I → V) → ℝ) (i : I) (hi : i ∈ l) (x) :
    refresh i (contrast l f) x = 0 := by
  induction l generalizing x with
  | nil => simp at hi
  | cons j l ih =>
    rw [contrast,refresh,Finset.expect_sub_distrib]
    change refresh i (contrast l f) x - refresh i (refresh j (contrast l f)) x = 0
    by_cases h : i = j
    · subst j
      simp [refresh,Function.update_idem]
    have he : refresh i (refresh j (contrast l f)) x = refresh j (refresh i (contrast l f)) x := by
      unfold refresh
      rw [Finset.expect_comm]
      simp only [Function.update_comm h]
    rw [he]
    have hz := ih ((List.mem_cons.mp hi).resolve_left h)
    rw [hz,refresh]
    simp [hz]

theorem contrast_bound (l : List I) (f : (I → V) → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hc : ∀ i x, refresh i f x ≤ 1) (x) :
    f x + 1 - 2^l.length ≤ contrast l f x ∧ contrast l f x ≤ f x + 2^l.length - 1 := by
  induction l generalizing x with
  | nil => simp [contrast]
  | cons i l ih =>
    have hl : 1 - 2^l.length ≤ refresh i (contrast l f) x := by
      refine Finset.le_expect Finset.univ_nonempty fun v _ => ?_
      linarith [(ih (Function.update x i v)).1,hf (Function.update x i v)]
    have hu : refresh i (contrast l f) x ≤ 2^l.length := by
      calc
        _ ≤ 𝔼 v, (f (Function.update x i v) + 2^l.length - 1) :=
          Finset.expect_le_expect fun v _ => (ih (Function.update x i v)).2
        _ ≤ _ := by
          rw [Finset.expect_sub_distrib,Finset.expect_add_distrib,Fintype.expect_const,
            Fintype.expect_const]
          change refresh i f x + 2^l.length - 1 ≤ 2^l.length
          linarith [hc i x]
    rw [contrast,List.length_cons,pow_succ]
    constructor <;> linarith [ih x]
end

theorem balanced_witness {k : ℕ} (H : Graph k) :
    ∃ W : Tuple H → ℝ, (∀ x, 0 ≤ W x) ∧
      (∀ i x, (𝔼 v, W (Function.update x i v)) = 1) ∧
      d H / ((k:ℝ)+1) / 2^(k+1) ≤ 𝔼 x, W x * flag (x ∈ simplices H) := by
  classical
  have : NeZero H.n := ⟨H.hn.ne'⟩
  obtain ⟨P,hp,hc⟩ := packing_exists H
  let l := (Finset.univ : Finset (Fin (k+1))).toList
  let f := packed H P
  let W := fun x => 1 + contrast l f x / 2^(k+1)
  have hlo (x) : f x / 2^(k+1) ≤ W x := by
    have h := (contrast_bound l f (packed_nonneg H P) (packed_fiber H hp) x).1
    have hlen : l.length = k+1 := by simp [l]
    rw [hlen] at h
    unfold W
    rw [← sub_le_iff_le_add, ← sub_div,div_le_iff₀ (by positivity)]
    linarith
  have hn (x) : 0 ≤ f x / 2^(k+1) := div_nonneg (packed_nonneg H P _) (by positivity)
  refine ⟨W,fun x => (hn x).trans (hlo x),?_,?_⟩
  · intro i x
    unfold W
    rw [Finset.expect_add_distrib,Fintype.expect_const,← Finset.expect_div,
      show (𝔼 v, contrast l f (Function.update x i v)) = 0 from
        refresh_contrast l f i (by simp [l]) x,zero_div,add_zero]
  refine le_trans (div_le_div_of_nonneg_right (packed_average H hc) (by positivity)) ?_
  rw [Finset.expect_div]
  refine Finset.expect_le_expect fun x _ => ?_
  by_cases h : x ∈ simplices H
  · rw [flag_true h,mul_one]
    exact hlo x
  rw [packed_support H hp x h,flag_false h,mul_zero,zero_div]

end Szemeredi.Simplex
