module
public import Katznelson.Fibre

/-! A small-ball bound for a list of simultaneous tests, using the
same untouched rows in each test but different independent entries. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset Classical

variable {Λ ι τ : Type} [Fintype Λ] [DecidableEq Λ] [Fintype ι] {R N : ℕ}

def passesList (g : τ → (Λ → Bool) → ℝ) (R : ℕ) (S : Finset τ) :=
  univ.filter fun z => ∀ t ∈ S, |g t z| ≤ R

theorem mem_passes {g : τ → (Λ → Bool) → ℝ} {S : Finset τ} {z : Λ → Bool} :
    z ∈ passesList g R S ↔ ∀ t ∈ S, |g t z| ≤ R := by
  simp [passesList]

theorem list_bound (g : τ → (Λ → Bool) → ℝ) (e : τ → ι ↪ Λ)
    (hsize : (4*R+1)^2 * N ≤ Fintype.card ι / 2 + 1)
    (hup : ∀ t z, Rises (fun s => g t (put (e t) z s)))
    (hfree : ∀ t u, t ≠ u → ∀ z s, g u (put (e t) z s) = g u z)
    (S : Finset τ) :
    (passesList g R S).card ^ 2 * N^S.card ≤ (Fintype.card (Λ → Bool))^2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [passesList]
  | @insert t S ht ih =>
    have he := resample_bound (e t) (g t) R (hup t)
      (passesList g R (insert t S)) (passesList g R S)
      (fun z hz => (mem_filter.mp hz).2 t (mem_insert_self _ _)) (by
        intro z hz s
        refine mem_filter.mpr ⟨mem_univ _,fun u hu => ?_⟩
        rw [hfree t u (by rintro rfl; exact ht hu)]
        exact (mem_filter.mp hz).2 u (mem_insert_of_mem hu))
    have hu := resample_save hsize he
    rw [card_insert_of_notMem ht,pow_succ' N,← mul_assoc]
    exact (Nat.mul_le_mul_right _ hu).trans ih

theorem test_saving [Fintype τ] (g : τ → (Λ → Bool) → ℝ) (e : τ → ι ↪ Λ)
    (hsize : (4*R+1)^2 * N ≤ Fintype.card ι / 2 + 1)
    (hup : ∀ t z, Rises (fun s => g t (put (e t) z s)))
    (hfree : ∀ t u, t ≠ u → ∀ z s, g u (put (e t) z s) = g u z)
    (A : Finset (Λ → Bool)) (ha : ∀ z ∈ A, ∀ t, |g t z| ≤ R) :
    A.card ^ 2 * N^Fintype.card τ ≤ (Fintype.card (Λ → Bool))^2 := by
  classical
  have hb : A ⊆ passesList g R univ :=
    fun z hz => mem_passes.mpr (fun t _ => ha z hz t)
  have hu := list_bound g e hsize hup hfree univ
  rw [card_univ] at hu
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (card_le_card hb) 2)).trans hu

end Katznelson.FiniteRotation
end
