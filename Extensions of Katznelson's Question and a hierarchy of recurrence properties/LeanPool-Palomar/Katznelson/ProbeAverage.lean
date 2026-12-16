module
public import Katznelson.ProbeBits

/-! Eliminating auxiliary switches by translation-averaging on a finite group. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {X B : Type} [AddCommGroup X] [Fintype X] [Fintype B] [Nonempty B]

theorem shift_bound (A : Finset X) (s : B → X) (W : ℕ)
    (h : ∀ x : X, ∀ D : Finset B, (∀ b ∈ D, x + s b ∈ A) →
      D.card ^ 2 * W ≤ (Fintype.card B)^2) :
    A.card ^ 2 * W ≤ (Fintype.card X)^2 := by
  classical
  let D (x : X) := univ.filter fun b => x + s b ∈ A
  have hs : ∑ x, (D x).card = Fintype.card B * A.card := by
    simp only [D,card_filter]
    rw [sum_comm]
    have hu (b : B) : ∑ x : X, (if x + s b ∈ A then 1 else 0 : ℕ) = A.card := by
      have he := Equiv.sum_comp (Equiv.addRight (s b)) (fun x : X => if x ∈ A then (1 : ℕ) else 0)
      exact he.trans (by rw [← card_filter]; simp)
    simp [hu]
  obtain ⟨x,hx⟩ : ∃ x : X, Fintype.card B * A.card ≤ Fintype.card X * (D x).card := by
    obtain ⟨x,_,hxm⟩ := exists_max_image univ (fun x => (D x).card) univ_nonempty
    refine ⟨x,?_⟩
    rw [← hs]
    simpa using sum_le_sum (s:=univ) hxm
  have hb := h x (D x) (fun b hb => (mem_filter.mp hb).2)
  have hm := Nat.mul_le_mul_right W (Nat.pow_le_pow_left hx 2)
  rw [mul_pow,mul_pow,mul_assoc,mul_assoc] at hm
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card B)^2 by positivity)
  exact hm.trans (by rw [mul_comm ((Fintype.card B)^2) ((Fintype.card X)^2)]
                     exact Nat.mul_le_mul_left _ hb)

end Katznelson.Probes
end
