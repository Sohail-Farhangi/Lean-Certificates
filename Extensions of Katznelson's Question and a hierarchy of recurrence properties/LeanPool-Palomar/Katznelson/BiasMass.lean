module
public import Katznelson.BiasBound

/-! Union bound over all characters, with normalized probabilities cleared of denominators. -/
@[expose] public section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {Ω Λ : Type} [Fintype Λ]

theorem covering (A : Finset Ω) (z : Λ → Finset Ω) (p q : ℕ)
    (h : ∀ x ∈ A, ∃ i, x ∈ z i) (hsize : ∀ i, (z i).card * p ≤ q) :
    A.card * p ≤ Fintype.card Λ * q := by
  classical
  have he : A ⊆ univ.biUnion z := fun x hx => by
    obtain ⟨i,hi⟩ := h x hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  apply (Nat.mul_le_mul_right p ((card_le_card he).trans card_biUnion_le)).trans
  rw [sum_mul]
  simpa using sum_le_sum (s:=univ) (fun i _ => hsize i)

section
variable {I G : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [AddCommGroup G] [Fintype G]

theorem bias_mass (k t : ℕ) (ht : 0 < t) (A : Finset (I → G))
    (bad : ∀ z ∈ A, ¬ Bias z (1/(t:ℝ))) :
    A.card * (Fintype.card I)^k ≤ Fintype.card G * (t*k)^(2*k) * Fintype.card (I → G) := by
  classical
  let U (ψ : Dual G) := univ.filter fun z : I → G =>
    ψ ≠ 0 ∧ 1/(t:ℝ) < ‖eigen z ψ‖
  have hc (z : I → G) (hz : z ∈ A) : ∃ ψ, z ∈ U ψ := by
    have h := bad z hz
    unfold Bias at h
    push Not at h
    obtain ⟨ψ,hp,he⟩ := h
    exact ⟨ψ,mem_filter.mpr ⟨mem_univ _,hp,he⟩⟩
  rw [mul_assoc (Fintype.card G)]
  apply le_trans _ (Nat.mul_le_mul_right _ (AddChar.card_addChar_le (G:=G) (R:=ℂ)))
  apply covering _ _ _ _ hc
  intro ψ
  by_cases hp : ψ = 0
  · simp [U,hp]
  exact outliers hp k t ht _ (fun _ hz => (mem_filter.mp hz).2.2.le)
end

end Katznelson.Channels
end
