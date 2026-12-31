module

public import PCoeff.BedRuns

/-! # Syndetic recurrence inside a single retained run -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open PMix.Schedule Finset Real
open scoped Classical
namespace Beds
variable {L D : ℕ → ℕ} {C : ℕ} {δ : ℝ} {R : Set (ℕ × ℕ)} {q p : ℕ × ℕ} {i j m n : ℕ}

variable {β : Type} {Q : ℕ → ℕ} (b : β) (Y : ℤ → β)


variable (T : Layout L δ C D R)
include T

theorem long (i t : ℕ) : ∃ q ∈ R, ∃ b, t ≤ b ∧ b + L i ≤ t + D i + 2*(C+3)*L i ∧
    start D q ≤ b ∧ b + L i ≤ start D q + L q.1 := by
  have hL := T.positive
  have hD := T.size
  have hg := T.growth
  have hrej := T.reject
  have hpos := hL i
  have hd := hD i
  rw [Nat.succ_mul] at hd
  obtain ⟨p,hp,hlo,hhi⟩ := candidate D i (t + (C+1)*L i) (by omega)
  have hex : ∃ q ∈ R, L i ≤ L q.1 ∧ ¬ Separated L D C p q := by
    by_cases h : p ∈ R
    · refine ⟨p,h,by rw [hp],?_⟩
      unfold Separated
      rw [hp]
      omega
    · obtain ⟨q,hq,hi,hc⟩ := hrej p h
      rw [hp] at hi
      have hl := hg _ _ hi
      exact ⟨q,hq,by omega,hc⟩
  obtain ⟨q,hq,hl,hc⟩ := hex
  unfold Separated at hc
  rw [hp, min_eq_left hl] at hc
  rw [Nat.succ_mul] at hlo hhi
  have hlen : 2*(C+3)*L i = 2*(C*L i) + 6*L i := by
    rw [Nat.mul_assoc, Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc 2 3]
  refine ⟨q,hq,max t (start D q),le_max_left _ _,?_,le_max_right _ _,by omega⟩
  rw [hlen]
  omega

end Beds

end PMix.Fixed
