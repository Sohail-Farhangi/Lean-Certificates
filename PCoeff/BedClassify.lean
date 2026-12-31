module

public import PCoeff.BedHistory
public import PCoeff.BedAround

/-! # The target is the only source of special limits -/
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


variable (T : Layout (length Q) δ C D R)

include T in
theorem classify {U : Set β} (hb : b ∈ U) (hy : ∀ t : ℤ, t ≠ 0 → Y t ∈ U)
    {f : ℕ → β} (hf : ∀ j, f j ∈ U) {v : ℕ → ℕ} {Z : ℤ → β}
    (h : LimitAt (place b Y Q D R f) v Z) :
    (∀ t, Z t ∈ U) ∨ ∃ s : ℤ, ∀ t : ℤ, Z t = Y (t-s) := by
  by_cases ho : ∀ t, Z t ∈ U
  · exact Or.inl ho
  push Not at ho
  obtain ⟨s,hs⟩ := ho
  right
  refine ⟨s,fun t ↦ ?_⟩
  have hm := (translate v h.1 s).eventually (around_center b Y T (t-s))
  obtain ⟨n,hn,he,hz,hi⟩ := (hm.and ((h.2 s).and ((h.2 t).and
    (h.1.eventually (eventually_ge_atTop s.natAbs))))).exists
  let j := ((v n:ℤ)+s).toNat
  have hc : ∃ i, j = center Q D i := by
    unfold place at he
    change (insertions b Y Q D R j).getD (f j) = Z s at he
    rcases alternatives b Y Q D R hb hy j with h0 | ⟨a,ha,h0⟩ | h0
    · rw [h0] at he
      exact (hs (he ▸ (show (none : Option β).getD (f j) ∈ U from hf j))).elim
    · rw [h0] at he
      exact (hs (he ▸ (show (some a).getD (f j) ∈ U from ha))).elim
    exact h0
  have ht := hn hc
  rw [show ((((v n:ℤ)+s).toNat:ℤ)+(t-s)).toNat = ((v n:ℤ)+t).toNat by omega] at ht
  rw [← hz,place,ht]
  rfl

end Beds

end PMix.Fixed
