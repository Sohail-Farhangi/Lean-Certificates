module

public import PCoeff.IslandCenter

/-! # Only translates of the distinguished history can contain exceptional letters -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Islands
open Finset PMix.Window PMix.Fixed.Beds
open scoped Classical
variable {Q P : ℕ → ℕ} {K b n m i j s : ℕ} {β : Type} (Y : ℤ → β)

variable (T : Layout Q P K)
include T

theorem classify {U : Set β} (hy : ∀ t : ℤ, t ≠ 0 → Y t ∈ U)
    {f : ℕ → β} (hf : ∀ j, f j ∈ U) {v : ℕ → ℕ} {Z : ℤ → β}
    (h : LimitAt (insertAt Y Q P f) v Z) :
    (∀ t, Z t ∈ U) ∨ ∃ s : ℤ, ∀ t : ℤ, Z t = Y (t-s) := by
  by_cases ho : ∀ t, Z t ∈ U
  · exact Or.inl ho
  push Not at ho
  obtain ⟨s,hs⟩ := ho
  right
  refine ⟨s,fun t ↦ ?_⟩
  have hm := (translate v h.1 s).eventually (around_center Y T (t-s))
  obtain ⟨n,hn,he,hz,hi⟩ := (hm.and ((h.2 s).and ((h.2 t).and
    (h.1.eventually (eventually_ge_atTop s.natAbs))))).exists
  let j := ((v n:ℤ)+s).toNat
  have hc : ∃ i, j = mid Q P i := by
    change insertAt Y Q P f j = Z s at he
    by_cases hj : ∃ i, On Q P i j
    · obtain ⟨i,hil⟩ := hj
      refine ⟨i,?_⟩
      rw [prescribed Y T f hil] at he
      by_contra hh
      exact hs (he ▸ hy _ (by omega))
    rw [free_site Y f hj] at he
    exact (hs (he ▸ hf j)).elim
  have ht := hn hc
  rw [show ((((v n:ℤ)+s).toNat:ℤ)+(t-s)).toNat = ((v n:ℤ)+t).toNat by omega] at ht
  rw [← hz,insertAt,ht]
  rfl


end Islands

end PMix.Fixed
