module

public import PCoeff.BedFreq

/-! # Periodic runs persist on every limiting history -/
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


theorem FrequentNat.limit {V : Set β} {f : ℕ → β} {v : ℕ → ℕ} {Z : ℤ → β}
    (h : FrequentNat f V) (hh : LimitAt f v Z) : Frequent Z V := by
  intro m
  obtain ⟨B,hB⟩ := h m
  refine ⟨B,fun t ↦ ?_⟩
  have hl : ∀ᶠ n in atTop, ∀ i : Fin B, f (((v n:ℤ)+(t+i.val)).toNat) = Z (t+i.val) :=
    eventually_all.mpr fun i ↦ hh.2 (t+i.val)
  obtain ⟨n,hn,he⟩ := (hl.and (hh.1.eventually (eventually_ge_atTop t.natAbs))).exists
  obtain ⟨j,hj,a,ha,hu⟩ := hB (((v n:ℤ)+t).toNat)
  refine ⟨j,hj,a,ha,fun u h' ↦ ?_⟩
  have hi := hn ⟨j+u,by omega⟩
  simp only [Nat.cast_add,← add_assoc] at hi
  rw [← hi]
  exact (congrArg f (by omega)).trans (hu u h')

end Beds

end PMix.Fixed
