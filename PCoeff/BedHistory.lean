module

public import PCoeff.BedCenter

/-! # Two-sided histories of a tape after inserting the target -/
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


def place (Q D : ℕ → ℕ) (R : Set (ℕ × ℕ)) (f : ℕ → β) (j : ℕ) :=
  (insertions b Y Q D R j).getD (f j)

def LimitAt (f : ℕ → β) (v : ℕ → ℕ) (Z : ℤ → β) :=
  Tendsto v atTop atTop ∧ ∀ t : ℤ, ∀ᶠ n : ℕ in atTop, f (((v n:ℤ)+t).toNat) = Z t

variable (T : Layout (length Q) δ C D R)

include T in
theorem realizes (f : ℕ → β) :
    LimitAt (place b Y Q D R f) (center Q D) Y := by
  refine ⟨goes_center T,fun t ↦ ?_⟩
  filter_upwards [centered b Y T t] with i hi
  rw [place,hi]; rfl

theorem translate (v : ℕ → ℕ) (h : Tendsto v atTop atTop) (t : ℤ) :
    Tendsto (fun n ↦ ((v n:ℤ)+t).toNat) atTop atTop := by
  refine tendsto_atTop.2 fun m ↦ ?_
  filter_upwards [h.eventually (eventually_ge_atTop (m+t.natAbs))] with i hi
  omega

end Beds

end PMix.Fixed
