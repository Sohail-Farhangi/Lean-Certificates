module

public import PCoeff.IslandLayout

/-! # Runs and their intervening free sites -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Islands
open Finset PMix.Window PMix.Fixed.Beds
open scoped Classical
variable {Q P : ℕ → ℕ} {K b n m i j s : ℕ} {β : Type} (Y : ℤ → β)


def On (Q P : ℕ → ℕ) (i j : ℕ) := P i ≤ j ∧ j < P i + 2*Q i

def Vacant (Q P : ℕ → ℕ) (j : ℕ) := ¬ ∃ i, On Q P i j

theorem gap_ge (Q : ℕ → ℕ) (K i) : 2 * Q i ≤ gap Q K i := by
  exact (vol_ge Q i).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

variable (T : Layout Q P K)
include T

theorem early (i) : i < P i := by
  have := (gap_ge Q K i).trans (T.first i)
  have := T.long i
  omega

theorem unique (h : On Q P i s) (g : On Q P j s) : i = j := by
  unfold On at *
  rcases lt_trichotomy i j with l|l|l
  · have := T.apart i j l; omega
  · exact l
  have := T.apart j i l; omega

theorem before (h : j < P i) (l : P i ≤ j + gap Q K i) : Vacant Q P j := by
  rintro ⟨s,hs⟩
  unfold On at hs
  rcases lt_trichotomy i s with g|g|g
  · have := T.apart i s g; omega
  · subst s; omega
  have := T.apart s i g; omega

end Islands

end PMix.Fixed
