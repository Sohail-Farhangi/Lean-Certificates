module

public import PCoeff.IslandInterval

/-! # Late runs have large incoming gaps -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Islands
open Finset PMix.Window PMix.Fixed.Beds
open scoped Classical
variable {Q P : ℕ → ℕ} {K b n m i j s : ℕ} {β : Type} (Y : ℤ → β)

variable {v : ℕ → ℕ} {f : ℕ → β} {Z : ℤ → β} {t : ℤ}


theorem ordinaryTail (hv : Tendsto v atTop atTop)
    (h : ∀ t : ℤ, ∀ᶠ n : ℕ in atTop, Vacant Q P ((v n:ℤ)+t).toNat) :
    freeTail Q P v 0 := by
  intro m
  apply Eventually.frequently
  filter_upwards [eventually_all.mpr fun j : Fin m ↦ h (0-m+j.val),
    hv.eventually (eventually_ge_atTop m)] with n hn hx j hj
  rw [show window v 0 m n + j = ((v n:ℤ)+(0-m+(⟨j,hj⟩:Fin m).val)).toNat by
    simp only [window]; omega]
  exact hn ⟨j,hj⟩

theorem late (T : Layout Q P K) (m : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ i, On Q P i j → m ≤ gap Q K i := by
  filter_upwards [eventually_ge_atTop (P m)] with j hj i hi
  by_cases hm : i < m
  · have := T.apart i m hm
    unfold On at hi; omega
  have := T.long i
  have := gap_ge Q K i
  omega

end Islands

end PMix.Fixed
