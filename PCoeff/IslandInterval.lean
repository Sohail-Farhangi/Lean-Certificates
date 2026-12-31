module

public import PCoeff.IslandPlan

/-! # Past windows separated from both interfaces -/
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

def window (v : ℕ → ℕ) (t : ℤ) (m n : ℕ) := ((v n:ℤ)+t-m).toNat

theorem matched (h : LimitAt f v Z) (t : ℤ) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, j < m → f (window v t m n + j) = Z (t-m+j) := by
  filter_upwards [eventually_all.mpr fun j : Fin m ↦ h.2 (t-m+j.val),
    h.1.eventually (eventually_ge_atTop (t.natAbs+m))] with n hn hv j hj
  rw [show window v t m n + j = ((v n:ℤ) + (t-m+(⟨j,hj⟩:Fin m).val)).toNat by
    simp only [window]; omega]
  exact hn ⟨j,hj⟩

def freeTail (Q P v : ℕ → ℕ) (t : ℤ) :=
  ∀ m : ℕ, ∃ᶠ n : ℕ in atTop, ∀ j : ℕ, j < m → Vacant Q P (window v t m n + j)

def inTail (Q P v : ℕ → ℕ) (t : ℤ) :=
  ∀ m : ℕ, ∃ᶠ n : ℕ in atTop, ∃ i, On Q P i ((v n:ℤ)+t).toNat ∧
    P i + m ≤ ((v n:ℤ)+t).toNat

end Islands

end PMix.Fixed
