module

public import PCoeff.IslandRuns

/-! # Placing the prescribed windows in the schedule -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Islands
open Finset PMix.Window PMix.Fixed.Beds
open scoped Classical
variable {Q P : ℕ → ℕ} {K b n m i j s : ℕ} {β : Type} (Y : ℤ → β)


def mid (Q P : ℕ → ℕ) (i : ℕ) := P i + Q i

def plan (Q P : ℕ → ℕ) (j : ℕ) : Option β :=
  if h : ∃ i, On Q P i j then some (Y ((j:ℤ) - mid Q P h.choose)) else none

def insertAt (Q P : ℕ → ℕ) (f : ℕ → β) (j : ℕ) := (plan Y Q P j).getD (f j)

theorem unplanned (h : Vacant Q P j) : plan Y Q P j = none := dite_eq_right h

theorem free_site (f : ℕ → β) (h : Vacant Q P j) : insertAt Y Q P f j = f j := by
  rw [insertAt,unplanned Y h]; rfl

theorem planned (T : Layout Q P K) (h : On Q P i j) :
    plan Y Q P j = some (Y ((j:ℤ)-mid Q P i)) := by
  have g : ∃ i, On Q P i j := ⟨i,h⟩
  rw [plan,dite_eq_left g,unique T g.choose_spec h]

theorem prescribed (T : Layout Q P K) (f : ℕ → β) (h : On Q P i j) :
    insertAt Y Q P f j = Y ((j:ℤ)-mid Q P i) := by
  rw [insertAt,planned Y T h]; rfl

end Islands

end PMix.Fixed
