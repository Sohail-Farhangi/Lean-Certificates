module

public import PCoeff.BedHistory
public import PCoeff.MixedSparse

/-! # Single-copy schedules with progressively larger free gaps -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Islands
open Finset PMix.Window PMix.Fixed.Beds
open scoped Classical
variable {Q P : ℕ → ℕ} {K b n m i j s : ℕ} {β : Type} (Y : ℤ → β)


def volume (Q : ℕ → ℕ) (i : ℕ) := ∑ t ∈ Finset.range (i+1), 2 * Q t

theorem vol_ge (Q : ℕ → ℕ) (i) : 2 * Q i ≤ volume Q i :=
  single_le_sum (f := fun t ↦ 2 * Q t) (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self i))

def gap (Q : ℕ → ℕ) (K i : ℕ) := (K+i+1) * volume Q i

structure Layout (Q P : ℕ → ℕ) (K : ℕ) : Prop where
  long : ∀ i, i < Q i
  first : ∀ i, gap Q K i ≤ P i
  apart : ∀ i j, i < j → P i + 2*Q i + gap Q K j ≤ P j

theorem arrange (hl : ∀ i, i < Q i) (K : ℕ) : ∃ P, Layout Q P K := by
  let P : ℕ → ℕ := Nat.rec (gap Q K 0) fun i z ↦ z + 2*Q i + gap Q K (i+1)
  have he (i) : P (i+1) = P i + 2*Q i + gap Q K (i+1) := rfl
  have hm : Monotone (fun i ↦ P i + 2*Q i) :=
    monotone_nat_of_le_succ fun i ↦ by rw [he]; omega
  refine ⟨P,hl,?_,?_⟩
  · rintro (_|i)
    · exact le_rfl
    rw [he]; omega
  rintro i (_|j) hij
  · omega
  rw [he]
  exact Nat.add_le_add_right (hm (Nat.le_of_lt_succ hij)) _

end Islands

end PMix.Fixed
