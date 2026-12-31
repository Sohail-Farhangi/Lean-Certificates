module

public import PCoeff.IslandThin
public import PCoeff.IslandLast

/-! # A nonsparse window has only one contributing run -/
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


theorem thick (hn : m * volume Q m ≤ n)
    (h : n < m * (occupied Q P b n).card) :
    ∃ i, m < i ∧ touches Q P b n i ∧ n < gap Q K i ∧
      ∀ s, touches Q P b n s → s = i := by
  have hp : 0 < (occupied Q P b n).card :=
    by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at h
  obtain ⟨i,hi,hc,hh⟩ := last_run T hp
  have hm : m < i := by
    by_contra! he
    exact h.not_ge ((Nat.mul_le_mul_left _ (hc.trans (vol_mono Q he))).trans hn)
  have hg := h.trans_le (Nat.mul_le_mul (show m ≤ K+i+1 by omega) hc)
  refine ⟨i,hm,hi,hg,?_⟩
  intro s hs
  have := hh s hs
  by_contra he
  have ha := T.apart s i (by omega)
  obtain ⟨j,hj,hj'⟩ := hs
  obtain ⟨k,hk,hk'⟩ := hi
  change n < gap Q K i at hg
  unfold On at hj' hk'
  omega

end Islands

end PMix.Fixed
