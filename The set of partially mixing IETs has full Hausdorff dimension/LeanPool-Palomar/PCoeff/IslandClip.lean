module

public import PCoeff.IslandLast

/-! # The overlap with the sole run inside a nonsparse window -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Islands
open Finset PMix.Window PMix.Fixed.Beds
open scoped Classical
variable {Q P : ℕ → ℕ} {K b n m i j s : ℕ} {β : Type} (Y : ℤ → β)


structure Slice (Q P : ℕ → ℕ) (K b n i m : ℕ) : Prop where
  pos : 0 < m
  fits : (P i - b) + m ≤ n
  room : (b - P i) + m ≤ 2 * Q i
  gap_lt : n < gap Q K i
  card : m = (occupied Q P b n).card

theorem clip (ht : touches Q P b n i) (hg : n < gap Q K i)
    (hs : ∀ s, touches Q P b n s → s = i) :
    ∃ m, Slice Q P K b n i m := by
  let w := occupied Q P b n
  obtain ⟨j,hj,hi⟩ := ht
  have h : w.Nonempty := ⟨j,mem_occ.mpr ⟨hj,i,hi⟩⟩
  have hh (r) (hr : r ∈ w) : r < n ∧ On Q P i (b+r) := by
    obtain ⟨ha,s,hb⟩ := mem_occ.mp hr
    rw [hs s ⟨r,ha,hb⟩] at hb
    exact ⟨ha,hb⟩
  refine ⟨w.card,card_pos.mpr h,?_,?_,hg,rfl⟩
  · have he : w ⊆ Finset.Ico (P i - b) n := by
      intro r hr
      obtain ⟨hr,ha,_⟩ := hh r hr
      exact mem_Ico.mpr (by omega)
    have := Finset.card_le_card he
    rw [Nat.card_Ico] at this
    unfold On at hi; omega
  have he : w ⊆ Finset.Ico (P i - b) (P i + 2*Q i - b) := by
    intro r hr
    obtain ⟨_,ha,hb⟩ := hh r hr
    exact mem_Ico.mpr (by omega)
  have := Finset.card_le_card he
  rw [Nat.card_Ico] at this
  unfold On at hi; omega

end Islands

end PMix.Fixed
