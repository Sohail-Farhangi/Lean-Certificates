module

public import PCoeff.IslandCount

/-! # The last run met by a nonempty window -/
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


theorem last_run (h : 0 < (occupied Q P b n).card) :
    ∃ i, touches Q P b n i ∧ (occupied Q P b n).card ≤ volume Q i ∧
      ∀ s, touches Q P b n s → s ≤ i := by
  let H := (Finset.range (b+n)).filter (touches Q P b n)
  have he (i) (hi : touches Q P b n i) : i ∈ H := by
    obtain ⟨j,hj,hon⟩ := hi
    have := early T i
    have := hon.1
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),j,hj,hon⟩
  obtain ⟨j,hj⟩ := card_pos.mp h
  obtain ⟨hn,i,hi⟩ := mem_occ.mp hj
  have hh : H.Nonempty := ⟨i,he i ⟨j,hn,hi⟩⟩
  have hm : ∀ s, touches Q P b n s → s ≤ H.max' hh := fun s hs ↦ le_max' H s (he s hs)
  exact ⟨_,(mem_filter.mp (max'_mem _ hh)).2,card_occ hm,hm⟩

theorem budget (n) : K * (occupied Q P 0 n).card ≤ n := by
  by_cases h : 0 < (occupied Q P 0 n).card
  · obtain ⟨i,⟨j,hj,hi⟩,hc,_⟩ := last_run T h
    have := (Nat.mul_le_mul (show K ≤ K+i+1 by omega) hc).trans (T.first i)
    have := hi.1
    omega
  simp [Nat.eq_zero_of_not_pos h]

end Islands

end PMix.Fixed
