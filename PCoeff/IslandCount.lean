module

public import PCoeff.IslandPlan

/-! # Counting the prescribed sites contributed by each run -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Islands
open Finset PMix.Window PMix.Fixed.Beds
open scoped Classical
variable {Q P : ℕ → ℕ} {K b n m i j s : ℕ} {β : Type} (Y : ℤ → β)


def occupied (Q P : ℕ → ℕ) (b n : ℕ) := imposed (fun j ↦ ∃ i, On Q P i j) b n

def touches (Q P : ℕ → ℕ) (b n i : ℕ) := ∃ j < n, On Q P i (b+j)

theorem mem_occ : j ∈ occupied Q P b n ↔ j < n ∧ ∃ i, On Q P i (b+j) := by
  simp [occupied,imposed]

theorem card_occ (ha : ∀ i, touches Q P b n i → i ≤ s) :
    (occupied Q P b n).card ≤ volume Q s := by
  let W := fun i ↦ Finset.Ico (P i - b) (P i + 2*Q i - b)
  have h : occupied Q P b n ⊆ (Finset.range (s+1)).biUnion W := by
    intro j hj
    obtain ⟨hn,i,hi⟩ := mem_occ.mp hj
    refine mem_biUnion.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le (ha i ⟨j,hn,hi⟩)),?_⟩
    unfold On at hi
    exact mem_Ico.mpr (by omega)
  refine (Finset.card_le_card h).trans (card_biUnion_le.trans ?_)
  apply sum_le_sum
  intro i _
  unfold W
  rw [Nat.card_Ico]
  omega

end Islands

end PMix.Fixed
