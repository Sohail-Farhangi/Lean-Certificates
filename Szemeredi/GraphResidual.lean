module
public import Szemeredi.GraphSplit
public import Mathlib.Order.Preorder.Finite

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Conditioning each residual face on all the labels -/

open Seeds
namespace Split
variable {J Ω : Type} [PartialOrder J] [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F H : J → MeasurableSpace Ω}
    (S : Split μ F H)
include S

theorem with_labels (i : J) (U : Finset J)
    (hu : ∀ j ∈ U, i < j) (hd : ∀ j ∈ U, ∀ k, i < k → k < j → k ∈ U) :
    RelativeTo μ (F i) (tested F H i U) (lower F i ⊔ H i) := by
  classical
  induction U using Finset.eraseInduction with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|hne
    · simpa [tested,localField] using S.second i
    obtain ⟨j,hj,hmax⟩ := U.exists_maximal hne
    have hv : ∀ k ∈ U.erase j, ¬ j ≤ k := by
      intro k hk hjk
      have hl := Finset.mem_erase.mp hk
      exact hl.1 (le_antisymm (hmax hl.2 hjk) hjk)
    have hp : ∀ k, i < k → k < j → k ∈ U.erase j :=
      fun k hik hkj => Finset.mem_erase.mpr ⟨hkj.ne,hd j hj k hik hkj⟩
    have hl : ∀ k ∈ U.erase j, ∀ l, i < l → l < k → l ∈ U.erase j := by
      intro k hk l hil hlk
      refine Finset.mem_erase.mpr ⟨?_,hd k (Finset.mem_of_mem_erase hk) l hil hlk⟩
      exact fun he => hv k hk (he ▸ hlk.le)
    have hf := S.add_label (hu j hj) hv hp (ih j hj (fun k hk =>
      hu k (Finset.mem_of_mem_erase hk)) hl)
    have he : localField H (U : Set J) = localField H (U.erase j : Set J) ⊔ H j := by
      apply le_antisymm
      · refine iSup_le fun k => iSup_le fun hk => ?_
        by_cases h : k = j
        · exact h ▸ le_sup_right
        · exact (le_localField H (show k ∈ (U.erase j : Set J) from
            Finset.mem_erase.mpr ⟨h,hk⟩)).trans le_sup_left
      · exact sup_le (iSup_le fun k => iSup_le fun hk => le_localField H
          (show k ∈ (U : Set J) from Finset.mem_of_mem_erase hk)) (le_localField H hj)
    unfold tested
    rw [he,← sup_assoc]
    exact hf

variable [Fintype J]

theorem residual (i : J) : RelativeTo μ (F i) (previous F i ⊔ ⨆ j, H j) (lower F i ⊔ H i) := by
  classical
  let U := Finset.univ.filter (i < ·)
  have hu : ∀ j ∈ U, i < j := fun _ hj => (Finset.mem_filter.mp hj).2
  have ht := S.with_labels i U hu fun _ _ k hk _ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ k,hk⟩
  apply ht.shrink (S.le _) (S.tested_le _ _)
  · refine sup_le (le_sup_left.trans le_sup_left) (iSup_le fun j => ?_)
    by_cases h : i ≤ j
    · rcases h.eq_or_lt with rfl|h'
      · exact le_sup_right.trans le_sup_left
      · exact (le_localField H (show j ∈ (U : Set J) from
          Finset.mem_filter.mpr ⟨Finset.mem_univ j,h'⟩)).trans le_sup_right
    · exact ((S.sub j).trans (le_localField F (show j ∈ away i from h))).trans
        (le_sup_left.trans le_sup_left)
  · exact sup_le_sup (past _ i) (le_iSup H i)

end Split
end Szemeredi.Graph
