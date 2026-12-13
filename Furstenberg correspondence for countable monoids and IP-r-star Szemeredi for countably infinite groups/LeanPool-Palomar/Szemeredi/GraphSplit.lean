module
public import Szemeredi.ArrayFuture
public import Szemeredi.GraphHierarchy

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Splitting a finite hierarchy into the label and residual faces -/

open Seeds

variable {J Ω : Type} [PartialOrder J] [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

abbrev away (j : J) : Set J := {k | ¬ j ≤ k}

abbrev previous (F : J → MeasurableSpace Ω) (j : J) := localField F (away j)
abbrev lower (F : J → MeasurableSpace Ω) (j : J) := localField F (Iio j)

structure Split (μ : Measure Ω) (F H : J → MeasurableSpace Ω) : Prop where
  le : ∀ j, F j ≤ m
  sub : ∀ j, H j ≤ F j
  mono : Monotone F
  monoH : Monotone H
  separate : ∀ j, RelativeTo μ (F j) (previous F j) (lower F j)
  labels : ∀ j, RelativeTo μ (H j) (lower F j) (lower H j)

namespace Split
variable {F H : J → MeasurableSpace Ω} (S : Split μ F H)

omit m in
theorem past (F : J → MeasurableSpace Ω) (i : J) : lower F i ≤ previous F i :=
  iSup_le fun j => iSup_le fun hj => le_localField F (show j ∈ away i from (show j < i from hj).not_ge)

omit m in
theorem below_self (F : J → MeasurableSpace Ω) (hf : Monotone F) (i : J) : lower F i ≤ F i :=
  iSup_le fun j => iSup_le fun hj => hf (le_of_lt (show j < i from hj))

include S

omit [IsProbabilityMeasure μ] in
theorem le_away (i : J) : previous F i ≤ m :=
  localField_le F S.le _

theorem first (i : J) : RelativeTo μ (H i) (previous F i) (lower H i) :=
  (split_projection (S.separate i) (S.labels i) (S.le i) (S.le_away i)
    (below_self _ S.mono i) (past _ _) (S.sub i)).1

theorem second (i : J) : RelativeTo μ (F i) (previous F i ⊔ H i) (lower F i ⊔ H i) :=
  (split_projection (S.separate i) (S.labels i) (S.le i) (S.le_away i)
    (below_self _ S.mono i) (past _ _) (S.sub i)).2

abbrev tested (F H : J → MeasurableSpace Ω) (i : J) (U : Finset J) :=
  previous F i ⊔ H i ⊔ localField H (U : Set J)

omit [IsProbabilityMeasure μ] in
theorem tested_le (i : J) (U : Finset J) : tested F H i U ≤ m :=
  sup_le (sup_le (S.le_away _) ((S.sub i).trans (S.le i)))
    (localField_le _ (fun j => (S.sub j).trans (S.le j)) _)

omit [IsProbabilityMeasure μ] in
theorem bounded {i j : J} {U : Finset J} (hij : i < j) (hu : ∀ k ∈ U, ¬ j ≤ k) :
    tested F H i U ⊔ F i ≤ previous F j := by
  have h : F i ≤ previous F j := le_localField F (show i ∈ away j from hij.not_ge)
  refine sup_le (sup_le (sup_le ?_ ((S.sub _).trans h)) ?_) h
  · exact iSup_le fun k => iSup_le fun hk => le_localField F
      (show k ∈ away j from fun h => hk (hij.le.trans h))
  · exact iSup_le fun k => iSup_le fun hk =>
      (S.sub k).trans (le_localField F (show k ∈ away j from hu k hk))

omit [IsProbabilityMeasure μ] in
theorem parents {i j : J} {U : Finset J} (hu : ∀ k, i < k → k < j → k ∈ U) :
    lower H j ≤ tested F H i U := by
  apply iSup_le
  intro k
  apply iSup_le
  intro hk
  by_cases hi : i ≤ k
  · rcases hi.eq_or_lt with rfl | h
    · exact le_sup_right.trans le_sup_left
    · exact (le_localField H (show k ∈ (U : Set J) from hu k h hk)).trans le_sup_right
  · exact ((S.sub k).trans (le_localField F (show k ∈ away i from hi))).trans
      (le_sup_left.trans le_sup_left)

theorem add_label {i j : J} {U : Finset J} (hij : i < j) (hu : ∀ k ∈ U, ¬ j ≤ k)
    (hv : ∀ k, i < k → k < j → k ∈ U)
    (h : RelativeTo μ (F i) (tested F H i U) (lower F i ⊔ H i)) :
    RelativeTo μ (F i) (tested F H i U ⊔ H j) (lower F i ⊔ H i) := by
  have ht := S.parents hv
  exact h.swap_order ((S.first j).shrink ((S.sub _).trans (S.le _)) (S.le_away _)
    (S.bounded hij hu) (ht.trans le_sup_left)) (S.le _) (S.tested_le _ _)
      ((S.sub _).trans (S.le _)) ht

end Split
end Szemeredi.Graph
