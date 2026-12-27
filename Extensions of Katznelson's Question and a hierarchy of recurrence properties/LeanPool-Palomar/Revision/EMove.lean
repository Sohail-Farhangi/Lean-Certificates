module
public import Revision.EFuture

/-! Translation of the estimate to an arbitrary integer starting time. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal


open Lifting MeasurableSpace
variable {Z : Process} {A B C : Set Z.Y}


theorem remote_shift (h : MeasurableSet[remote Z A] B) (j : ℤ) :
    MeasurableSet[remote Z A] (tr Z j B) := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro i
  have hh := future_shift Z A (remote_le Z A ((i:ℤ)-j) _ h) j
  rw [sub_add_cancel] at hh
  exact hh

theorem remote_small (ha : MeasurableSet A) : remote Z A ≤ Z.meas :=
  (remote_le Z A 0).trans (future_le Z A ha _)

theorem estimate_at {m : ℕ} {δ ε : ℝ} (ha : MeasurableSet A)
    (h : Estimate Z.μ A B δ ε (stages Z A) m) (t : ℤ)
    (hc : MeasurableSet[remote Z A] C) (hs : C ⊆ tr Z t B)
    {W : Set Z.Y} (hw : MeasurableSet[future Z A (t+m)] W) (hl : W ⊆ C) :
    δ * Z.μ.real W - ε * Z.μ.real C ≤ Z.μ.real (W ∩ tr Z t A) := by
  have hv := future_shift Z A hw (-t)
  rw [show t+(m:ℤ)+ -t = m by omega] at hv
  have ht : tr Z (-t) C ⊆ B := by
    have h' := Set.preimage_mono (f:=Z.R (-t)) hs
    change tr Z (-t) C ⊆ tr Z (-t) (tr Z t B) at h'
    simpa only [tr_sum,add_neg_cancel,show tr Z 0 B = B by ext x; simp [tr,Z.zero]] using h'
  have hw' := future_le Z A ha _ _ hw
  have hc' := remote_small ha _ hc
  have h' := h _ (remote_shift hc (-t)) ht (tr Z (-t) W) hv
    (Set.preimage_mono (f:=Z.R (-t)) hl)
  have he : tr Z (-t) W ∩ A = tr Z (-t) (W ∩ tr Z t A) := by
    ext x
    simp only [tr,Set.mem_preimage,Set.mem_inter_iff,← Z.add,add_neg_cancel,Z.zero]
  rw [he] at h'
  unfold tr at h'
  rw [(Z.mp (-t)).measureReal_preimage hw'.nullMeasurableSet,
      (Z.mp (-t)).measureReal_preimage hc'.nullMeasurableSet,
      (Z.mp (-t)).measureReal_preimage
        (hw'.inter ((Z.mp t).measurable ha)).nullMeasurableSet] at h'
  exact h'

end Katznelson.TailBound
end
