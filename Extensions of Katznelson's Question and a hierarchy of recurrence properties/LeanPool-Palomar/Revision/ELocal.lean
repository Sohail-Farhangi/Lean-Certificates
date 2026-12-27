module
public import Revision.EInitial

/-! A second Hahn cut converts global smallness into a bound on every tail subset. -/
@[expose] public section
noncomputable section
namespace Katznelson.TailBound
open Finset
open Set Filter Topology Function MeasureTheory
open scoped ENNReal


variable {X : Type} {F : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {A B D : Set X} {δ : ℝ}

theorem localize (hs : F ≤ mX) {ε : ℝ} (he : 0 < ε)
    (hb : MeasurableSet[F] B) (h : μ.real (B ∩ D) < ε * μ.real B) :
    ∃ H, MeasurableSet[F] H ∧ 0 < μ.real H ∧
      ∀ C, MeasurableSet[F] C → C ⊆ H → μ.real (C ∩ D) ≤ ε * μ.real C := by
  obtain ⟨E,hh⟩ := split μ D he.le hs
  refine ⟨B ∩ E,hb.inter hh.meas,?_,fun C hm hc =>
    hh.low C hm (hc.trans Set.inter_subset_right)⟩
  have hl := (hh.high _ (hb.diff hh.meas) (fun _ h => h.2)).trans
    (measureReal_mono (Set.inter_subset_inter Set.sdiff_subset Set.Subset.rfl))
  have hm := measureReal_inter_add_sdiff (μ:=μ) (s:=B) (hs _ hh.meas)
  have ht : μ.real (B \ E) < μ.real B := lt_of_mul_lt_mul_left (hl.trans_lt h) he.le
  linarith

end Katznelson.TailBound
end
