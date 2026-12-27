module
public import Revision.XUAction

/-! A uniform limit whose pullbacks converge in measure to the initial event preserves the event modulo null sets. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase.Sections
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory
open scoped ENNReal symmDiff
open UniformSpace

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {F : ℕ → C(X,X)} {T : C(X,X)} {A : Set X}

theorem small (h : Tendsto F atTop (𝓝 T)) (hm : ∀ n, MeasurePreserving (F n) μ μ)
    (ha : MeasurableSet A) (hw : Tendsto (fun n => μ ((F n ⁻¹' A) ∆ A)) atTop (𝓝 0)) :
    μ ((T ⁻¹' A) \ A) = 0 := by
  by_contra hn
  obtain ⟨K,hk,hc,hμ⟩ := ((ha.preimage T.continuous.measurable).diff ha).exists_isCompact_lt_add
    (measure_ne_top μ _) hn
  have h0 : μ K ≠ 0 := by intro h'; simp [h'] at hμ
  obtain ⟨U,hs,ho,_,hu⟩ := ha.exists_isOpen_sdiff_lt (measure_ne_top μ _) h0
  have ht : ∀ᶠ n in atTop, Set.MapsTo (F n) K U :=
    h.eventually (ContinuousMap.eventually_mapsTo hc ho (fun _ hx => hs (hk hx).1))
  have hv := (tendsto_const_nhds (x:=μ (U \ A))).add hw
  rw [add_zero] at hv
  obtain ⟨n,hf,hh⟩ := (ht.and (hv.eventually (gt_mem_nhds hu))).exists
  have hsub : K ⊆ F n ⁻¹' (U \ A) ∪ ((F n ⁻¹' A) ∆ A) := by
    intro x hx
    by_cases he : F n x ∈ A
    · exact Or.inr (Or.inl ⟨he,(hk hx).2⟩)
    exact Or.inl ⟨hf hx,he⟩
  have he := (measure_mono (μ:=μ) hsub).trans (measure_union_le _ _)
  rw [(hm n).measure_preimage (ho.measurableSet.diff ha).nullMeasurableSet] at he
  exact hh.not_ge he


end Katznelson.ZeroCase.Sections
end
