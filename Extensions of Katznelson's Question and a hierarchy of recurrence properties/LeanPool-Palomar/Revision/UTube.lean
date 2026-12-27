module
public import Revision.UOpen

/-! A compact buffer for all the required small left translations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Sections
open TopologicalSpace
open scoped ENNReal

variable {K : Type} [MetricSpace K] [CompactSpace K] [Group K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] {ν : Measure K} [IsFiniteMeasure ν]

theorem buffer {O : Set K} (ho : IsOpen O) (hp : 0 < ν O) (n : ℕ) :
    ∃ (C V : Set K), C ⊆ O ∧ (n:ℝ≥0∞) * error ν O n < ν C ∧
      V ∈ 𝓝 (1:K) ∧ ∀ h ∈ V, ∀ k ∈ C, h*k ∈ O := by
  have hr : (n:ℝ≥0∞) * error ν O n + error ν O n = ν O := by
    rw [← add_one_mul,error,ENNReal.mul_div_cancel (by positivity) (by finiteness)]
  have hl : (n:ℝ≥0∞) * error ν O n < ν O := by
    have ht : (n:ℝ≥0∞) * error ν O n ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_ne_top ν O)
        (le_trans (le_add_of_nonneg_right zero_le) hr.le)
    exact (ENNReal.lt_add_right ht (ENNReal.div_pos hp.ne' (by finiteness)).ne').trans_eq hr

  obtain ⟨C,hc,hc',hs⟩ := ho.measurableSet.exists_lt_isCompact_of_ne_top
    (measure_ne_top ν O) hl
  have hh : {(1:K)} ×ˢ C ⊆ (fun x : K × K => x.1 * x.2) ⁻¹' O := by
    rintro ⟨x,k⟩ h
    have hx : x = 1 := h.1
    change x*k ∈ O
    rw [hx,one_mul]; exact hc h.2
  obtain ⟨V,W,hv,_,he,hj,h⟩ := generalized_tube_lemma isCompact_singleton hc'
    (ho.preimage continuous_mul) hh
  exact ⟨C,V,hc,hs,hv.mem_nhds (he rfl),fun h' hh' k hk =>
    h (a:=(h',k)) ⟨hh',hj hk⟩⟩


end Sections

end Katznelson.Lifting
end
