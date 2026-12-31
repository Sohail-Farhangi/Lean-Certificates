module

public import PCoeff.ConeBase

/-! # A positive finite supply of unnormalized suspension vectors -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Suspend
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k : ℕ} {p : Rows (Fin k)} {x : Fin k → ℝ}

def bulk (p : Rows (Fin k)) :=
  interior (cone p) ∩ (total p) ⁻¹' Ioo (0:ℝ) 1

theorem bulk_open (p : Rows (Fin k)) : IsOpen (bulk p) :=
  isOpen_interior.inter (isOpen_Ioo.preimage (total p).continuous_of_finiteDimensional)

theorem Standard.some_vec [NeZero k] (h : Standard p) :
    ∃ x ∈ interior (cone p), x ≠ 0 := by
  obtain ⟨x,hx⟩ := h.interior_point
  by_cases he : x = 0
  · subst x
    exact ((show ∀ᶠ x in 𝓝[≠] (0:Fin k → ℝ), x ∈ interior (cone p) from
      mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hx)).and self_mem_nhdsWithin).exists
  exact ⟨x,hx,he⟩

theorem inside_smul (hx : x ∈ interior (cone p)) {t : ℝ} (ht : 0 < t) :
    t • x ∈ interior (cone p) := by
  have hu : x ∈ past p [] := by simpa only [past,mem_ofPred_eq,product,List.map_nil,
    List.prod_nil,one_mulVec] using hx
  simpa only [past,mem_ofPred_eq,product,List.map_nil,List.prod_nil,one_mulVec] using past_smul hu ht

theorem Standard.bulk_nonempty [NeZero k] (h : Standard p) : (bulk p).Nonempty := by
  obtain ⟨x,hx,hne⟩ := h.some_vec
  have ht := total_positive h (interior_subset hx) hne
  refine ⟨((1/2)/total p x) • x,inside_smul hx (by positivity),?_⟩
  rw [Set.mem_preimage,map_smul,smul_eq_mul,div_mul_cancel₀ _ ht.ne']
  norm_num

theorem Standard.bulk_finite (h : Standard p) : volume (bulk p) ≠ ∞ := by
  refine measure_ne_top_of_subset (show bulk p ⊆ Metric.closedBall 0 1 from ?_)
    measure_closedBall_lt_top.ne
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (h.norm (interior_subset hx.1)).trans hx.2.2.le

theorem Standard.bulk_pos [NeZero k] (h : Standard p) : 0 < volume.real (bulk p) :=
  ENNReal.toReal_pos ((bulk_open p).measure_pos volume h.bulk_nonempty).ne' h.bulk_finite

theorem Standard.base_nonempty [NeZero k] (h : Standard p) : (baseSet p).Nonempty := by
  obtain ⟨x,hx⟩ := h.bulk_nonempty
  exact ⟨_,unit_base (interior_subset hx.1) hx.2.1⟩

end Suspend

end PMix.Fixed
