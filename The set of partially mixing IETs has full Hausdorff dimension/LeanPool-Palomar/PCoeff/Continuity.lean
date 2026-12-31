module

public import PCoeff.Slope

/-! # Continuity from finite upper and lower tests -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

open Real
variable {L H : ℝ → ℕ → ℝ} {C a b z p q : ℝ} (h : Strip L H C a b z)
include h


theorem Strip.cont : ContinuousOn (pressure L) (Icc a b) := by
  intro p hp
  have he := h.estimate p hp
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨n,hn,hc'⟩ := ((eventually_gt_atTop 0).and
      (he.growth.1.eventually (lt_mem_nhds hc))).exists
    have ht : ContinuousWithinAt (fun q ↦ rate (L q) n) (Icc a b) p :=
      ((h.lo n p hp).log (he.pos n).ne').div_const _
    filter_upwards [self_mem_nhdsWithin,ht.eventually (lt_mem_nhds hc')] with q hq hq'
    exact hq'.trans_le ((h.estimate q hq).lower_rate hn)
  intro c hc
  obtain ⟨n,hn,hc'⟩ := ((eventually_gt_atTop 0).and
    (he.growth.2.eventually (gt_mem_nhds hc))).exists
  have ht : ContinuousWithinAt (fun q ↦ rate (H q) n) (Icc a b) p :=
    ((h.hi n p hp).log (he.high n).ne').div_const _
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hc')] with q hq hq'
  exact ((h.estimate q hq).upper_rate hn).trans_lt hq'

theorem Strip.strict : StrictAntiOn (pressure L) (Icc a b) := by
  intro p hp q hq hpq
  exact (h.slope hp hq hpq.le).trans_lt (sub_lt_self _ (mul_pos h.pos (sub_pos.mpr hpq)))

theorem Strip.zero (hab : a ≤ b) (ha : 0 ≤ pressure L a) (hb : pressure L b ≤ 0) :
    ∃! p : ℝ, p ∈ Icc a b ∧ pressure L p = 0 := by
  obtain ⟨p,hp,hz⟩ := intermediate_value_Icc' hab h.cont (show (0:ℝ) ∈ _ from ⟨hb,ha⟩)
  exact ⟨p,⟨hp,hz⟩,fun q hq ↦ h.strict.injOn hq.1 hp (hq.2.trans hz.symm)⟩

end Pressure
end PMix.Fixed
