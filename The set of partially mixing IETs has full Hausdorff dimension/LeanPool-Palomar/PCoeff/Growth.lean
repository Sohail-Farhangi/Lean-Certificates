module

public import PCoeff.Bracket

/-! # Squeezing the logarithmic growth rate -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

open Real
variable {L H : ℕ → ℝ} {C : ℝ} (h : Bracket L H C)
include h


theorem Bracket.upper_rate {n : ℕ} (hn : 0 < n) : value L ≤ rate H n := by
  unfold value
  refine csSup_le ⟨_,1,Set.self_mem_Ici,rfl⟩ ?_
  rintro _ ⟨m,hm,rfl⟩
  exact h.cross hm hn

theorem Bracket.lower_rate {n : ℕ} (hn : 0 < n) : rate L n ≤ value L := by
  refine le_csSup ⟨rate H 1,?_⟩ ⟨n,hn,rfl⟩
  rintro _ ⟨m,hm,rfl⟩
  exact h.cross hm Nat.zero_lt_one

theorem Bracket.diff_rate (n : ℕ) :
    rate H n ≤ log C / (n:ℝ) + rate L n := by
  have hc : 0 < C := zero_lt_one.trans_le h.C_one
  unfold rate
  rw [← add_div,← log_mul hc.ne' (h.pos n).ne']
  exact div_le_div_of_nonneg_right (log_le_log (h.high _) (h.gap _)) (by positivity)

theorem Bracket.growth :
    Tendsto (rate L) atTop (𝓝 (value L)) ∧ Tendsto (rate H) atTop (𝓝 (value L)) := by
  have he : Tendsto (fun n : ℕ ↦ log C / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hm := eventually_gt_atTop (0:ℕ)
  have ht : Tendsto (fun _ : ℕ ↦ value L) atTop (𝓝 (value L)) := tendsto_const_nhds
  constructor
  · have hd := ht.sub he
    rw [sub_zero] at hd
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hd ht
      (hm.mono fun n hn ↦ sub_le_iff_le_add'.mpr ((h.upper_rate hn).trans (h.diff_rate n)))
      (hm.mono fun _ hn ↦ h.lower_rate hn)
  have hd := he.add ht
  rw [zero_add] at hd
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht hd
    (hm.mono fun _ hn ↦ h.upper_rate hn)
    (hm.mono fun n hn ↦ (h.diff_rate n).trans (add_le_add_right (h.lower_rate hn) _))

end Pressure
end PMix.Fixed
