module

public import PCoeff.Discard

/-! # A finite observation window suffices for a fixed saving -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
open Pressure Real Rare
namespace Section
variable {S : Section k} {χ κ t B V : ℝ}



theorem saving (S : Section k) (hk : 4 ≤ k) (hB : 0 < B)
    (h : ∀ᶠ u in 𝓝[>] (0:ℝ), S.gauge.Z (S.tests u).safe S.gauge.b (spanLength k B u) ≤ V)
    (hV : 2*S.gauge.K*V < 1) : ∃ c : ℝ, 0 < c ∧ ∀ t, 0 < t → t < c → S.belowOne t := by
  have ht : Tendsto (fun t : ℝ ↦ 2*S.gauge.K*(V*exp (2*t*S.gauge.cap*B)+0))
      (𝓝[>] 0) (𝓝 (2*S.gauge.K*V)) := by
    convert (tendsto_const_nhds (x:=2*S.gauge.K)).mul
      ((((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (2:ℝ)).mul_const S.gauge.cap
        |>.mul_const B |>.rexp |>.const_mul V).add_const 0) using 2 <;> simp
  obtain ⟨c,hc,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ht.eventually (gt_mem_nhds hV))
  refine ⟨c,hc,fun t ht htc ↦ ?_⟩
  have hh := (((S.span_exp hk hB t S.gauge.cap).const_mul V).add
    (span_tiny hk hB)).const_mul (2*S.gauge.K)
  filter_upwards [S.tilt_mem hk ht,S.half_strip hk t,S.data.estimates,h,
    hh.eventually (gt_mem_nhds (he ⟨ht,htc⟩))] with u hu hh' he' hv h'
  let n := spanLength k B u
  let hp := Ico_subset_Icc_self hu
  refine ⟨n,steps_pos _ _ _,lt_of_le_of_lt ((he'.estimate _ hp).gap n) (lt_of_le_of_lt ?_ h')⟩
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (zero_le_one.trans S.gauge.K_ge))
  exact (S.gauge.fast_part hp hh' ((S.tests u).safe n)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right hv (exp_pos _).le) _)

end Section
end PMix.Fixed
