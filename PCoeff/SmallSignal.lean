module

public import PCoeff.Observation

/-! # An upper pressure test at one observation time -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
open Pressure Real Rare
namespace Section
variable {S : Section k} {χ κ t B V : ℝ}

/-- A one-sided volume bound also works for components with faster than
principal escape rate. The limiting upper bound L can be zero. -/
theorem small_signal (S : Section k) (hk : 4 ≤ k) (hB : 0 < B) (ht : 0 < t)
    (c : ℝ) (hf : Tendsto (fun n ↦ S.gauge.mass (S.gauge.long c n) S.gauge.b) atTop (𝓝 0))
    (f : ℝ → ℝ) {L : ℝ} (hv : Tendsto f (𝓝[>] 0) (𝓝 L))
    (hub : ∀ᶠ u in 𝓝[>] (0:ℝ), S.gauge.Z (S.tests u).safe S.gauge.b (spanLength k B u) ≤ f u)
    (hl : 2*S.gauge.K*(L * exp (2*t*c*B)) < 1) :
    S.belowOne t := by
  have h := ((hv.mul (S.span_exp hk hB t c)).add
    (((hf.comp (span_top hk hB)).mul (S.span_exp hk hB t S.gauge.cap)).add
      (span_tiny hk hB))).const_mul (2*S.gauge.K)
  rw [zero_mul,zero_add,add_zero] at h
  filter_upwards [S.tilt_mem hk ht,S.half_strip hk t,S.data.estimates,hub,
    h.eventually (gt_mem_nhds hl)] with u hu hh he hb h'
  let n := spanLength k B u
  let hp := Ico_subset_Icc_self hu
  refine ⟨n,steps_pos _ _ _,lt_of_le_of_lt ((he.estimate _ hp).gap n) (lt_of_le_of_lt ?_ h')⟩
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (zero_le_one.trans S.gauge.K_ge))
  refine (S.gauge.tilt_above hp hh ((S.tests u).safe n) c).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right hb (exp_pos _).le) le_rfl

end Section

end PMix.Fixed
