module

public import PCoeff.Observation

/-! # The volume bridge from safe probabilities to weighted pressure -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
open Pressure Real Rare
namespace Section
variable {S : Section k} {χ κ t B V : ℝ}

/-- Only comparison at exponent b is required. In particular the constants
in this comparison do not depend on the limiting exposure B. -/
structure Signal (S : Section k) (κ : ℝ) where
  prob : ℝ → ℕ → ℝ
  lo : ℝ
  hi : ℝ
  lpos : 0 < lo
  hpos : 0 < hi
  lower : ∀ u n, lo * prob u n ≤ S.gauge.Z (S.tests u).safe S.gauge.b n
  upper : ∀ u n, S.gauge.Z (S.tests u).safe S.gauge.b n ≤ hi * prob u n
  law : ∀ B, 0 < B → Tendsto (fun u ↦ prob u (spanLength k B u)) (𝓝[>] 0)
    (𝓝 (exp (-(κ*B))))

theorem Signal.gain (D : Signal S κ) (hk : 4 ≤ k) (hB : 0 < B) (t c : ℝ)
    (f : ℕ → ℝ) (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun u ↦ (D.lo * D.prob u (spanLength k B u) - f (spanLength k B u)) *
      exp ((S.gauge.b-((k:ℝ)-2*t*scale k u))*(c*spanLength k B u)))
      (𝓝[>] 0) (𝓝 (D.lo * exp ((2*t*c-κ)*B))) := by
  have h := (((D.law B hB).const_mul D.lo).sub (hf.comp (span_top hk hB))).mul
    (S.span_exp hk hB t c)
  rw [sub_zero,mul_assoc,← exp_add,show -(κ*B)+2*t*c*B = (2*t*c-κ)*B by ring] at h
  exact h

theorem Signal.above (D : Signal S κ) (hk : 4 ≤ k)
    (hχ : S.gauge.Typical χ) (ht : 0 < t) (ht' : κ < 2*t*χ) :
    S.aboveOne t := by
  obtain ⟨c,hc,hc'⟩ := deficit ht ht'
  obtain ⟨B,hB,hB'⟩ := large_time D.lpos hc'
  have h := D.gain hk hB t c _ (hχ.2 c hc)
  filter_upwards [S.tilt_mem hk ht,h.eventually (lt_mem_nhds hB')] with u hu h'
  let n := spanLength k B u
  refine ⟨n,steps_pos _ _ _,lt_of_lt_of_le h' ?_⟩
  refine le_trans ?_ (S.gauge.tilt_below (Ico_subset_Icc_self hu) ((S.tests u).safe n) c)
  exact mul_le_mul_of_nonneg_right (sub_le_sub (D.lower u n) le_rfl) (exp_pos _).le

end Section

end PMix.Fixed
