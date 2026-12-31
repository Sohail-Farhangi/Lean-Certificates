module

public import PCoeff.Crossing
public import PCoeff.TiltBounds
public import PCoeff.Tilt

/-! # The observation window at fixed dimension-loss scale -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
open Pressure Real Rare
namespace Section
variable {S : Section k} {χ κ t B V : ℝ}

def spanLength (k : ℕ) (B u : ℝ) := steps B (scale k) u

theorem span_top (hk : 4 ≤ k) (hB : 0 < B) : Tendsto (spanLength k B) (𝓝[>] 0) atTop :=
  steps_top hB (unit_small.mono fun _ h ↦ scale_pos _ h) (scale_tiny hk)

theorem span_scale (hk : 4 ≤ k) (hB : 0 < B) :
    Tendsto (fun u ↦ (spanLength k B u : ℝ) * scale k u) (𝓝[>] 0) (𝓝 B) :=
  steps_mul hB (unit_small.mono fun _ h ↦ scale_pos _ h) (scale_tiny hk)

theorem span_exp (S : Section k) (hk : 4 ≤ k) (hB : 0 < B) (t c : ℝ) :
    Tendsto (fun u ↦ exp ((S.gauge.b-((k:ℝ)-2*t*scale k u))*(c*spanLength k B u)))
      (𝓝[>] 0) (𝓝 (exp (2*t*c*B))) := by
  refine ((span_scale hk hB).const_mul (2*t*c)).rexp.congr fun u ↦ ?_
  rw [S.top]
  congr 1
  ring

theorem span_tiny (hk : 4 ≤ k) (hB : 0 < B) :
    Tendsto (fun u ↦ exp (-(spanLength k B u : ℝ))) (𝓝[>] 0) (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp (span_top hk hB)))

theorem half_strip (S : Section k) (hk : 4 ≤ k) (t : ℝ) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), (S.gauge.b-S.gauge.a)/2 ≤ ((k:ℝ)-2*t*scale k u)-S.gauge.a := by
  have h : S.gauge.a + (S.gauge.b-S.gauge.a)/2 < (k:ℝ) := by
    rw [← S.top]; linarith [S.gauge.ab]
  filter_upwards [(tilt_tends hk t).eventually (lt_mem_nhds h)] with u hu
  exact (le_sub_iff_add_le'.mpr (le_of_lt hu))

end Section

end PMix.Fixed
