module

public import PCoeff.ThreadFace
public import PCoeff.TapeLimits
public import PCoeff.PlantStability

/-! # Continuous geometric parameters on the compact one-sided shift -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial Radial.Plant LocalTest PMix.Rauzy PMix.Marker
open Return Suspend Tape Pressure Deck
variable {k : ℕ} {r : Rows (Fin k)} {A J : List (Arrow (Fin k))}
  (C : Cut r A J) (hs : Standard r) (hc : Clean (A++J)) {a : ℝ} (M : Margin r A J a)
  {Y : ℤ → Bundle (Gaps r A J)} {ι η : Type} {i : ℤ} {b : Bool}

def param (f : ι → Bundle (Gaps r A J)) (b : Bool) (ω : ℕ → ι) :=
  point C hs (extend f b ω) 0 b

theorem continuous_param [TopologicalSpace ι] [DiscreteTopology ι]
    (f : ι → Bundle (Gaps r A J)) (b : Bool) : Continuous (param C hs f b) := by
  apply continuous_iff_continuousAt.mpr
  intro ω
  have he (j : ℕ) : ∀ᶠ v in 𝓝 ω, v j = ω j :=
    (continuous_apply j |>.tendsto ω).eventually (show ∀ᶠ y in 𝓝 (ω j), y = ω j by rw [nhds_discrete]; exact rfl)
  have hu (i : ℤ) : ∀ᶠ v in 𝓝 ω, extend f b v i = extend f b ω i := by
    unfold extend
    filter_upwards [he (if b then (-i-1).toNat else i.toNat)] with v hv
    rw [hv]
  have hv := unroll_stable (extend f b ω) (Z := extend f b) hu
  cases b
  · exact future_cont C hv 0
  · exact past_cont C hs hv 0

end Thread

end PMix.Fixed
