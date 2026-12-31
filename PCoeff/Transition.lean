module

public import PCoeff.Frequency
public import PCoeff.Signs
public import PCoeff.Minimum

/-! # Pressure transition from frequency and volume ratios -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
open Pressure Real Rare
namespace Section
variable {S : Section k} {χ κ t B V : ℝ}


theorem transition (S : Section k) [MeasurableSpace S.states]
    {μ : Measure S.states} [IsProbabilityMeasure μ] (hk : 4 ≤ k)
    (F : Frequency μ S.tests (scale k) κ) (V : Volumes μ S.gauge S.tests)
    (hχ : S.gauge.Typical χ) (hx : 0 < χ) (hκ : 0 < κ) :
    (∀ t, 0 < t → t < κ / (2*χ) → S.belowOne t) ∧
    (∀ t, κ / (2*χ) < t → S.aboveOne t) := by
  have hq := unit_small.mono fun _ h ↦ scale_pos k h
  obtain ⟨P⟩ := F.profile S.data V hq (scale_tiny hk)
  let D : Signal S κ :=
    { prob := fun u n ↦ μ.real (survive (S.tests u) n)
      lo := V.lo
      hi := V.hi
      lpos := V.pos
      hpos := V.pos'
      lower := fun u n ↦ V.below u n 0 ((S.tests u).safe n)
      upper := fun u n ↦ V.above u n 0 ((S.tests u).safe n)
      law := fun _ hB ↦ P.safe hq (scale_tiny hk) (span_scale hk hB) }
  exact D.cross hk hχ hx hκ

end Section

end PMix.Fixed
