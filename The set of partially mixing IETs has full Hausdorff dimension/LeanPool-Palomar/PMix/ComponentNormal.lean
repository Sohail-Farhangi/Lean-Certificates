module

public import PMix.ComponentTrack

/-! # Invariance under the normal family and covariance under the shift -/
@[expose] public section
noncomputable section
namespace PMix.Components
open PMix.Observation MeasureTheory Set Filter ProbabilityTheory
open scoped ProbabilityTheory Topology
variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] {μ : Measure X} [IsProbabilityMeasure μ] {w : X → Y}

variable {I : Type*} {T : I → X → X}

variable {R : ℤ → X → X} (H : Frame μ T w R)
include H

omit [Nonempty X] in
theorem Frame.inv_track (i : I) : track μ T w R ∘ T i =ᵐ[μ] track μ T w R := by
  have hx (n : ℤ) : ∀ᵐ x ∂μ, track μ T w R (T i x) n = track μ T w R x n := by
    obtain ⟨j,hj⟩ := H.normal n i
    have hs J := signal_invariant H.vertical (test_meas J) j
    filter_upwards [hj,(H.levels n).quasiMeasurePreserving.ae
      ((H.invariant j).and (ae_all_iff.mpr hs))] with x he hh
    unfold track
    change R n (T i x) = T j (R n x) at he
    rw [he]
    exact Prod.ext (funext hh.2) hh.1
  filter_upwards [ae_all_iff.mpr hx] with x h
  exact funext h

omit [IsProbabilityMeasure μ] [Nonempty X] in
theorem Frame.next_track :
    track μ T w R ∘ R 1 =ᵐ[μ] ⇑(shift ((Finset ℕ → ℝ) × Y)) ∘ track μ T w R := by
  filter_upwards [ae_all_iff.mpr H.next] with x h
  funext n
  exact congrArg (fun z ↦ ((fun J ↦ signal μ T (test X J) z),w z)) (h n)

end PMix.Components
