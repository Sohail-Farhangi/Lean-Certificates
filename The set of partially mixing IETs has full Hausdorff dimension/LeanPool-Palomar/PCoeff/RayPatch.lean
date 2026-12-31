module

public import PCoeff.ShadeVolume
public import PCoeff.PullShade

/-! # Finite ray sections and volume preserving linear changes -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Sector
open Radial MeasureTheory.Measure Module
open scoped Pointwise
variable {k : ℕ} (L : Space k →ₗ[ℝ] ℝ) {S U : Set (Space k)} {R B : ℝ}

variable (Z : Space k →ₗ[ℝ] ℝ) {x : Space k}

variable (T : Space k →ₗ[ℝ] Space k)


structure Patch (L : Space k →ₗ[ℝ] ℝ) (S : Set (Space k)) : Prop where
  meas : MeasurableSet S
  norm : ∀ x ∈ S, L x = 1
  finite : volume (cut L S 1) ≠ ∞

variable {L T} (P : Patch L S)

include P in
theorem Patch.sub (h : U ⊆ S) (hu : MeasurableSet U) : Patch L U :=
  ⟨hu,fun x hx ↦ P.norm x (h hx),measure_ne_top_of_subset (cut_mono L h 1) P.finite⟩

include P in
theorem Patch.small : IsFiniteMeasure (rays L S) := rays_finite L P.finite

structure Branch (L : Space k →ₗ[ℝ] ℝ) (S : Set (Space k))
    (T : Space k →ₗ[ℝ] Space k) : Prop where
  inj : Function.Injective T
  vol : MeasurePreserving T volume volume
  ge : ∀ x ∈ S, 1 ≤ L (T x)
  into : Set.MapsTo (proj L T) S S

variable (Q : Branch L S T)

include Q in
theorem Branch.pos : ∀ x ∈ S, 0 < L (T x) :=
  fun x hx ↦ zero_lt_one.trans_le (Q.ge x hx)

end Sector
end PMix.Fixed
