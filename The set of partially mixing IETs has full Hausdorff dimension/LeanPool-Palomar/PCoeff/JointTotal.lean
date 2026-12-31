module

public import PCoeff.JointMeasure
public import PCoeff.MassRange

/-! # Total mass and support of the paired section -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Sector
open Radial MeasureTheory.Measure Module
open scoped Pointwise
variable {k : ℕ} (L : Space k →ₗ[ℝ] ℝ) {S U : Set (Space k)} {R B : ℝ}

variable {L} {M : Space k →ₗ[ℝ] ℝ} {X Y V : Set (Space k)}
  {m : ℝ} {T N H : Space k →ₗ[ℝ] Space k}

variable (P : Patch L X) (Q : Patch M Y) (G : Positive X Y H m)


include P Q in
theorem joint_ae : ∀ᵐ z ∂joint L M H X Y, z.1 ∈ X ∧ z.2 ∈ Y :=
  (withDensity_absolutelyContinuous _ _).ae_le (product_ae P Q)

include P Q G in
theorem joint_total :
    (joint L M H X Y).real Set.univ = fullMass L M H X Y := by
  have he : Set.univ =ᵐ[joint L M H X Y] X ×ˢ Y := by
    filter_upwards [joint_ae (H:=H) P Q] with z hz
    exact propext ⟨fun _ ↦ hz,fun _ ↦ trivial⟩
  rw [measureReal_congr he]
  exact joint_real P Q G Set.Subset.rfl P.meas Set.Subset.rfl Q.meas

include P Q G in
theorem joint_pos (h : ∀ x ∈ X, ∀ y ∈ Y, pairing H x y ≤ 1)
    (hp : 0 < rays L X Set.univ) (hq : 0 < rays M Y Set.univ) :
    0 < (joint L M H X Y).real Set.univ := by
  let _ := P.small
  let _ := Q.small
  rw [joint_total P Q G]
  exact (mul_pos (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _))
    (ENNReal.toReal_pos hq.ne' (measure_ne_top _ _))).trans_le (compare_mass P Q G h).1

end Sector
end PMix.Fixed
