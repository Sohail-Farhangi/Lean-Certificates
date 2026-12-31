module

public import PCoeff.RayTransport

/-! # Measurable images under a projective branch -/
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

variable {L T} (P : Patch L S) (Q : Branch L S T)


theorem proj_meas : Measurable (proj L T) :=
  (dir_meas L).comp T.continuous_of_finiteDimensional.measurable

include P Q

theorem proj_inj : Set.InjOn (proj L T) S := by
  intro x hx y hy he
  have h := pull_image L T Q.inj (Q.pos _ hx) (P.norm _ hy) (Q.pos _ hy) he.symm
  exact (show dir L x = x by simp [dir,P.norm x hx]).symm.trans h.2

theorem proj_image (h : U ⊆ S) (hu : MeasurableSet U) :
    MeasurableSet (proj L T '' U) :=
  hu.image_of_measurable_injOn proj_meas ((proj_inj P Q).mono h)

theorem image_patch (h : U ⊆ S) (hu : MeasurableSet U) :
    Patch L (proj L T '' U) :=
  P.sub (Set.image_subset_iff.mpr (fun _ hx ↦ Q.into (h hx))) (proj_image P Q h hu)

end Sector
end PMix.Fixed
