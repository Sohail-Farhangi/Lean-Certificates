module

public import PCoeff.PairedWeight

/-! # Switching from the forward to the reverse branch -/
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


def fullMass (L M : Space k →ₗ[ℝ] ℝ) (H : Space k →ₗ[ℝ] Space k)
    (X Y : Set (Space k)) :=
  ∫ x, ∫ y, weight H x y ∂rays M Y ∂rays L X

structure Positive (X Y : Set (Space k)) (H : Space k →ₗ[ℝ] Space k) (m : ℝ) : Prop where
  pos : 0 < m
  bound : ∀ x ∈ X, ∀ y ∈ Y, m ≤ pairing H x y

variable (P : Patch L X) (Q : Patch M Y) (G : Positive X Y H m)

include G in
theorem Positive.sub (hu : U ⊆ X) (hv : V ⊆ Y) : Positive U V H m :=
  ⟨G.pos,fun _ hx _ hy ↦ G.bound _ (hu hx) _ (hv hy)⟩

include G in
theorem Positive.upper {x y : Space k} (hx : x ∈ X) (hy : y ∈ Y) :
    0 < pairing H x y ∧ (pairing H x y)⁻¹ ≤ m⁻¹ :=
  ⟨G.pos.trans_le (G.bound _ hx _ hy),inv_anti₀ G.pos (G.bound _ hx _ hy)⟩

include P Q G in
theorem swap_mass :
    fullMass L M H X Y = ∫ y, ∫ x, weight H x y ∂rays L X ∂rays M Y := by
  let _ := P.small
  let _ := Q.small
  exact integral_integral_swap (weight_int P Q G.pos G.bound)

include P Q G in
theorem change_west (hk : k ≠ 0) (ht : Branch L X T)
    (h : U ⊆ X) (hu : MeasurableSet U) :
    fullMass L M H (proj L T '' U) Y =
      ∫ y, ∫ x, weight H (T x) y ∂rays L U ∂rays M Y := by
  have hi := image_patch P ht h hu
  rw [swap_mass hi Q (G.sub (Set.image_subset_iff.mpr (fun _ hx ↦ ht.into (h hx))) Set.Subset.rfl)]
  apply integral_congr_ae
  filter_upwards [rays_ae M Q.meas] with y hy
  exact transport (west H y) P ht hk (inv_pos.mpr G.pos)
    (fun _ hx ↦ G.upper hx hy) h hu hi.meas

end Sector
end PMix.Fixed
