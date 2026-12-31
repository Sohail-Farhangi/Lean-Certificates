module

public import PCoeff.MassWest

/-! # The exact rectangle balance for adjoint projective actions -/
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

include P Q G in
theorem change_east (hk : k ≠ 0) (hn : Branch M Y N)
    (h : V ⊆ Y) (hv : MeasurableSet V) :
    fullMass L M H X (proj M N '' V) =
      fullMass L M (H.comp N) X V := by
  unfold fullMass
  apply integral_congr_ae
  filter_upwards [rays_ae L P.meas] with x hx
  exact transport (east H x) Q hn hk (inv_pos.mpr G.pos)
    (fun _ hy ↦ G.upper hx hy) h hv (proj_image Q hn h hv)

include G in
theorem grow_east (hn : Branch M Y N) :
    Positive X Y (H.comp N) m := by
  refine ⟨G.pos,fun x hx y hy ↦ ?_⟩
  have hh := G.bound x hx _ (hn.into hy)
  exact hh.trans ((le_mul_of_one_le_left (G.pos.le.trans hh) (hn.ge _ hy)).trans_eq
    (z_identity M (east H x) (hn.pos y hy).ne'))

include P Q G in
theorem balance (hk : k ≠ 0) (ht : Branch L X T) (hn : Branch M Y N)
    (hd : ∀ x y, pairing H (T x) y = pairing H x (N y))
    (h : U ⊆ X) (hu : MeasurableSet U) (g : V ⊆ Y) (hv : MeasurableSet V) :
    fullMass L M H (proj L T '' U) V = fullMass L M H U (proj M N '' V) := by
  rw [change_west P (Q.sub g hv) (G.sub Set.Subset.rfl g) hk ht h hu,
    change_east (P.sub h hu) Q (G.sub h Set.Subset.rfl) hk hn g hv,
    swap_mass (P.sub h hu) (Q.sub g hv) ((grow_east G hn).sub h g)]
  simp only [weight,hd]
  rfl

end Sector
end PMix.Fixed
