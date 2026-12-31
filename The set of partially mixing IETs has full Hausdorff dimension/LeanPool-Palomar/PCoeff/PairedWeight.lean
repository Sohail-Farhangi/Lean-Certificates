module

public import PCoeff.RayPair
public import PCoeff.RayImage

/-! # Integrable paired densities on finite sections -/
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


theorem product_ae (P : Patch L X) (Q : Patch M Y) :
    ∀ᵐ z ∂(rays L X).prod (rays M Y), z.1 ∈ X ∧ z.2 ∈ Y := by
  let _ := Q.small
  apply (Measure.ae_prod_iff_ae_ae (P.meas.prod Q.meas)).mpr
  filter_upwards [rays_ae L P.meas] with x hx
  filter_upwards [rays_ae M Q.meas] with y hy
  exact ⟨hx,hy⟩

theorem weight_bound {x y : Space k} (hm : 0 < m) (h : m ≤ pairing H x y) :
    0 < weight H x y ∧ weight H x y ≤ (m^k)⁻¹ :=
  ⟨inv_pos.mpr (pow_pos (hm.trans_le h) k),
    inv_anti₀ (pow_pos hm k) (pow_le_pow_left₀ hm.le h _)⟩

theorem weight_int (P : Patch L X) (Q : Patch M Y)
    (hm : 0 < m) (h : ∀ x ∈ X, ∀ y ∈ Y, m ≤ pairing H x y) :
    Integrable (Function.uncurry (weight H)) ((rays L X).prod (rays M Y)) := by
  let _ := P.small
  let _ := Q.small
  apply Integrable.of_bound (pairing_cont.measurable.pow_const k).inv.aestronglyMeasurable ((m^k)⁻¹)
  filter_upwards [product_ae P Q] with z hz
  have he := weight_bound hm (h _ hz.1 _ hz.2)
  change ‖weight H z.1 z.2‖ ≤ _
  rw [Real.norm_of_nonneg he.1.le]; exact he.2

end Sector
end PMix.Fixed
