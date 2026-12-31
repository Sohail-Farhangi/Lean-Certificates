module

public import PCoeff.MassEast

/-! # The mass of a rectangle compared with the product ray measure -/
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
theorem compare_mass (h : ∀ x ∈ X, ∀ y ∈ Y, pairing H x y ≤ 1) :
    let t := (rays L X).real Set.univ * (rays M Y).real Set.univ
    t ≤ fullMass L M H X Y ∧ fullMass L M H X Y ≤ (m^k)⁻¹ * t := by
  let _ := P.small
  let _ := Q.small
  let μ := (rays L X).prod (rays M Y)
  have hi := weight_int P Q G.pos G.bound
  have hc : μ.real Set.univ = (rays L X).real Set.univ * (rays M Y).real Set.univ := by
    rw [measureReal_def,show (Set.univ : Set (Space k × Space k)) = Set.univ ×ˢ Set.univ by simp,
      Measure.prod_prod,ENNReal.toReal_mul]
    rfl
  have ht : fullMass L M H X Y = ∫ z, weight H z.1 z.2 ∂μ := (integral_prod _ hi).symm
  have ht' (c : ℝ) : (∫ _ : Space k × Space k, c ∂μ) =
      c*((rays L X).real Set.univ * (rays M Y).real Set.univ) := by
    rw [integral_const,smul_eq_mul,hc,mul_comm]
  dsimp only
  rw [ht,← ht' ((m^k)⁻¹)]
  constructor
  · refine le_trans (by rw [ht' 1,one_mul] : _ ≤ ∫ _ : Space k × Space k, (1:ℝ) ∂μ)
      (integral_mono_ae (integrable_const _) hi ?_)
    filter_upwards [product_ae P Q] with z hz
    have hp := G.pos.trans_le (G.bound _ hz.1 _ hz.2)
    exact (one_le_inv₀ (pow_pos hp k)).mpr (pow_le_one₀ hp.le (h _ hz.1 _ hz.2))
  refine integral_mono_ae hi (integrable_const _) ?_
  filter_upwards [product_ae P Q] with z hz
  exact (weight_bound G.pos (G.bound _ hz.1 _ hz.2)).2

end Sector
end PMix.Fixed
