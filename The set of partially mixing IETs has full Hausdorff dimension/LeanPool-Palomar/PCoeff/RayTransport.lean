module

public import PCoeff.RayPatch

/-! # Transport of an inverse-power weight across a projective branch -/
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


include Q in
theorem Branch.slope (hz : ∀ x ∈ S, 0 < Z x ∧ (Z x)⁻¹ ≤ B) :
    ∀ x ∈ S, 0 < Z (T x) ∧ (Z (T x))⁻¹ ≤ B := by
  intro x hx
  obtain ⟨hp,hb⟩ := hz _ (Q.into hx)
  have he : Z (proj L T x) ≤ Z (T x) :=
    (le_mul_of_one_le_left hp.le (Q.ge _ hx)).trans_eq (z_identity L Z (Q.pos _ hx).ne')
  exact ⟨hp.trans_le he,(inv_anti₀ hp he).trans hb⟩

include P Q in
theorem transport (hk : k ≠ 0) (hB : 0 < B)
    (hz : ∀ x ∈ S, 0 < Z x ∧ (Z x)⁻¹ ≤ B) (h : U ⊆ S) (hu : MeasurableSet U)
    (hi : MeasurableSet (proj L T '' U)) :
    (∫ x, ((Z x)^k)⁻¹ ∂rays L (proj L T '' U)) =
      ∫ x, ((Z (T x))^k)⁻¹ ∂rays L U := by
  have hg : proj L T '' U ⊆ S := Set.image_subset_iff.mpr (fun _ hx ↦ Q.into (h hx))
  have pu := P.sub h hu
  have qi := P.sub hg hi
  have hh := pull_volume L Z T pu.norm Q.inj (fun _ hx ↦ Q.pos _ (h hx)) hi Q.vol
  rw [← shade_real L Z hk hi qi.finite hB (fun x hx ↦ hz x (hg hx)),measureReal_def,hh]
  exact shade_real L (Z.comp T) hk hu pu.finite hB (fun x hx ↦ Q.slope Z hz x (h hx))

end Sector
end PMix.Fixed
