module
public import Revision.XAClear

/-! Separate additivity on a rational domain allows redistribution of rational factors. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace


variable {I V B : Type} [Fintype I] [AddCommGroup V] [Module ℚ V] [AddCommGroup B]

theorem redistribute (L : MultilinearMap ℤ (fun _ : I => V) B) (v : I → V)
    {a b : I → ℚ} (h : ∏ i, a i = ∏ i, b i) :
    L (fun i => a i • v i) = L (fun i => b i • v i) := by
  let D := commonDen a * commonDen b
  have dn : (D : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos (common_pos a) (common_pos b)).ne'
  obtain ⟨u,hu⟩ := integral_coords a (dvd_mul_right _ (commonDen b))
  obtain ⟨w,hw⟩ := integral_coords b (dvd_mul_left _ (commonDen a))
  have he : ∏ i, u i = ∏ i, w i := by
    apply Int.cast_injective (α := ℚ)
    simp only [Int.cast_prod,hu,hw,Finset.prod_mul_distrib,h]
  let t (i : I) := (D : ℚ)⁻¹ • v i
  have hv (c : I → ℤ) (r : I → ℚ) (e : ∀ i, (c i : ℚ) = (D : ℚ)*r i) :
      L (fun i => r i • v i) = (∏ i, c i) • L t := by
    rw [← L.map_smul_univ]
    apply congrArg L
    funext i
    rw [← Int.cast_smul_eq_zsmul ℚ, e i]
    unfold t
    rw [smul_smul,mul_comm (D : ℚ),mul_assoc,mul_inv_cancel₀ dn,mul_one]
  exact (hv u a hu).trans (he.symm ▸ (hv w b hw).symm)


end Katznelson.Additive
end
