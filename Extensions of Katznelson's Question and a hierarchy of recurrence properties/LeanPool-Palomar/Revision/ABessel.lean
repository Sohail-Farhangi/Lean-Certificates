module
public import Revision.AComplex
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-! Orthogonal translates have vanishing correlations with every fixed function, by Bessel's inequality. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem no_pair (U : Powers E) {z x : E} {n : ℕ → ℤ}
    (hx : Tendsto (fun i => U.A (n i) x) atTop (𝓝 x))
    (ho : ∀ i j, i < j → ⟪U.A (n j - n i) z,z⟫ = 0) :
    ⟪z,x⟫ = 0 := by
  by_cases hz : z = 0
  · simp [hz]
  let f : ℕ → E := fun i => ‖z‖⁻¹ • U.A (n i) z
  have hh (i j : ℕ) (hij : i < j) : ⟪f j,f i⟫ = 0 := by
    have ht := (U.A (n i)).inner_map_map (U.A (n j-n i) z) z
    rw [← U.add,add_sub_cancel,ho _ _ hij] at ht
    simp only [f,real_inner_smul_left,real_inner_smul_right,ht,mul_zero]
  have hf : Orthonormal ℝ f := by
    refine ⟨fun i => ?_,fun i j hij => ?_⟩
    · simp [f,norm_smul,hz]
    rcases lt_or_gt_of_ne hij with h|h
    · exact (real_inner_comm _ _).trans (hh i j h)
    exact hh _ _ h
  have ht := (hf.inner_products_summable x).tendsto_atTop_zero
  have he : Tendsto (fun i => ⟪f i,x⟫) atTop (𝓝 (‖z‖⁻¹ * ⟪z,x⟫)) := by
    have hn := ((tendsto_const_nhds (x:=x)).sub hx).norm
    rw [sub_self,norm_zero] at hn
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) _ hn
    intro i
    have h' := (U.A (n i)).inner_map_map z x
    have h0 : ⟪f i,U.A (n i) x⟫ = ‖z‖⁻¹ * ⟪z,x⟫ := by
      simp only [f,real_inner_smul_left,h']
    rw [dist_eq_norm,← h0,← inner_sub_right]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [hf.1 i,one_mul])
  have hh' := tendsto_nhds_unique (he.norm.pow 2) ht
  simpa [hz] using hh'

end Katznelson.Lifting.Averaging
end
