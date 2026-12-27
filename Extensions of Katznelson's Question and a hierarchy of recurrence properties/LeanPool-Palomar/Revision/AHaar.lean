module
public import Revision.ACharacters

/-! Translate a closed subgroup law and compare its Fourier coefficients. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open UnitAddTorus
variable {d : Type} [Fintype d]
variable (H : AddSubgroup (UnitAddTorus d)) [CompactSpace H] (μ : Measure H)
    [IsFiniteMeasure μ]

def translate (x : UnitAddTorus d) : C(UnitAddTorus d,ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    (⟨⟨fun f => ∫ k : H, f (x+k.val) ∂μ,by
      intro f g
      exact integral_add ((f.continuous.comp
        (continuous_const.add continuous_subtype_val)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) ((g.continuous.comp
        (continuous_const.add continuous_subtype_val)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))⟩,by
      intro a f
      exact integral_const_mul _ _⟩ : C(UnitAddTorus d,ℂ) →ₗ[ℂ] ℂ)
    (μ.real Set.univ) (by
      intro f
      rw [mul_comm]
      exact norm_integral_le_of_norm_le_const (ae_of_all _ fun k => f.norm_coe_le_norm (x+k.val)))

variable [μ.IsAddLeftInvariant]
omit [CompactSpace H] [IsFiniteMeasure μ] in
theorem integrate_test (m : d → ℤ) (u : H) (h : mFourier m u.val ≠ 1) :
    ∫ k : H, mFourier m k.val ∂μ = 0 := by
  have he := integral_add_left_eq_self (μ:=μ) (fun k : H => mFourier m k.val) u
  simp only [AddSubgroup.coe_add,harmonics_add,integral_const_mul] at he
  exact (mul_eq_zero.mp (show (mFourier m u.val-1) * (∫ k : H, mFourier m k.val ∂μ) = 0
    by rw [sub_mul,he,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr h)

end Katznelson.Lifting.Averaging
end
