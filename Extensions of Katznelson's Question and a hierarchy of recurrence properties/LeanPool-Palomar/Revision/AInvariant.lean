module
public import Revision.AHaar

/-! Vanishing against every character of a torus determines a translated subgroup law. -/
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
    [IsFiniteMeasure μ] [μ.IsAddLeftInvariant]

theorem translated (x : UnitAddTorus d)
    (hd : ∀ m, (∀ a : H, mFourier m a.val = 1) → mFourier m x = 1) :
    translate H μ x = translate H μ 0 := by
  let D := translate H μ x - translate H μ 0
  have he (m : d → ℤ) : D (mFourier m) = 0 := by
    change (∫ a : H, mFourier m (x+a.val) ∂μ) -
      (∫ a : H, mFourier m (0+a.val) ∂μ) = 0
    simp only [zero_add,harmonics_add,integral_const_mul]
    by_cases h : ∀ a : H, mFourier m a.val = 1
    · rw [hd m h,one_mul,sub_self]
    push Not at h
    obtain ⟨a,ha⟩ := h
    rw [integrate_test H μ m a ha,mul_zero,sub_self]
  have hsub : Submodule.span ℂ (Set.range (mFourier (d:=d))) ≤
      LinearMap.ker D.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m,rfl⟩
    exact he m
  have hs := Submodule.topologicalClosure_minimal _ hsub D.isClosed_ker
  rw [span_mFourier_closure_eq_top] at hs
  ext1 f
  exact sub_eq_zero.mp (show D f = 0 from hs (Submodule.mem_top))

end Katznelson.Lifting.Averaging
end
