module
public import Revision.AJBox

/-! A vector orthogonal over the reals to all complex products vanishes. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock
open scoped BoundedContinuousFunction ComplexConjugate
namespace Joining
namespace Law
variable {Z : Process} (J : Law Z)
theorem scale (w : Word Z) (r : ℂ) :
    (J.cyl ((0,Signal.const Z r)::w)).vec = r • (J.cyl w).vec := by
  apply Lp.ext
  apply (J.cyl_ae _).trans
  symm
  apply (Lp.coeFn_smul _ _).trans
  filter_upwards [J.cyl_ae w] with z hz
  rw [Pi.smul_apply,hz]
  rfl

theorem test_zero (u : J.H) (hu : ∀ w, ⟪(J.cyl w).vec,u⟫ = 0) (w : Word Z) :
    inner ℂ (J.cyl w).vec u = 0 := by
  have h (a : Word Z) : (inner ℂ (J.cyl a).vec u).re = 0 :=
    (Law.real_complex (A:=J.seq) _ _).symm.trans (hu a)
  apply Complex.ext
  · exact h w
  have hi := h ((0,Signal.const Z Complex.I)::w)
  rw [J.scale,inner_smul_left] at hi
  simpa using hi

theorem box_int (u : J.H) (hu : ∀ w, ⟪(J.cyl w).vec,u⟫ = 0)
    (A : Set (Path Z)) (hA : A ∈ Boxes Z) :
    ∫ z in A, u z ∂(J.ξ : Measure (Path Z)) = 0 := by
  obtain ⟨ha,w,hw⟩ := hA
  have h := J.test_zero u hu w
  rw [L2.inner_def] at h
  refine (integral_indicator (μ:=(J.ξ : Measure (Path Z))) (f:=fun z : Path Z => u z) ha).symm.trans ?_
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [J.cyl_ae w] with z hz
  rw [hz,RCLike.inner_apply,hw]
  by_cases h' : z ∈ A <;> simp [h']

theorem total (u : J.H) (hu : ∀ w, ⟪(J.cyl w).vec,u⟫ = 0) : u = 0 := by
  have hi : Integrable u J.seq.μ := (Lp.memLp u).integrable (by norm_num)
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 J.seq.μ).symm
  apply ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => hi.integrableOn)
  exact fun s hs _ => all_boxes (Z:=Z) hi (J.box_int u hu) s hs
end Law
end Joining

end Katznelson.Lifting.Averaging
end
