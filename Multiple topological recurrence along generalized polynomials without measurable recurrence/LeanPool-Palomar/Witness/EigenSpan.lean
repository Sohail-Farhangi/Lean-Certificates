module
public import Witness.Concepts
public import Witness.Limits

/-! The lower distal-rank bound in the Hilbert space itself, hence
unchanged by completing the sigma algebra. -/
@[expose] public section
noncomputable section
namespace Witness
open MeasureTheory Filter Set
variable {X : Type*} [MeasurableSpace X] {T : Dyn X} {S : Set ℕ} {J : X → X}

theorem eigen_of_scalar {f : Lp ℂ 2 T.measure} {z : ℂ}
    (h : T.koopmanRep step f = z • f) : Eigen T.koopmanRep f := by
  by_cases hf : f = 0
  · exact ⟨1,norm_one,by rw [hf,map_zero,smul_zero]⟩
  have he := congrArg norm h
  rw [LinearIsometryEquiv.norm_map,norm_smul] at he
  refine ⟨z,?_,h⟩
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hf) (he.symm.trans (one_mul _).symm)

theorem FlipLimit.not_purePoint (hf : FlipLimit T J S) (hr : ColorReturns S)
    {A : Set X} (ha : MeasurableSet A) (hJ : ∀ x, J x ∈ A ↔ x ∉ A) :
    ¬ PurePoint T := by
  let F : Lp ℂ 2 T.measure →L[ℂ] Lp ℂ 2 T.measure :=
    (pull hf.preserves hf.twice).toContinuousLinearEquiv.toContinuousLinearMap -
      ContinuousLinearMap.id ℂ _
  let E := {f | ∃ z : ℂ, T.koopmanRep step f = z • f}
  have hle : Submodule.span ℂ E ≤ F.ker := by
    apply Submodule.span_le.mpr
    rintro f ⟨z,h⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hf.strong.fixed hr (eigen_of_scalar h)))
  have ht := (Submodule.span ℂ E).topologicalClosure_minimal hle F.isClosed_ker
  intro h
  rw [show (Submodule.span ℂ E).topologicalClosure = ⊤ from h] at ht
  let f := indicatorConstLp 2 ha (measure_ne_top T.measure A) (1 : ℂ)
  have hfix : pull hf.preserves hf.twice f = f :=
    sub_eq_zero.mp (show F f = 0 from LinearMap.mem_ker.mp (ht (Submodule.mem_top : f ∈ ⊤)))
  have h₁ : ⇑f =ᵐ[T.measure] A.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn
  have h₂ := pull_ae hf.preserves hf.twice f
  rw [hfix] at h₂
  obtain ⟨x,hx⟩ := ((h₁.symm.trans h₂).trans
    (hf.preserves.quasiMeasurePreserving.ae_eq_comp h₁)).exists
  by_cases hx' : x ∈ A <;> simp [Set.indicator,hJ,hx'] at hx

end Witness
