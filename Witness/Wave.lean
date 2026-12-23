module
public import Witness.Circle
/-! Uniform approximation with a chosen entire extension, obtained by
linear induction on the Fourier span. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

structure Wave where
  p : C(C1,ℝ)
  ext : ℂ → ℂ
  diff : Differentiable ℂ ext
  agrees : ∀ t : ℝ, (ext t).re = p (wrap t)

theorem extend_span {f : C(C1,ℂ)} (hf : f ∈ Submodule.span ℂ (range (@fourier 1))) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ ∀ t : ℝ, P t = f (wrap t) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨i,rfl⟩ := h
    refine ⟨fun z => Complex.exp (2 * ↑Real.pi * Complex.I * (i:ℂ) * z / ((1:ℝ):ℂ)),
      by fun_prop,fun t => ?_⟩
    exact fourier_coe_apply.symm
  | zero => exact ⟨fun _ => 0,differentiable_const _,fun _ => rfl⟩
  | add f g _ _ ih ig =>
    obtain ⟨P,hP,h⟩ := ih
    obtain ⟨Q,hQ,k⟩ := ig
    refine ⟨P+Q,hP.add hQ,fun t => ?_⟩
    rw [Pi.add_apply,h,k]; rfl
  | smul c f _ ih =>
    obtain ⟨P,hP,h⟩ := ih
    refine ⟨c • P,hP.const_smul c,fun t => ?_⟩
    rw [Pi.smul_apply,h]; rfl

theorem approximate_wave (g : C(C1,ℝ)) {δ : ℝ} (hd : 0 < δ) :
    ∃ w : Wave, ∀ x, |w.p x - g x| < δ := by
  let u : C(C1,ℂ) := ⟨fun x => g x,by fun_prop⟩
  have hu : u ∈ (Submodule.span ℂ (range (@fourier 1))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨f,hf,he⟩ := Metric.mem_closure_iff.mp
    (show u ∈ closure (↑(Submodule.span ℂ (range (@fourier 1))) : Set C(C1,ℂ)) from hu) δ hd
  obtain ⟨P,hP,h⟩ := extend_span hf
  refine ⟨⟨⟨fun t => (f t).re,by fun_prop⟩,P,hP,fun t => by rw [h]; rfl⟩,?_⟩
  intro x
  rw [dist_comm] at he
  have hx := (ContinuousMap.dist_apply_le_dist x).trans_lt he
  rw [dist_eq_norm] at hx
  exact (Complex.abs_re_le_norm _).trans_lt hx
end Witness.Torus
