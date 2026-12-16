module
public import Katznelson.Tensor

/-! The same reducing map and the same cyclic order work at every accuracy.
This strengthening of Reducer and Blend makes the periodic interpolation continuous. -/
@[expose] public section
noncomputable section
namespace Katznelson.Glasner
open Spin Tower FiniteRotation

theorem stable_reducer (ι : Type) [Fintype ι] [Nonempty ι] {m : ℕ} (hm : 2 ≤ m) :
    ∃ (s : ℕ) (g : (ι → ℂ) → Spin), ∀ ε : ℝ, 0 < ε →
      ∃ R : Reducer ι m ε, R.s = s ∧ R.g = g := by
  classical
  obtain ⟨s,hs,_,f,hf,he⟩ := finite_sphere ι hm
  let g (x : ι → ℂ) := if h : x ≠ 0 then f (euclid (radial x h)) else 1
  refine ⟨s,g,fun ε hε => ?_⟩
  have hc : UniformContinuous (f ∘ euclid) :=
    CompactSpace.uniformContinuous_of_continuous (hf.comp euclid_cont)
  obtain ⟨ρ,hρ,hco⟩ := Metric.uniformContinuous_iff.mp hc ε hε
  refine ⟨⟨s,hs,ρ/4,by positivity,g,fun b x y hx hy hb => ?_⟩,rfl,rfl⟩
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have ht : ‖y - ch b (root s) • x‖ ≤ ρ/4 * ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr hb
  have hr := radial_dist _ _ (spun_ne s b hx) hy
  rw [norm_smul,ch_norm,one_mul] at hr
  have hdist : dist (radial y hy) (radial _ (spun_ne s b hx)) < ρ := by
    apply lt_of_mul_lt_mul_left _ hp.le
    nlinarith
  have heq := hco hdist
  simp only [Function.comp_apply] at heq
  rw [euclid_radial s b x hx,he] at heq
  simpa only [g,dite_eq_left hx,dite_eq_left hy] using heq

def Smooth {m : ℕ} {δ : ℝ} (A : Blender Bool m δ) :=
  ∀ ε : ℝ, 0 < ε → ∃ B : Blender Bool m ε, B.s = A.s ∧ B.g = A.g

theorem smooth {m : ℕ} {δ : ℝ} (hm : 2 ≤ m) (hδ : 0 < δ) :
    ∃ A : Blender Bool m δ, Smooth A := by
  obtain ⟨s,g,hu⟩ := stable_reducer (Bool × Bool) hm
  have aux (ε : ℝ) (hε : 0 < ε) :
      ∃ A : Blender Bool m ε, A.s = s ∧ A.g = fun w F => g (blendVec w F) := by
    obtain ⟨R,hs,hg⟩ := hu ε hε
    have ht := R.pos
    refine ⟨⟨R.s,R.order,R.tol/4,by positivity,fun w F => R.g (blendVec w F),?_⟩,hs,funext fun w => funext fun F => congrFun hg (blendVec w F)⟩
    intro a w v F G hw hv hweight h
    have hl := hw.lower F
    have hl' := hv.lower G
    refine (R.ok a _ _ (norm_pos_iff.mp (by linarith)) (norm_pos_iff.mp (by linarith)) ?_).le
    rintro ⟨i,b⟩
    have he := weighted_pixel (hw.1 i).1 (hv.1 i).1 (hw.1 i).2 (by positivity)
      (hweight i) b (h i)
    rw [pixel_rotate,mul_left_comm (w i:ℂ)] at he
    exact he.trans (by nlinarith)
  obtain ⟨A,h₁,h₂⟩ := aux δ hδ
  exact ⟨A,by unfold Smooth; rw [h₁,h₂]; exact aux⟩

theorem weave_cont {m Q : ℕ} {δ : ℝ} {A : Blender Bool m δ} (h : Smooth A)
    (f : ZMod Q → Spin) : Continuous (weave A f) := by
  apply UniformContinuous.continuous
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨B,_,hB⟩ := h _ (half_pos hε)
  have he : weave A f = weave B f := by unfold weave; rw [hB]
  rw [he]
  have hp := B.pos
  refine ⟨min (1/8) (B.tol/8),by positivity,fun x y hxy => ?_⟩
  rw [Real.dist_eq] at hxy
  exact (weave_slow B f hxy.le).trans_lt (half_lt_self hε)

end Katznelson.Glasner
end
