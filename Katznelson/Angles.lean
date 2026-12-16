module
public import Katznelson.Quats
public import Katznelson.Surface

/-! The join parametrization of the unit 3-sphere, including a
description of exactly when two triples represent the same point. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sphere
open Spin Topology

def ray (s : ℝ) (u : Torus) := (Real.sqrt s : ℂ) * ch 1 u
theorem ray_cont {X : Type} [TopologicalSpace X] {s : X → ℝ} {u : X → Torus}
    (hs : Continuous s) (hu : Continuous u) : Continuous (fun x => ray (s x) (u x)) :=
  (Complex.continuous_ofReal.comp hs.sqrt).mul ((ch_cont 1).comp hu)
theorem ray_norm (s : ℝ) (u : Torus) : ‖ray s u‖ = Real.sqrt s := by
  rw [ray,norm_mul,ch_norm,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_one]

@[simp] theorem ray_zero (u : Torus) : ray 0 u = 0 := by simp [ray]
theorem ray_shift (s : ℝ) (u v : Torus) : ray s (u+v) = ch 1 u * ray s v := by
  rw [ray,ray,ch_add']; ring

theorem ray_inj {s : ℝ} {u v : Torus} (hs : 0 < s) (he : ray s u = ray s v) : u = v := by
  have h₁ : ch 1 u = ch 1 v :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne') he
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  simpa [ch] using h₁

theorem polar (z : ℂ) : ∃ u : Torus, ray (‖z‖^2) u = z := by
  by_cases h : z = 0
  · exact ⟨0,by simp [h]⟩
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr h
  let a : Circle := ⟨z / (‖z‖:ℂ),by
    change z / (‖z‖:ℂ) ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_div,Complex.norm_real,
      Real.norm_of_nonneg hp.le,div_self hp.ne']⟩
  obtain ⟨u,hu⟩ := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).surjective a
  rw [AddCircle.homeomorphCircle_apply] at hu
  refine ⟨u,?_⟩
  rw [ray,Real.sqrt_sq hp.le,ch,one_smul,hu]
  exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hp.ne')

def atSpin (t : Time) (u v : Torus) : Spin :=
  ⟨joinQ (ray (1-t.val) u) (ray t.val v),joinQ_norm_one _ _ (by
    rw [ray_norm,ray_norm,Real.sq_sqrt (sub_nonneg.mpr t.property.2),
      Real.sq_sqrt t.property.1,sub_add_cancel])⟩

def chart : Surface Spin where
  q := atSpin
  cont := by
    have ht : Continuous (fun x : Params => x.1.val) := continuous_fst.subtype_val
    exact (joinQ_cont (ray_cont (continuous_const.sub ht) continuous_snd.fst)
      (ray_cont ht continuous_snd.snd)).subtype_mk _
  left a b d := by simp [atSpin]
  right a b d := by simp [atSpin]

def flatten (x : Params) := atSpin x.1 x.2.1 x.2.2

theorem flatten_cont : Continuous flatten := chart.cont

theorem flatten_onto : Function.Surjective flatten := by
  intro q
  obtain ⟨u,hu⟩ := polar (z q)
  obtain ⟨v,hv⟩ := polar (w q)
  have hn := unit q
  let t : Time := ⟨‖w q‖^2,sq_nonneg _,by linarith [sq_nonneg ‖z q‖]⟩
  refine ⟨(t,u,v),?_⟩
  apply Subtype.ext
  change joinQ (ray (1-‖w q‖^2) u) (ray (‖w q‖^2) v) = q.val
  rw [show 1-‖w q‖^2 = ‖z q‖^2 by linarith,hu,hv,join_zw]

theorem flatten_fiber (x y : Params) (h : flatten x = flatten y) : Seam x y := by
  have hv : ray x.1.val x.2.2 = ray y.1.val y.2.2 := congrArg w h
  have hu : ray (1-x.1.val) x.2.1 = ray (1-y.1.val) y.2.1 := congrArg z h
  have he := congrArg (fun z : ℂ => ‖z‖^2) hv
  simp only [ray_norm, Real.sq_sqrt x.1.property.1,Real.sq_sqrt y.1.property.1] at he
  rw [← he] at hu hv
  refine ⟨Subtype.ext he,fun hn => ray_inj ?_ hu,fun hn => ray_inj ?_ hv⟩
  · exact sub_pos.mpr (lt_of_le_of_ne x.1.property.2 (fun h' => hn (Subtype.ext h')))
  exact lt_of_le_of_ne x.1.property.1 (fun h' => hn (Subtype.ext h'.symm))

theorem chart_one : chart.q 0 0 0 = 1 := by
  apply Subtype.ext
  simp [chart,atSpin,ray,joinQ_sum]

def shiftPhase (a : Torus) (x : Params) : Params := (x.1,a+x.2.1,a+x.2.2)

theorem flatten_shift (a : Torus) (x : Params) :
    flatten (shiftPhase a x) = rot a * flatten x := by
  apply Subtype.ext
  rw [rot_join]
  change joinQ (ray (1-x.1.val) (a+x.2.1)) (ray x.1.val (a+x.2.2)) = _
  rw [ray_shift,ray_shift]
  rfl

end Katznelson.Sphere
end
