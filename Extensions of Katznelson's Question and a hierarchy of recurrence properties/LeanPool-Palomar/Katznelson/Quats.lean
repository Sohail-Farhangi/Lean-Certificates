module
public import Katznelson.Characters
public import Mathlib.Analysis.Quaternion

/-! Unit quaternions, written in left complex coordinates. -/
@[expose] public section
noncomputable section
namespace Katznelson
open scoped Quaternion

abbrev Spin := Metric.sphere (0 : ℍ) 1

def joinQ (a b : ℂ) : ℍ := ⟨a.re,a.im,b.re,b.im⟩

def J : ℍ := ⟨0,0,1,0⟩

theorem joinQ_sum (a b : ℂ) : joinQ a b = (a : ℍ) + (b : ℍ)*J := by
  ext <;> simp [joinQ,J]

theorem joinQ_mul (c a b : ℂ) :
    joinQ (c*a) (c*b) = (c:ℍ) * joinQ a b := by
  rw [joinQ_sum,joinQ_sum,Quaternion.coeComplex_mul,Quaternion.coeComplex_mul,
    mul_add,mul_assoc]

theorem joinQ_norm (a b : ℂ) : ‖joinQ a b‖^2 = ‖a‖^2 + ‖b‖^2 := by
  rw [sq,← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def']
  simp only [joinQ,Complex.sq_norm, Complex.normSq_apply]
  ring

theorem joinQ_norm_one (a b : ℂ) (h : ‖a‖^2+‖b‖^2 = 1) : joinQ a b ∈ Spin := by
  rw [Metric.mem_sphere,dist_zero_right]
  nlinarith [joinQ_norm a b,norm_nonneg (joinQ a b)]

theorem complex_cont : Continuous (fun a : ℂ => (a:ℍ)) :=
  Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional

theorem joinQ_cont {X : Type} [TopologicalSpace X] {a b : X → ℂ}
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun x => joinQ (a x) (b x)) := by
  simp_rw [joinQ_sum]
  exact (complex_cont.comp ha).add ((complex_cont.comp hb).mul continuous_const)

namespace Spin

theorem norm (q : Spin) : ‖q.val‖ = 1 := by simp

def z (q : Spin) : ℂ := ⟨q.val.re,q.val.imI⟩
def w (q : Spin) : ℂ := ⟨q.val.imJ,q.val.imK⟩
@[simp] theorem join_zw (q : Spin) : joinQ (z q) (w q) = q.val := rfl
theorem unit (q : Spin) : ‖z q‖^2 + ‖w q‖^2 = 1 := by
  rw [← joinQ_norm,join_zw,norm,one_pow]

theorem z_cont : Continuous z := by
  have h : z = fun q : Spin => (q.val.re:ℂ) + q.val.imI * Complex.I :=
    funext fun q => (Complex.re_add_im (z q)).symm
  rw [h]
  exact (Complex.continuous_ofReal.comp (Quaternion.continuous_re.comp continuous_subtype_val)).add
    ((Complex.continuous_ofReal.comp (Quaternion.continuous_imI.comp
      continuous_subtype_val)).mul continuous_const)

theorem w_cont : Continuous w := by
  have h : w = fun q : Spin => (q.val.imJ:ℂ) + q.val.imK * Complex.I :=
    funext fun q => (Complex.re_add_im (w q)).symm
  rw [h]
  exact (Complex.continuous_ofReal.comp (Quaternion.continuous_imJ.comp continuous_subtype_val)).add
    ((Complex.continuous_ofReal.comp (Quaternion.continuous_imK.comp
      continuous_subtype_val)).mul continuous_const)

def rot (a : Torus) : Spin := ⟨(a.toCircle.val : ℍ),by
  have he : (a.toCircle.val : ℍ) = joinQ (ch 1 a) 0 := by simp [ch,joinQ_sum]
  rw [he]
  exact joinQ_norm_one _ _ (by simp)⟩

theorem rot_cont : Continuous rot :=
  (complex_cont.comp AddCircle.continuous_toCircle.subtype_val).subtype_mk _

@[simp] theorem rot_zero : rot 0 = 1 := by
  apply Subtype.ext
  simp [rot]

theorem rot_add (a b : Torus) : rot (a+b) = rot a * rot b := by
  apply Subtype.ext
  simp [rot, AddCircle.toCircle_add,Quaternion.coeComplex_mul]

theorem rot_join (a : Torus) (q : Spin) :
    (rot a * q).val = joinQ (ch 1 a * z q) (ch 1 a * w q) := by
  rw [joinQ_mul,join_zw,Metric.unitSphere.coe_mul]
  simp [rot,ch]

theorem z_rot (a : Torus) (q : Spin) : z (rot a * q) = ch 1 a * z q := by
  unfold z
  rw [rot_join]
  rfl

theorem w_rot (a : Torus) (q : Spin) : w (rot a * q) = ch 1 a * w q := by
  unfold w
  rw [rot_join]
  rfl

end Spin
end Katznelson
end
