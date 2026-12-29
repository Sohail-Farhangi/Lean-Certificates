module
public import Covers.WheelTurn

/-! Complex coordinates for the two radial operations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Iris
open Set Topology Filter Function Spin
open scoped Quaternion

def coords (x : ℍ) (b : Bool) : ℂ :=
  if b then ⟨x.imJ,x.imK⟩ else ⟨x.re,x.imI⟩

theorem coords_cont (b : Bool) : Continuous (fun x => coords x b) := by
  have h : (fun x => coords x b) = fun x =>
      ((coords x b).re:ℂ) + (coords x b).im * Complex.I :=
    funext fun _ => (Complex.re_add_im _).symm
  rw [h]
  cases b
  · exact (Complex.continuous_ofReal.comp Quaternion.continuous_re).add
      ((Complex.continuous_ofReal.comp Quaternion.continuous_imI).mul continuous_const)
  exact (Complex.continuous_ofReal.comp Quaternion.continuous_imJ).add
    ((Complex.continuous_ofReal.comp Quaternion.continuous_imK).mul continuous_const)

theorem coords_norm (x : ℍ) : ∑ b, ‖coords x b‖^2 = ‖x‖^2 := by
  rw [Fintype.sum_bool,add_comm]
  exact (joinQ_norm (coords x false) (coords x true)).symm

theorem coords_turn (m : Order) (a : ℤ) (x : ℍ) (b : Bool) :
    coords (R m a x) b = ch a (root m.val) * coords x b := by
  have h : R m a x = joinQ (ch a (root m.val) * coords x false)
      (ch a (root m.val) * coords x true) := by
    rw [joinQ_mul]
    change (rot (a • root m.val)).val * x = (ch a (root m.val):ℍ) * x
    simp [rot,ch]
  rw [h]
  cases b <;> rfl

def join (a b : ℍ) : Four → ℂ :=
  fun i => coords (if i.1 then b else a) i.2
def tens (a b : ℍ) : Four → ℂ := fun i => coords a i.1 * coords b i.2

theorem join_cont : Continuous (uncurry join) := by
  apply continuous_pi
  rintro ⟨b,i⟩
  cases b
  · exact (coords_cont i).comp continuous_fst
  exact (coords_cont i).comp continuous_snd

theorem tens_cont : Continuous (uncurry tens) :=
  continuous_pi fun i =>
    ((coords_cont i.1).comp continuous_fst).mul ((coords_cont i.2).comp continuous_snd)

theorem join_size (a b : ℍ) : size (join a b) = ‖a‖^2 + ‖b‖^2 := by
  rw [size,Fintype.sum_prod_type,Fintype.sum_bool]
  change (∑ i, ‖coords b i‖^2) + (∑ i, ‖coords a i‖^2) = _
  rw [coords_norm,coords_norm,add_comm]

theorem tens_size (a b : ℍ) : size (tens a b) = ‖a‖^2 * ‖b‖^2 := by
  simp only [size,Fintype.sum_prod_type,tens,norm_mul,mul_pow,
    ← Finset.mul_sum,← Finset.sum_mul,coords_norm]

end Katznelson.Iris
end
