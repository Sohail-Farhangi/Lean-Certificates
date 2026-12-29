module
public import Katznelson.Tensor

/-! Tensor product of an arbitrary finite family; a rotation on one factor is enough. -/
@[expose] public section
noncomputable section
namespace Katznelson.Iris
open Set Topology Filter Function Spin
open scoped Quaternion

variable {I : Type} [Fintype I] [DecidableEq I]

def cube (x : I → Spin) : UnitVector (I → Bool) :=
  ⟨fun b => ∏ i, pixel (x i) (b i),by
    simp only [norm_prod,← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun i b => ‖pixel (x i) b‖^2)]
    have he (i : I) : ∑ b, ‖pixel (x i) b‖^2 = 1 := by
      rw [Fintype.sum_bool,add_comm]
      exact Spin.unit (x i)
    simp only [he,Finset.prod_const_one]⟩

theorem cube_cont : Continuous (cube (I:=I)) :=
  (continuous_pi fun b => continuous_finsetProd _ fun i _ =>
    (Tower.pixel_cont (b i)).comp (continuous_apply i)).subtype_mk _

theorem cube_turn {m : ℕ} (a : ℤ) {x y : I → Spin} {j : I}
    (h : y j = twist m a * x j) (e : ∀ i, i ≠ j → y i = x i) :
    cube y = UnitVector.turn (a • root m) (cube x) := by
  apply Subtype.ext
  funext b
  simp only [cube,UnitVector.turn]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i => pixel (x i) (b i)) (Finset.mem_univ j)]
  have hp : (∏ i ∈ Finset.univ.erase j, pixel (y i) (b i)) =
      ∏ i ∈ Finset.univ.erase j, pixel (x i) (b i) :=
    Finset.prod_congr rfl fun i hi => by rw [e i (Finset.mem_erase.mp hi).1]
  rw [hp,h,pixel_rotate,mul_assoc]
  simp [ch]

end Katznelson.Iris
end
