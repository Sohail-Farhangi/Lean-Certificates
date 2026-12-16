module
public import Katznelson.Tempo

/-! Fuse two independent phase inputs. Here smoothing has already
reduced the first slot to S³, so four complex coordinates suffice. -/
@[expose] public section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin

def tensor (u v : Spin) : UnitVector (Bool × Bool) :=
  ⟨fun i => pixel u i.1 * pixel v i.2,by
    rw [Fintype.sum_prod_type]
    simp only [norm_mul,mul_pow,← Finset.mul_sum]
    simp only [Fintype.sum_bool,pixel,↓reduceIte,Bool.false_eq_true]
    rw [add_comm (‖w v‖^2),Spin.unit,mul_one,mul_one,add_comm,Spin.unit]⟩

theorem pixel_cont (i : Bool) : Continuous (fun x : Spin => pixel x i) := by
  cases i
  · exact z_cont
  exact w_cont

theorem tensor_cont : Continuous (Function.uncurry tensor) :=
  (continuous_pi fun i : Bool × Bool => ((pixel_cont i.1).comp continuous_fst).mul
    ((pixel_cont i.2).comp continuous_snd)).subtype_mk _

theorem tensor_left (s : ℕ) (u v : Spin) :
    tensor (rot (root s)*u) v = UnitVector.turn (root s) (tensor u v) := by
  apply Subtype.ext
  funext i
  simp only [tensor,UnitVector.turn,← twist_one,pixel_rotate,mul_assoc]

theorem tensor_right (s : ℕ) (u v : Spin) :
    tensor u (rot (root s)*v) = UnitVector.turn (root s) (tensor u v) := by
  apply Subtype.ext
  funext i
  simp only [tensor,UnitVector.turn,← twist_one,pixel_rotate,mul_left_comm]

structure Fusion (b : ℕ) where
  s : ℕ
  order : 2 ≤ s
  P : Spin → Spin → Spin
  cont : Continuous (Function.uncurry P)
  left : ∀ u v, P (rot (root s)*u) v = rot (root b)*P u v
  right : ∀ u v, P u (rot (root s)*v) = rot (root b)*P u v

theorem fusion {b : ℕ} (hb : 2 ≤ b) : Nonempty (Fusion b) := by
  obtain ⟨s,hs,_,f,hf,he⟩ := finite_sphere (Bool × Bool) hb
  refine ⟨s,hs,fun u v => f (tensor u v),hf.comp tensor_cont,fun u v => ?_,fun u v => ?_⟩
  · rw [tensor_left]
    simpa using he 1 (tensor u v)
  rw [tensor_right]
  simpa using he 1 (tensor u v)

end Katznelson.Tower
end
