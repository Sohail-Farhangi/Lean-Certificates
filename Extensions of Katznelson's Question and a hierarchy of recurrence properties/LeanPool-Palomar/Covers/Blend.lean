module
public import Covers.Biased
public import Covers.Feed

/-! The reset probability is the squared tail of the packed high signal. -/
@[expose] public section
noncomputable section
namespace Katznelson.Belief
open Set Filter Topology Function TopologicalSpace Routing

open Iris
namespace Law
variable {S : Set Profile}

def blend (p : S) (b : Bud) (μ : Law S) : Law S :=
  ⟨fun C => b.tail^2 * (point p).mass C + ‖b.head‖^2 * μ.mass C,certify
    (fun C => add_nonneg (mul_nonneg (sq_nonneg _) ((point p).bound C).1)
      (mul_nonneg (sq_nonneg _) (μ.bound C).1))
    (by rw [mass_top,mass_top,mul_one,mul_one,add_comm,b.rule])
    (fun C h => by
      have ha : μ.mass C = 0 := μ.property.2.2.1 C h
      have hb : (point p).mass C = 0 := (point p).property.2.2.1 C h
      rw [ha,hb,mul_zero,mul_zero,add_zero])
    (fun C D => by rw [μ.split C D,(point p).split C D]; ring)⟩

@[simp] theorem blend_zero (p : S) {b : Bud} (h : b.tail = 0) (μ : Law S) :
    blend p b μ = μ := by
  have hh := b.rule
  rw [h,zero_pow (by decide : 2 ≠ 0),add_zero] at hh
  apply Subtype.ext
  funext C
  change b.tail^2 * _ + ‖b.head‖^2 * μ.mass C = μ.mass C
  rw [h,hh,zero_pow (by decide : 2 ≠ 0),zero_mul,zero_add,one_mul]

theorem blend_cont (p : S) :
    Continuous (fun x : Bud × Law S => blend p x.1 x.2) :=
  (continuous_pi fun C => (((Bud.tail_cont.comp continuous_fst).pow 2).mul
    (continuous_const (y:=(point p).mass C))).add
    (((Bud.head_cont.comp continuous_fst).norm.pow 2).mul ((eval C).comp continuous_snd))).subtype_mk _

theorem blend_act (p : S) (b : Bud) (m : Iris.Order) (a : ℤ) (μ : Law S) :
    blend p (b.act m a) μ = blend p b μ := by
  have h : ‖(b.act m a).head‖^2 = ‖b.head‖^2 := by
    have he := (b.act m a).rule
    rw [Bud.act_tail] at he
    linarith [b.rule]
  apply Subtype.ext
  funext C
  simp only [blend,Bud.act_tail,h]

end Law

end Katznelson.Belief
end
