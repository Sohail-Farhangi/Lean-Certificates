module
public import Revision.Charged
public import Revision.Scalars
public import Katznelson.Quats
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Simultaneous continuous sphere coordinates of any two torsion weights. -/
@[expose] public section
noncomputable section
namespace Katznelson.CentralShift
open Finset
open Spin

variable {m : ℕ} [NeZero m]

theorem primitive : IsPrimitiveRoot (ch 1 (root m)) m := by
  refine IsPrimitiveRoot.mk_of_lt _ (NeZero.pos m) (ch_order (NeZero.pos m)) ?_
  intro l hl ht
  rw [← ch_nat,show ch (l:ℤ) (root m) = ch 1 ((l:ℤ) • root m) by simp [ch]]
  exact ch_one_ne (root_nonzero (by omega) (by omega))

theorem single {a : ℂ} (ha : a^m = 1) (u : Spin → ℂ) (hu : Continuous u)
    (hr : ∀ x, u (rot (root m)*x) = ch 1 (root m)*u x) :
    ∃ f : Spin → ℂ, Continuous f ∧ (∀ x, f (rot (root m)*x) = a*f x) ∧
      ∀ x, f x = 0 → u x = 0 := by
  obtain ⟨i,_,hi⟩ := primitive.eq_pow_of_pow_eq_one ha
  refine ⟨charged i ∘ u,(charged_cont _).comp hu,fun x => ?_,fun x hx => ?_⟩
  · simp only [Function.comp_apply,hr,charged_step,ch_nat,hi]
  exact of_not_not fun h => charged_nonzero i h hx

theorem phase_norm {a : ℂ} (ha : a^m = 1) : ‖a‖ = 1 := by
  obtain ⟨i,_,rfl⟩ := primitive.eq_pow_of_pow_eq_one ha
  rw [norm_pow,ch_norm,one_pow]

theorem dual_phase {a b : ℂ} (ha : a^m = 1) (hb : b^m = 1) :
    ∃ f g : Spin → ℂ, Continuous f ∧ Continuous g ∧
      (∀ x, ‖f x‖^2 + ‖g x‖^2 = 1) ∧
      (∀ x, f (rot (root m)*x) = a * f x) ∧
      ∀ x, g (rot (root m)*x) = b * g x := by
  obtain ⟨u,hu,ru,zu⟩ := single ha z z_cont (z_rot _)
  obtain ⟨v,hv,rv,zv⟩ := single hb w w_cont (w_rot _)
  let r (x : Spin) := Real.sqrt (‖u x‖^2+‖v x‖^2)
  have hr (x : Spin) : 0 < r x := by
    apply Real.sqrt_pos.mpr
    by_contra! h
    have h₁ : u x = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v x‖])
    have h₂ : v x = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖u x‖])
    have hh := Spin.unit x
    rw [zu x h₁,zv x h₂] at hh
    norm_num at hh
  have hc : Continuous (fun x => (r x:ℂ)) :=
    Complex.continuous_ofReal.comp ((hu.norm.pow 2).add (hv.norm.pow 2)).sqrt
  have he (x : Spin) : (r x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr x).ne'
  have hs (x : Spin) : r (rot (root m) * x) = r x := by
    simp only [r,ru,rv,norm_mul,phase_norm ha,phase_norm hb,one_mul]
  refine ⟨fun x => u x/r x,fun x => v x/r x,hu.div hc he,hv.div hc he,?_,?_,?_⟩
  · intro x
    rw [norm_div,norm_div,Complex.norm_real,Real.norm_of_nonneg (hr x).le,
      div_pow,div_pow,← add_div,div_eq_iff (pow_ne_zero 2 (hr x).ne'),one_mul]
    exact (Real.sq_sqrt (by positivity)).symm
  · intro x; simp only [hs,ru,mul_div_assoc]
  intro x; simp only [hs,rv,mul_div_assoc]

end Katznelson.CentralShift
end
