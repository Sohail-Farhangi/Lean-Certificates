module

public import NilBohr.LeibmanDefs
public import NilBohr.PolynomialCoordinates

/-! # Evaluating polynomial maps with auxiliary integer parameters

We retain a pair of evaluations. In both evaluations the integer
parameters are identical, but in the second the time variable is zero.
Finite differencing in the newest integer parameter proves stability of
this comparison under adjoining another rounded expression.
-/

@[expose] public section
noncomputable section
namespace NilBohr.Malcev

open Arithmetic Function Polynomial Multiplicative

variable {A B G H : Type} [AddCommMonoid A] [AddCommMonoid B] [Group G] [Group H]

theorem Vanish.map {f : A → G} {k : ℕ} (hf : Vanish k f) (p : G →* H) :
    Vanish k (fun a => p (f a)) := by
  induction k generalizing f with
  | zero =>
    intro a
    exact (congrArg p (hf a)).trans (map_one _)
  | succ k ih =>
    intro u
    unfold D
    simpa only [D,map_mul,map_inv] using ih (hf u)

theorem Poly.map {f : A → G} (hf : Poly f) (p : G →* H) :
    Poly (fun a => p (f a)) := by
  obtain ⟨k,hk⟩ := hf
  exact ⟨k,hk.map p⟩

theorem Vanish.comp {f : A → G} {k : ℕ} (hf : Vanish k f) (p : B →+ A) :
    Vanish k (fun b => f (p b)) := by
  induction k generalizing f with
  | zero => exact fun b => hf _
  | succ k ih =>
    intro u
    unfold D
    simpa only [D,map_add] using ih (hf (p u))

theorem Poly.comp {f : A → G} (hf : Poly f) (p : B →+ A) :
    Poly (fun b => f (p b)) := by
  obtain ⟨k,hk⟩ := hf
  exact ⟨k,hk.comp p⟩

theorem Poly.restrict {K : Subgroup G} {f : A → K} (hf : Poly (fun a => (f a : G))) :
    Poly f := by
  obtain ⟨k,h⟩ := hf
  refine ⟨k,?_⟩
  induction k generalizing f with
  | zero => exact fun x => Subtype.ext (h x)
  | succ k ih =>
    intro u
    exact ih (f := D u f) (h u)

theorem Poly.smulZ (x : G) : Poly (fun n : ℤ => x ^ n) := by
  refine ⟨2,fun u v n => ?_⟩
  have e (m : ℤ) : D u (fun n : ℤ => x ^ n) m = x^u := by
    simp only [D,add_comm m u,zpow_add,mul_inv_cancel_right]
  rw [D,e,e,mul_inv_cancel]

theorem Poly.real {f : ℕ → Multiplicative ℝ} (hf : Poly f) :
    Scalar (fun n => (f n).toAdd) := by
  obtain ⟨k,hk⟩ := hf
  induction k generalizing f with
  | zero =>
    change ∀ n, f n = 1 at hk
    simp only [hk]
    exact Scalar.const _
  | succ k ih =>
    apply Scalar.integrate
    simpa only [D,toAdd_mul,toAdd_inv,sub_eq_add_neg] using ih (f := D 1 f) (hk 1)

/-- The specialization comparison to be maintained throughout the
successive kernel construction. -/
def Test (a b : ℕ → A) : Prop :=
  ∀ F : A → Multiplicative ℝ, Poly F →
    Expansion (fun n => (F (a n)).toAdd) (fun n => (F (b n)).toAdd)

theorem initial_test : Test (fun n => n) (fun _ => (0 : ℕ)) := by
  intro F hF
  obtain ⟨p,hp⟩ := hF.real
  simpa only [hp,Nat.cast_zero] using Expansion.polynomial p

theorem antidifference (p : ℝ[X]) :
    ∃ q : ℝ[X], q.eval 0 = 0 ∧ ∀ t : ℝ, q.eval (t+1) - q.eval t = p.eval t := by
  obtain ⟨q,hq⟩ := sum_polynomial p
  refine ⟨q,by simpa using (hq 0).symm,?_⟩
  have e : q.comp (X+1) - q = p := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
    rintro _ ⟨n,rfl⟩
    simp only [Set.mem_ofPred_eq,eval_sub,eval_comp,eval_add,eval_X,eval_one,
      ← Nat.cast_succ,← hq,Finset.sum_range_succ,add_sub_cancel_left]
  intro t
  rw [← e]
  simp only [eval_sub,eval_comp,eval_add,eval_X,eval_one]

inductive Param (a b : ℕ → A) : (A → ℤ → ℝ) → Prop where
  | term (f : A → ℝ) (hf : Expansion (fun d => f (a d)) (fun d => f (b d))) (p : ℝ[X]) :
      Param a b (fun x t => f x * p.eval (t : ℝ))
  | add {f g} (hf : Param a b f) (hg : Param a b g) :
      Param a b (fun x t => f x t + g x t)

namespace Param

variable {a b : ℕ → A} {f : A → ℤ → ℝ}

omit [AddCommMonoid A] in
theorem primitive (h : Param a b f) :
    ∃ g, Param a b g ∧ (∀ x, g x 0 = 0) ∧ ∀ x t, g x (t+1) - g x t = f x t := by
  induction h with
  | term u hu p =>
    obtain ⟨q,h0,hq⟩ := antidifference p
    exact ⟨_,term u hu q,by simp [h0],by intro x t; simp only [Int.cast_add,Int.cast_one,← mul_sub,hq]⟩
  | add _ _ ih ik =>
    obtain ⟨u,hu,h0,h1⟩ := ih
    obtain ⟨v,hv,k0,k1⟩ := ik
    exact ⟨_,hu.add hv,by simp [h0,k0],fun x t => by rw [add_sub_add_comm,h1,k1]⟩


omit [AddCommMonoid A] in
theorem constant {g : A → ℝ} (h : Expansion (fun n => g (a n)) (fun n => g (b n))) :
    Param a b (fun x _ => g x) := by
  simpa only [eval_one,mul_one] using term g h 1

omit [AddCommMonoid A] in
theorem step (h : Param a b (fun x t => f x (t+1) - f x t))
    (h0 : Expansion (fun n => f (a n) 0) (fun n => f (b n) 0)) : Param a b f := by
  obtain ⟨g,hg,hz,he⟩ := h.primitive
  have eq (x : A) (t : ℤ) : f x t = f x 0 + g x t := by
    induction t with
    | zero => rw [hz,add_zero]
    | succ n ih => linarith [he x n]
    | pred n ih =>
      have ht := he x (-(n : ℤ) - 1)
      rw [sub_add_cancel] at ht
      linarith
  exact (show f = fun x t => f x 0 + g x t from funext fun x => funext (eq x)).symm ▸
    (constant (g := fun x => f x 0) h0).add hg

theorem of_vanish (ht : Test a b) {F : A × ℤ → Multiplicative ℝ} {k : ℕ}
    (h : Vanish k F) : Param a b (fun x t => (F (x,t)).toAdd) := by
  induction k generalizing F with
  | zero =>
    change ∀ x, F x = 1 at h
    simp only [h,toAdd_one]
    exact constant (g := fun _ => 0) (Expansion.integer Span.zero.germ)
  | succ k ih =>
    apply step
    · simpa only [D,Prod.mk_add_mk,add_zero,toAdd_mul,toAdd_inv,sub_eq_add_neg] using
        ih (F := D (0,1) F) (h (0,1))
    · exact ht _ ((show Poly F from ⟨_,h⟩).comp (AddMonoidHom.inl A ℤ))

omit [AddCommMonoid A] in
theorem specialize (hf : Param a b f) (z : ℕ → ℤ) (hz : Germ (fun n => (z n : ℝ))) :
    Expansion (fun n => f (a n) (z n)) (fun n => f (b n) (z n)) := by
  induction hf with
  | term u hu p =>
    apply hu.mul
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [eval_add] using hp.add hq
    | monomial i c =>
      have hh (j : ℕ) : Germ (fun n => (z n : ℝ)^j) := by
        induction j with
        | zero => simpa only [pow_zero] using Span.one.germ
        | succ j ih => simpa only [pow_succ] using ih.mul hz
      simpa only [eval_monomial,eval_C] using
        (Expansion.polynomial (C c)).mul (Expansion.integer (hh i))
  | add _ _ ih ik => exact ih.add ik

end Param

theorem Test.adjoin {a b : ℕ → A} (ht : Test a b) (z : ℕ → ℤ)
    (hz : Germ (fun n => (z n : ℝ))) :
    Test (fun n => (a n,z n)) (fun n => (b n,z n)) := by
  rintro F ⟨k,hk⟩
  exact (Param.of_vanish ht hk).specialize z hz

end NilBohr.Malcev
