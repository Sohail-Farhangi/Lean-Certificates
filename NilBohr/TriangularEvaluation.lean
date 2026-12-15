module

public import NilBohr.RoundedProducts
public import Mathlib.Algebra.MvPolynomial.Eval

/-! # Evaluating triangular multiplication polynomials

In an expression with two sets of variables, subtract the value at
zero in the polynomial variables. The remainder is a sum of products
of vanishing ordinary polynomials and integer-valued expressions.
-/

@[expose] public section
noncomputable section

namespace NilBohr.Arithmetic

open Polynomial Filter
open scoped Topology

/-- A pair of sequences records an expression and its specialization
at zero in the first set of variables. -/
inductive Expansion : (ℕ → ℝ) → (ℕ → ℝ) → Prop where
  | term (p : ℝ[X]) {z} (hz : Germ z) :
      Expansion (fun d => p.eval (d : ℝ) * z d) (fun d => p.eval 0 * z d)
  | add {f g u v} (hf : Expansion f u) (hg : Expansion g v) :
      Expansion (fun d => f d + g d) (fun d => u d + v d)

namespace Expansion

variable {f g u v : ℕ → ℝ}

theorem polynomial (p : ℝ[X]) :
    Expansion (fun d : ℕ => p.eval (d : ℝ)) (fun _ => p.eval 0) := by
  simpa only [mul_one] using term p Span.one.germ

theorem integer (h : Germ f) : Expansion f f := by
  simpa only [eval_one,one_mul] using term 1 h

theorem mul (hf : Expansion f u) (hg : Expansion g v) :
    Expansion (fun d => f d * g d) (fun d => u d * v d) := by
  induction hg with
  | term p hz =>
    induction hf with
    | term q hw =>
      convert term (q*p) (hw.mul hz) using 1 <;> funext d <;> simp only [eval_mul] <;> ring
    | add _ _ ih ik => simpa only [add_mul] using ih.add ik
  | add _ _ ih ik => simpa only [mul_add] using ih.add ik

theorem sub (h : Expansion f u) : Correctable (fun d => f d - u d) := by
  induction h with
  | term p hz =>
    simpa only [eval_sub,eval_C,sub_mul] using
      hz.polynomial (p - C (p.eval 0)) (by simp)
  | add _ _ ih ik => simpa only [add_sub_add_comm] using ih.add ik

theorem mv {ι : Type} (P : MvPolynomial ι ℝ) {a b : ℕ → ι → ℝ}
    (h : ∀ i, Expansion (fun d => a d i) (fun d => b d i)) :
    Expansion (fun d => MvPolynomial.eval (a d) P) (fun d => MvPolynomial.eval (b d) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [eval_C, MvPolynomial.eval_C] using polynomial (C c)
  | add _ _ ih ik => simpa only [map_add] using ih.add ik
  | mul_X _ i ih => simpa only [map_mul,MvPolynomial.eval_X] using ih.mul (h i)

end Expansion

/-- The correction can be chosen in the original integral span. -/
theorem triangular_step {ι κ : Type} (P : MvPolynomial (ι ⊕ κ) ℝ)
    (x : ℕ → ι → ℝ) (z : ℕ → κ → ℝ)
    (hx : ∀ i, ∃ p : ℝ[X], ∀ d : ℕ, x d i = p.eval (d : ℝ))
    (hz : ∀ j, Span (fun d => z d j)) :
    Correctable (fun d => MvPolynomial.eval (Sum.elim (x d) (z d)) P -
      MvPolynomial.eval (Sum.elim (x 0) (z d)) P) := by
  apply Expansion.sub
  apply Expansion.mv
  rintro (i|j)
  · obtain ⟨p,hp⟩ := hx i
    simpa only [Sum.elim_inl,hp,Nat.cast_zero] using Expansion.polynomial p
  · exact Expansion.integer (hz j).germ

end NilBohr.Arithmetic
