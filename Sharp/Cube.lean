module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Tactic.FinCases
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The Boolean cube and normalized averages -/

@[expose] public section

noncomputable section
open Finset Real

namespace Sharp

abbrev Bit := ZMod 2
abbrev Cube (n : ℕ) := Fin n → Bit

variable {n : ℕ}

theorem cases_bit (x : Bit) : x = 0 ∨ x = 1 := by
  exact (by decide : ∀ a : Bit, a = 0 ∨ a = 1) x

@[simp] theorem bit_double (x : Bit) : x + x = 0 :=
  (by decide : ∀ a : Bit, a + a = 0) x

@[simp] theorem cube_double (x : Cube n) : x + x = 0 := by
  funext i
  exact bit_double _

theorem sum_bit {R : Type*} [AddCommMonoid R] (f : Bit → R) :
    ∑ b, f b = f 0 + f 1 := by
  rw [show (univ : Finset Bit) = {0, 1} by decide]
  simp

def cons (b : Bit) (x : Cube n) : Cube (n+1) :=
  Fin.cons (α := fun _ => Bit) b x

@[simp] theorem cons_zero (b : Bit) (x : Cube n) : cons b x 0 = b := Fin.cons_zero ..
@[simp] theorem cons_succ (b : Bit) (x : Cube n) (i : Fin n) : cons b x i.succ = x i :=
  Fin.cons_succ ..

theorem sum_cons {R : Type*} [AddCommMonoid R] (f : Cube (n+1) → R) :
    ∑ x, f x = (∑ y : Cube n, f (cons 0 y)) + ∑ y : Cube n, f (cons 1 y) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bit)) f, Fintype.sum_prod_type,
    sum_bit]
  rfl

theorem card_cube (n : ℕ) : Fintype.card (Cube n) = 2^n := by
  simp [Cube, Bit, ZMod.card]

def wt (x : Cube n) := #{i | x i ≠ 0}
def distH (x y : Cube n) := wt (x+y)
def avg (f : Cube n → ℝ) := (∑ x, f x) / 2^n
def dot (f g : Cube n → ℝ) := avg (fun x => f x * g x)

theorem avg_cons (f : Cube (n+1) → ℝ) :
    avg f = (avg (fun x : Cube n => f (cons 0 x)) + avg (fun x : Cube n => f (cons 1 x)))/2 := by
  unfold avg
  rw [sum_cons, pow_succ]
  ring


theorem cons_add (b c : Bit) (x y : Cube n) :
    cons b x + cons c y = cons (b+c) (x+y) := by
  funext i
  cases i using Fin.cases <;> simp

theorem avg_zero_dim (f : Cube 0 → ℝ) : avg f = f 0 := by
  rw [avg, Fintype.sum_unique, pow_zero, div_one]
  exact congrArg f (Subsingleton.elim _ _)

theorem avg_const (c : ℝ) : avg (fun _ : Cube n => c) = c := by
  simp only [avg, sum_const, card_univ, card_cube, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  field_simp

theorem avg_linear (a b : ℝ) (f g : Cube n → ℝ) :
    avg (fun x => a*f x + b*g x) = a*avg f + b*avg g := by
  simp only [avg, sum_add_distrib, ← mul_sum]
  ring

theorem wt_le (x : Cube n) : wt x ≤ n := by
  exact (card_filter_le _ _).trans (by simp)

theorem distH_eq (x y : Cube n) : distH x y = #{i | x i ≠ y i} := by
  have h : ∀ a b : Bit, a+b ≠ 0 ↔ a ≠ b := by decide
  simp [distH, wt, h]

theorem wt_eq_zero {x : Cube n} : wt x = 0 ↔ x = 0 := by
  rw [wt, card_eq_zero, filter_eq_empty_iff]
  simp [funext_iff]

end Sharp
