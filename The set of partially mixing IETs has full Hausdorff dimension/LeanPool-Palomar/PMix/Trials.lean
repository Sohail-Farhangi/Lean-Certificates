module

public import PMix.Dictionary

/-! # Recursive expectations over words of a prescribed length -/
@[expose] public section
noncomputable section
open Finset
namespace PMix.Tree

structure Trials (ι : Type*) [Fintype ι] where
  prob : ℕ → ι → ℝ
  nonneg : ∀ j i, 0 ≤ prob j i
  sum : ∀ j, ∑ i, prob j i = 1

namespace Trials

variable {ι : Type*} [Fintype ι] (P : Trials ι)

def ev (j : ℕ) : ℕ → (List ι → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => ∑ i, P.prob j i * ev (j+1) n (fun w ↦ f (i::w))

theorem mono {j n : ℕ} {f g : List ι → ℝ}
    (h : ∀ w, w.length = n → f w ≤ g w) : P.ev j n f ≤ P.ev j n g := by
  induction n generalizing j f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [ev,ev]
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (ih fun w hw ↦ h (i::w) (by simp [hw])) (P.nonneg j i)

theorem congr {j n : ℕ} {f g : List ι → ℝ}
    (h : ∀ w, w.length = n → f w = g w) : P.ev j n f = P.ev j n g :=
  le_antisymm (P.mono fun w hw ↦ (h w hw).le) (P.mono fun w hw ↦ (h w hw).ge)

theorem const (j n : ℕ) (a : ℝ) : P.ev j n (fun _ ↦ a) = a := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [ev]
    simp only [ih,← sum_mul,P.sum,one_mul]

theorem add (j n : ℕ) (f g : List ι → ℝ) :
    P.ev j n (fun w ↦ f w + g w) = P.ev j n f + P.ev j n g := by
  induction n generalizing j f g with
  | zero => rfl
  | succ n ih =>
    rw [ev,ev,ev]
    simp only [ih,mul_add,sum_add_distrib]

theorem scale (j n : ℕ) (a : ℝ) (f : List ι → ℝ) :
    P.ev j n (fun w ↦ a * f w) = a * P.ev j n f := by
  induction n generalizing j f with
  | zero => rfl
  | succ n ih =>
    rw [ev,ev,mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [ih,mul_left_comm]

theorem split (j n m : ℕ) (f : List ι → ℝ) :
    P.ev j (n+m) f = P.ev j n (fun v ↦ P.ev (j+n) m (fun w ↦ f (v ++ w))) := by
  induction n generalizing j f with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.succ_add,ev,ev]
    apply sum_congr rfl
    intro i _
    rw [ih,show j + 1 + n = j + (n+1) by omega]
    rfl

end Trials

def Dictionary.trials {ι : Type*} [Fintype ι] (D : Dictionary ι) (f : ℕ → Prop) :
    Trials ι := ⟨D.step f,D.step_nonneg f,D.step_sum f⟩

end PMix.Tree
