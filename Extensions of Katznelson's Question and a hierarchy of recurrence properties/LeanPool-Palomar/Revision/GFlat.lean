module
public import Revision.GTensor

/-! A real linear span of off-diagonal entries, closed under products. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


inductive Flat : Phase → Prop where
  | zero : Flat (fun _ => 0)
  | term (A : Register) (i j : A.I) (h : i ≠ j) (a : ℝ) :
      Flat (fun t => a*A.M t i j)
  | add {f g} : Flat f → Flat g → Flat (fun t => f t + g t)

namespace Flat
variable {f g : Phase}

theorem centered (hf : Flat f) : Centered f := by
  induction hf with
  | zero => exact .zero
  | term A i j h a => exact (A.real i j h).scale a
  | add _ _ ih jh => exact ih.add jh

theorem scale (hf : Flat f) (b : ℝ) : Flat (fun t => b*f t) := by
  induction hf with
  | zero => simp only [mul_zero]; exact .zero
  | term A i j h a => simp only [← mul_assoc]; exact .term _ _ _ h _
  | add _ _ ih jh => simp only [mul_add]; exact .add ih jh

theorem mul (hf : Flat f) (hg : Flat g) : Flat (fun t => f t * g t) := by
  induction hf with
  | zero => simp only [zero_mul]; exact .zero
  | add _ _ ih jh => simp only [add_mul]; exact .add ih jh
  | term A i j h a =>
    induction hg with
    | zero => simp only [mul_zero]; exact .zero
    | add _ _ ih jh => simp only [mul_add]; exact .add ih jh
    | term B k l _ b =>
      have he : (i,k) ≠ (j,l) := fun e => h (congrArg Prod.fst e)
      have ht := term (A.tensor B) (i,k) (j,l) he (a*b)
      change Flat (fun t => a*b*((A.M t i j * B.M t k l : ℤ):ℝ)) at ht
      simpa only [Int.cast_mul,mul_mul_mul_comm a b] using ht

end Flat

end Katznelson.Expressions
end
