module
public import Revision.XDPoint

/-! One-dimensional integration by parts as an exact polynomial identity. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

open Polynomial
def front (w : ℕ) (q f : R) (s : Bool) : R :=
  if s then (w:R) * derivative f ^ (w-1) * q.comp f
  else derivative f ^ w * (derivative q).comp f

def shifted (w : ℕ) (q f : R) (s : Bool) : R :=
  if s then front w q f true else front w q f false - derivative (front w q f true)

theorem move_d (w : ℕ) (q f v : R) :
    ∑ s : Bool, takeD s (v * shifted w q f s) =
      ∑ s : Bool, takeD s v * front w q f s := by
  simp only [Fintype.sum_bool,takeD,shifted,Bool.false_eq_true,↓reduceIte,derivative_mul]
  ring

theorem eval_shifted {A : Type} [CommRing A] [Algebra ℚ A] (w : ℕ)
    (q f : R) (s : Bool) (x : A) :
    Polynomial.aeval x (shifted w q f s) =
      entry w q s (jets x (f.map (algebraMap ℚ A))) := by
  simp only [jets,LinearMap.coe_mk,AddHom.coe_mk,derivative_map,Polynomial.eval_map,
    ← Polynomial.aeval_def]
  cases s
  · cases w with
    | zero =>
      simp [shifted,front,entry,Polynomial.aeval_comp]
    | succ n =>
      simp [shifted,front,entry,Polynomial.aeval_comp,derivative_mul,
        derivative_comp,Polynomial.derivative_pow,pow_succ]
      ring
  · simp [shifted,front,entry,Polynomial.aeval_comp]


end Katznelson.Substitutions
end
