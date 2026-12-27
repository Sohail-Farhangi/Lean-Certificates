module
public import Revision.XICore

/-! One-slot jet symbols after applying the product rule; the second term carries a derivative outside. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

abbrev Jet (A : Type) := A × A × A

variable {A : Type} [CommRing A] [Algebra ℚ A]

def entry (w : ℕ) (q : R) (s : Bool) (z : Jet A) : A :=
  if s then (w:A) * z.2.1 ^ (w-1) * Polynomial.aeval z.1 q
  else (1 - (w:A)) * (z.2.1 ^ w * Polynomial.aeval z.1 (Polynomial.derivative q) +
    (w:A) * z.2.1 ^ (w-2) * z.2.2 * Polynomial.aeval z.1 q)

def ordinary (w : ℕ) (q : R) (s : Bool) (x y : A) : A :=
  if s then 0 else y ^ w * Polynomial.aeval x q

theorem entry_zero (w : ℕ) (hw : w ≠ 1) (q : R) (s : Bool) (x : ℚ) :
    entry w q s (x,0,0) =
      if s = false ∧ w = 0 then (Polynomial.derivative q).eval x else 0 := by
  cases w with
  | zero => cases s <;> simp [entry,Polynomial.coe_aeval_eq_eval]
  | succ n =>
    have h : n ≠ 0 := by omega
    cases s <;> simp [entry,h]

theorem entry_delta (w : ℕ) (q : R) (s : Bool) (x y : ℚ) :
    entry w q s (x,y,1) - entry w q s (x,y,0) =
      (if s = false then (1-(w:ℚ)) * (w:ℚ) * q.eval x else 0) * y ^ (w-2) := by
  cases s <;> simp [entry,Polynomial.coe_aeval_eq_eval]
  ring


end Katznelson.Substitutions
end
