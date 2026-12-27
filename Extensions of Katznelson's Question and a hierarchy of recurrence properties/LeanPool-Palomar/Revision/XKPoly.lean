module
public import Revision.XKShape
public import Revision.XTOrdinary

/-! A uniform Boolean degree bound for a given integer polynomial in a degree-one argument. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression

open Polynomial
variable {I : Type} [DecidableEq I]

theorem Shape.power {f : Finset I → ℤ} (h : Shape 1 f) (k : ℕ) :
    Shape k (fun A => (f A)^k) := by
  induction k with
  | zero => simpa only [pow_zero] using Shape.constant 0 (I:=I) 1
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul h

def Fits (r : ℕ) (p : Polynomial ℤ) := ∀ (I : Type) [DecidableEq I],
  ∀ f : Finset I → ℤ, Shape 1 f → Shape r (fun A => p.eval (f A))

theorem some_bound (p : Polynomial ℤ) : ∃ r, Fits r p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨r,hr⟩ := hp
    obtain ⟨s,hs⟩ := hq
    refine ⟨max r s,?_⟩
    intro I _ f hf
    simp only [eval_add]
    exact ((hr _ _ hf).mono (le_max_left _ _)).add ((hs _ _ hf).mono (le_max_right _ _))
  | monomial k a =>
    refine ⟨0+k,?_⟩
    intro I _ f hf
    simp only [eval_monomial]
    exact (Shape.constant 0 a).mul (hf.power k)


end Katznelson.RightGroup
end
