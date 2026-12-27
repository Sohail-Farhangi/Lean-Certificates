module
public import Revision.XBCriterion
public import Revision.XAList

/-! A polynomial of a congruence-preserving parameter is of finite additive degree. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions

variable {A : Type} [AddCommGroup A]

theorem finite_param (g : R) : FiniteDegree (param g) :=
  FiniteDegree.add (p := fun _ => Polynomial.X) (q := fun x => g*x)
    ⟨0,constant _ _⟩ ⟨1,affine (AddMonoidHom.mulLeft g)⟩

theorem finite_comp {a : A → R} (h : FiniteDegree a) (q : R) :
    FiniteDegree (fun x => q.comp (a x)) := by
  induction q using Polynomial.induction_on with
  | C c => simp only [Polynomial.C_comp]; exact ⟨0,constant _ _⟩
  | add q r hq hr =>
    simp only [Polynomial.add_comp]
    exact hq.add hr
  | monomial n b ih =>
    simp only [pow_succ,← mul_assoc,Polynomial.mul_comp,Polynomial.X_comp] at *
    exact ih.mul h


end Katznelson.Additive
end
