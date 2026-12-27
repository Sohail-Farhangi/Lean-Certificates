module
public import Revision.XIPermit
public import Revision.XIAction

/-! Rational affine combinations of allowed substitutions. The same formal expression works across all numbers of variables. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

inductive Mix (g : R)
  | single (f : R) (h : Allowed g f)
  | join (s : ℚ) (a b c : Mix g)

namespace Mix
variable {g : R} {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

def unit (g : R) : Mix g := single Polynomial.X (Allowed.base g)

def run (m : Mix g) (F : R → V) : V := match m with
  | single f _ => F f
  | join s a b c => a.run F + s • (b.run F - c.run F)

theorem map (A : V →ₗ[ℚ] W) (m : Mix g) (F : R → V) :
    A (m.run F) = m.run (fun f => A (F f)) := by
  induction m with
  | single => rfl
  | join _ _ _ _ ha hb hc => simp only [run,map_add,map_smul,map_sub,ha,hb,hc]

theorem constant (m : Mix g) (v : V) : m.run (fun _ => v) = v := by
  induction m with
  | single => rfl
  | join _ _ _ _ ha hb hc => simp only [run,ha,hb,hc,sub_self,smul_zero,add_zero]

theorem agree (m : Mix g) {F H : R → V} (h : ∀ f, Allowed g f → F f = H f) :
    m.run F = m.run H := by
  induction m with
  | single f hf => exact h f hf
  | join _ _ _ _ ha hb hc => simp only [run,ha,hb,hc]
end Mix


end Katznelson.Substitutions
end
