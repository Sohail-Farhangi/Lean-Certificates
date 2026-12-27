module
public import Revision.XICore

/-! Substitutions identical modulo a fixed polynomial form a monoid; this is the arithmetic restriction on parameters. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {g f h : R}
def Allowed (g f : R) := g ∣ f - Polynomial.X

theorem diff_aeval {A : Type} [CommRing A] [Algebra ℚ A] (p : R) (a b : A) :
    a - b ∣ Polynomial.aeval a p - Polynomial.aeval b p := by
  simp only [Polynomial.aeval_def,← Polynomial.eval_map]
  exact Polynomial.sub_dvd_eval_sub a b _

theorem comp_preserve (hf : Allowed g f) (p : R) : g ∣ p.comp f - p := by
  have ht := hf.trans (diff_aeval p f Polynomial.X)
  simpa [← Polynomial.comp_eq_aeval] using ht

theorem Allowed.base (g : R) : Allowed g Polynomial.X := by simp [Allowed]
theorem Allowed.into (hf : Allowed g f) : g ∣ g.comp f :=
  (dvd_sub_left (dvd_refl _)).mp (comp_preserve hf g)

theorem Allowed.comp (hf : Allowed g f) (hh : Allowed g h) : Allowed g (f.comp h) := by
  have hd := dvd_add (comp_preserve hh f) hf
  simpa [Allowed] using hd


end Katznelson.Substitutions
end
