module
public import Revision.XIFactors
public import Revision.XILattice
public import Revision.XIJetMap

/-! Boundary factors and pairwise differences are units on the chosen principal open set. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} [Fintype I] (g : R)
abbrev Space (g : R) (I : Type) [Fintype I] := Localization.Away (denom g I)
def loc (g : R) (I : Type) [Fintype I] : M I →+* Space g I :=
  algebraMap (M I) (Space g I)

theorem loc_diff (i j : I) (h : i ≠ j) :
    IsUnit (loc g I (X i) - loc g I (X j)) := by
  rw [← map_sub]
  exact IsLocalization.Away.isUnit_of_dvd (denom g I) (wall_dvd h g)

theorem loc_eval (i : I) :
    IsUnit ((g.map (algebraMap ℚ (Space g I))).eval (loc g I (X i))) := by
  have he : IsUnit (loc g I (atX i g)) :=
    IsLocalization.Away.isUnit_of_dvd (denom g I) (atX_dvd i g)
  unfold atX at he
  rw [Polynomial.aeval_def,← Polynomial.eval_map] at he
  rw [← Polynomial.eval_map_apply,Polynomial.map_map] at he
  rw [show (loc g I).comp (algebraMap ℚ (M I)) = algebraMap ℚ (Space g I) by ext; apply (loc g I).map_rat_algebraMap] at he
  exact he


end Katznelson.Substitutions
end
