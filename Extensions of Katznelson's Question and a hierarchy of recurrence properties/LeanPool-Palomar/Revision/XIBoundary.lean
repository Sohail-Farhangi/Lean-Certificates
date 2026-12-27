module
public import Revision.XICoordinate

/-! Rational univariate factors supported on different coordinates are relatively prime, not necessarily comaximal. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} {i j : I} {f g : R} {w m : I → ℕ} {p q : M I}

theorem coordinate_coprime (hg : g ≠ 0) (hij : i ≠ j) : IsRelPrime (atX i g) (atX j g) := by
  classical
  obtain ⟨c,hc⟩ : ∃ c : ℚ, g.eval c ≠ 0 := by
    by_contra! h
    exact hg (Polynomial.funext fun c => by simp [h])
  intro d hi hj
  let y : I → M I := fun l => if l = i then X i else C c
  have hv := map_dvd (aeval y) hj
  rw [specialize hi hg y (by simp [y]),on_atX,aeval_X] at hv
  have he : Polynomial.aeval (y j) g = C (g.eval c) := by
    rw [show y j = algebraMap ℚ (M I) c by simp [y,hij.symm]]
    rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]; rfl
  rw [he] at hv
  exact isUnit_of_dvd_unit hv ((isUnit_iff_ne_zero.mpr hc).map C)

variable [Fintype I]
open scoped Classical in
def rootFactor (w : I → ℕ) (g : R) (i : I) : R := if w i = 0 then g else 1

theorem all_boundary (hg : g ≠ 0) (h : Regular g w m p) :
    (∏ i, atX i (rootFactor w g i)) ∣ p := by
  classical
  apply Fintype.prod_dvd_of_isRelPrime
  · intro i j hij
    change IsRelPrime (atX i (rootFactor w g i)) (atX j (rootFactor w g j))
    simp only [rootFactor]
    split_ifs <;> simp [coordinate_coprime hg hij]
    all_goals intro d hd hq; apply isUnit_iff_dvd_one.mpr; assumption
  intro i
  by_cases e : w i = 0
  · simpa [rootFactor,e] using h.boundary i e
  simp [rootFactor,e]


end Katznelson.Substitutions
end
