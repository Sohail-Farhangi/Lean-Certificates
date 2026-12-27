module
public import Revision.XIPure
public import Revision.XIBoundary

/-! Decompose while retaining boundary constraints in each separate summand. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I : Type} {i j : I} {f g : R} {w m : I → ℕ} {p q : M I}

variable [Fintype I] [Nonempty I]
theorem factor_decompose (d : I → R) (hd : purePoly d ∣ p) :
    ∃ (E : Type) (_ : Fintype E) (a : E → I → R),
      p = ∑ e, purePoly (a e) ∧ ∀ e i, d i ∣ a e i := by
  obtain ⟨r,rfl⟩ := hd
  obtain ⟨E,t,b,hb⟩ := decompose r
  refine ⟨E,t,fun e i => d i * b e i,?_,fun e i => dvd_mul_right _ _⟩
  rw [hb,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (pure_mul _ _).symm

theorem regular_decompose (hg : g ≠ 0) (h : Regular g w m p) :
    ∃ (E : Type) (_ : Fintype E) (a : E → I → R),
      p = ∑ e, purePoly (a e) ∧ ∀ e i, w i = 0 → g ∣ a e i := by
  obtain ⟨E,t,a,ha,hd⟩ := factor_decompose (rootFactor w g) (all_boundary hg h)
  exact ⟨E,t,a,ha,fun e i hi => by simpa [rootFactor,hi] using hd e i⟩


end Katznelson.Substitutions
end
