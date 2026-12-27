module
public import Revision.AWAux

/-! Passing through finite weighted tests, then through the differences of two such tests. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree Clock
open scoped ComplexConjugate
namespace Walsh
variable {Z : Process} {M : Mean Key}
namespace Move
variable (L : Move Z)

theorem converge_blend (M : Mean Key) (R : Run) (y : ℕ → Field Z) (α : Weight) (g : Field Z) :
    Tendsto (fun j => gram M (blend α (fun t => L.forward t (L.starAvg (R.atI j) (y j)))) g)
      along (𝓝 (gram (R.law M) (blend α (L.aux y)) (embed g))) := by
  simp only [gram_blend,Weight.avg,smul_eq_mul]
  exact tendsto_finsetSum _ fun _ _ => (L.converge_at M R y _ g).const_mul _

theorem converge_gap (M : Mean Key) (R : Run) (y : ℕ → Field Z)
    (α β : Weight) (g : Field Z) :
    Tendsto (fun j => gram M (L.gap α β (L.starAvg (R.atI j) (y j))) g)
      along (𝓝 (gram (R.law M) (diff (L.aux y) α β) (embed g))) := by
  simp only [gap,diff,gram_split]
  exact ((L.converge_blend M R y α g).sub (L.converge_blend M R y β g)).div_const 2

def liftOK (M : Mean Key) (L : Move Z) :=
  ∀ (y : ℕ → Field Z) (R : Run), CauchyTest (R.law M) (L.aux y)

theorem bound_pair {M : Mean Key} {a : Field Z} {ε : ℝ} (he : 0 < ε)
    (ha : gram M a a < ε^2) (b : Field Z) : gram M a b < ε := by
  have h := gram_test M a b he
  by_contra! hn
  nlinarith [mul_le_mul_of_nonneg_left hn he.le]
end Move
end Walsh

end Katznelson.Lifting.Averaging
end
