module

public import PCoeff.TraverseLabels
public import PCoeff.TraverseLinear

/-! # A finite first-degree polynomial for the missed length -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}


def tallyCost (p : Rows (Fin k)) (f : Fin k → ℝ) (l : List (Arrow (Fin k)))
    (w : Fin k) (x : Fin k → ℝ) :=
  ∑ i, ∑ j, (costCount p f l i j : ℝ) * edgeWidth w x i j

theorem edge_smul (w : Fin k) (x : Fin k → ℝ) (i j : Fin k) (a : ℝ) :
    edgeWidth w (a • x) i j = a * edgeWidth w x i j := by
  simp only [edgeWidth,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  split_ifs <;> ring

theorem linear_count (h : Walk p l r) (hp : p.Valid) (hw : Widths l y (a • x))
    (hy : Normalized y) (hf : Rapid p r l f) (H : Wide r w (a • x) d) :
    missed p y f = a * tallyCost p f l w x := by
  rw [full_count h hp hw hy hf]
  simp only [tallyCost,Finset.mul_sum,H.price,edge_smul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_left_comm .. 

end Traverse
end PMix.Fixed
