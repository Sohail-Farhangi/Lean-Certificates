module
public import Revision.ZState

/-! The mean Euclidean scalar product on a vector of functions; applies also to every real-linear solution space. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Matrix
variable {R : Type} [CommRing R] [Algebra ℝ R]
namespace State
variable (φ : State R) {ι : Type} [Fintype ι]

theorem squares (x : ι → R) : 0 ≤ φ.m (x ⬝ᵥ x) := by
  rw [dotProduct,map_sum]
  exact sum_nonneg fun _ _ => φ.nonneg _

theorem squares_eq {x : ι → R} (h : φ.m (x ⬝ᵥ x) = 0) : x = 0 := by
  rw [dotProduct,map_sum] at h
  ext i
  exact φ.separate ((sum_eq_zero_iff_of_nonneg (fun i _ => φ.nonneg (x i))).mp h i (mem_univ i))

@[instance_reducible] def form (S : Submodule ℝ (ι → R)) : InnerProductSpace.Core ℝ S where
  inner u v := φ.m (u.val ⬝ᵥ v.val)
  conj_inner_symm u v := by simp [dotProduct_comm v.val u.val]
  re_inner_nonneg u := φ.squares _
  add_left x y z := by change φ.m ((x.val + y.val) ⬝ᵥ z.val) = _; rw [add_dotProduct,map_add]
  smul_left x y a := by
    change φ.m ((a • x.val) ⬝ᵥ y.val) = _
    simp [smul_dotProduct]
  definite x hx := Subtype.ext (φ.squares_eq hx)

end State

end Katznelson.Lifting.Averaging.ZeroMean
end
