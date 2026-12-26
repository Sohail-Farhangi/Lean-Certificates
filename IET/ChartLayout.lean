module
public import IET.ReturnNormalized

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Chart
noncomputable section

structure Layout (ι : Type) [Fintype ι] where
  x : ι → ℝ
  y : ι → ℝ
  w : ι → ℝ
  pos : ∀ i, 0 < w i
  sum : ∑ i, w i = 1
  domain : ∀ i, 0 ≤ x i ∧ x i + w i ≤ 1
  target : ∀ i, 0 ≤ y i ∧ y i + w i ≤ 1
  disjoint : Pairwise (fun i j => Disjoint (Ioo (x i) (x i + w i)) (Ioo (x j) (x j + w j)))
  disjoint_image : Pairwise (fun i j => Disjoint (Ioo (y i) (y i + w i)) (Ioo (y j) (y j + w j)))

end
end IET.Chart
