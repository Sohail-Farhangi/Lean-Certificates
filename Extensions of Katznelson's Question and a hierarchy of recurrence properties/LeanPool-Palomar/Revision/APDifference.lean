module
public import Revision.APGram
public import Revision.APMove

/-! Estimate the difference between two translated averages via four blocks of their Gram matrix. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
namespace Weight
variable (α β : Weight)
variable {F G : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  (γ : Weight) (x : ℤ → F) (y : ℤ → G)

def fits (γ : Weight) (x : ℤ → F) (y : ℤ → G) (δ : ℝ) (T : Set ℤ) :=
  ∀ a ∈ T, ∀ c ∈ T, dist (γ.avg (fun n => ⟪x (n+a),x (n+c)⟫)) ⟪y a,y c⟫ ≤ δ

theorem compare {δ : ℝ} (ht : fits γ x y δ (α.positions ∪ β.positions)) :
    dist ((γ.mix α).avg x) ((γ.mix β).avg x)^2 ≤
      dist (α.avg y) (β.avg y)^2 + 4*δ := by
  have hg (u v : Weight) (hu : u.positions ⊆ α.positions ∪ β.positions)
      (hv : v.positions ⊆ α.positions ∪ β.positions) :=
    abs_le.mp (show |γ.avg (fun n => ⟪u.avg (fun t => x (n+t)),v.avg (fun t => x (n+t))⟫) -
      ⟪u.avg y,v.avg y⟫| ≤ δ from
      (Real.dist_eq _ _) ▸ gram u v γ x y (δ:=δ) (fun _ ha _ hc => ht _ (hu ha) _ (hv hc)))
  have l : α.positions ⊆ α.positions ∪ β.positions := Set.subset_union_left
  have r : β.positions ⊆ α.positions ∪ β.positions := Set.subset_union_right
  rw [avg_mix,avg_mix]
  refine (γ.displace _ _).trans ?_
  have hd {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a b : E) :
      dist a b ^ 2 = (⟪a,a⟫ - ⟪a,b⟫) - (⟪b,a⟫ - ⟪b,b⟫) := by
    rw [dist_eq_norm,← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right]
  simp only [hd,avg_sub]
  linarith only [(hg α α l l).2,(hg α β l r).1,(hg β α r l).1,(hg β β r r).2]
end Weight

end Katznelson.Lifting.Averaging
end
