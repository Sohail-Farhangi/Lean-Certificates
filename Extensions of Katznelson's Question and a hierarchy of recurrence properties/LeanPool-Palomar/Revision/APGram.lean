module
public import Revision.APInner

/-! Transfer a finite matrix of two-shift correlations with no loss in its uniform entrywise tolerance. -/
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

def positions (α : Weight) := Set.range α.t

theorem gram {δ : ℝ} (ht : ∀ a ∈ α.positions, ∀ c ∈ β.positions,
    dist (γ.avg (fun n => ⟪x (n+a),x (n+c)⟫)) ⟪y a,y c⟫ ≤ δ) :
    dist (γ.avg (fun n => ⟪α.avg (fun t => x (n+t)),β.avg (fun t => x (n+t))⟫))
      ⟪α.avg y,β.avg y⟫ ≤ δ := by
  have aux (ω : Weight) (f g : ℤ → ℝ) (h : ∀ j, dist (f (ω.t j)) (g (ω.t j)) ≤ δ) :
      dist (ω.avg f) (ω.avg g) ≤ δ := by
    rw [dist_eq_norm,← avg_sub,← dist_zero_right]
    apply bound
    intro i
    rw [dist_zero_right,← dist_eq_norm]
    exact h i
  simp_rw [pair]
  rw [switch]
  apply aux
  intro i
  rw [switch]
  apply aux
  intro j
  exact ht _ (Set.mem_range_self _) _ (Set.mem_range_self _)
end Weight

end Katznelson.Lifting.Averaging
end
