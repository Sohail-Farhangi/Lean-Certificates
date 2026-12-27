module
public import Revision.APDifference

/-! The PET estimate: one good shift weight, one interval weight, and one lower-degree weight. -/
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

theorem estimate {δ : ℝ} (hd : 0 < δ) {L : F} {p : G}
    (hL : ∀ n, dist (β.avg (fun k => x (n+k))) L ≤ δ)
    (ha : dist (α.avg y) p ≤ δ) (hb : dist ((β.mix α).avg y) p ≤ δ)
    (ht : fits γ x y (δ^2) (α.positions ∪ (β.mix α).positions)) :
    dist ((γ.mix α).avg x) L ≤ 4*δ := by
  have h : dist (α.avg y) ((β.mix α).avg y) ≤ 2*δ := by
    linarith [dist_triangle_right (α.avg y) ((β.mix α).avg y) p]
  have hh := compare α (β.mix α) γ x y ht
  have hs := pow_le_pow_left₀ dist_nonneg h 2
  have hc : dist ((γ.mix α).avg x) ((γ.mix (β.mix α)).avg x) ≤ 3*δ := by
    nlinarith
  have hl := late γ (β.mix α) (spread α β hL)
  exact (dist_triangle _ ((γ.mix (β.mix α)).avg x) _).trans (by linarith)
end Weight

end Katznelson.Lifting.Averaging
end
