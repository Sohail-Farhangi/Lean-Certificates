module
public import Revision.XPGLaw

/-! Lemma 12.1 with a single coupling on the product for each translated grid. -/
@[expose] public section
noncomputable section
namespace Katznelson.CompactGrid
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory
open scoped ENNReal

theorem printed12_1 (G : Type) [Group G] [MetricSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [PathConnectedSpace G]
    {α : ℝ} (ha : 0 < α) : ∃ (l : ℕ) (r : Torus → G), 2 ≤ l ∧ Continuous r ∧
      (∀ t u : Torus, ‖u‖ ≤ 1/(l:ℝ) → dist (r (t+u)) (r t) < α) ∧
      ∀ t, JointLaw law (fun a : Fin l => r (t + a.val • root l)) α α := by
  obtain ⟨l,r,hl,hr,hs,hj⟩ := spacer (G:=G) ha ha
  exact ⟨l,r,hl,hr,hs,fun t => (hj t).toJoint⟩


end Katznelson.CompactGrid
end
