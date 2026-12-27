module
public import Revision.XQReady
public import Revision.XQFinish

/-! Eliminate the linear directions for the outer induction, using the two correctly recentered hits. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X} [Fact (Distal T)]
variable {F P : Finset Pol} {b : Pol} {d : ℕ}

theorem mixed (hm : T.Minimal) (h : Proper F) (hb : b ∈ F) (he : 1 < b.natDegree)
    (ht : ∀ p ∈ F, p.natDegree ≤ b.natDegree)
    {M : Multiset Badge} (hc : Covers M (above F 1))
    (ih : Available T (weightOf M)) : Rich T F 0 := by
  intro V W x hr P hp l
  have h' := ih M rfl _ (h.part (P:=above F 1) (Finset.filter_subset ..)) hc
  obtain ⟨k,y,hy,hw,hu⟩ := preliminary hm h hr hp h'
  have ha : Available T (weightOf (M.map (swapTop (bend b k)))) := by
    rw [swap_size]
    exact ih
  have hf := filled hm ha (d:=b.natDegree-1) (by omega)
    (chopped {k} (bend_zero b k)) (top_labels h hc hb he ht k)
  exact finish h k (hf _ _ _ (gate_ready hr he hy hw hu) _
    (chopped (F:=insert 0 P) {k} (bend_zero b k)).1 (l-k))


end Katznelson.Progression
end
