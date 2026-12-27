module
public import Revision.Together
public import Revision.CountTests

/-! Baire and distality rule out a trivial quotient for each nontrivial closed subgroup. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function


variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X}
  [hd : Fact (Drive.Distal T)] {L : Subgroup (E T)} [CompactSpace L]

theorem collapse (ht : ∀ x : shadow L, Touch 1 x) (p : L) : p.val = 1 := by
  refine ee T (funext fun y => ?_)
  let r (k : ℕ) : ℝ := 1/(k+1:ℝ)
  have hm : Dense (⋂ k : ℕ, together L y (r k)) :=
    dense_iInter_of_isOpen_nat (fun _ => together_open _ _)
      (fun _ => together_dense ht _ (by unfold r; positivity))
  have hc : Continuous fun p : L => p.val.val y :=
    (continuous_apply y).comp ((em T).continuous.comp continuous_subtype_val)
  refine closure_minimal (t := {q : L | q.val.val y = y}) ?_
    (isClosed_eq hc continuous_const) (hm p)
  intro q hq
  apply hd.out _ _ y
  rw [Metric.mem_closure_iff]
  intro ε he
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt he
  obtain ⟨n,hn,hn'⟩ := Set.mem_iInter.mp hq k
  refine ⟨_,Set.mem_range_self n,?_⟩
  rw [dist_comm,Prod.dist_eq]
  exact max_lt (hn'.trans hk) (hn.trans hk)

end Katznelson.Hull
end
