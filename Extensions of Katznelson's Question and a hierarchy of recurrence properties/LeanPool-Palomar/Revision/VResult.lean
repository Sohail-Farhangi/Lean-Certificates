module
public import Revision.VInduct
public import Revision.VReturns

/-! Theorem B for explicit measurable towers, and exact topological rank without any structure theorem. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain



open Lifting

theorem b_conclusions {n : ℕ} (hn : 0 < n) :
    ∃ (R : Set ℕ) (g : Motion (X n)), 0 ∉ R ∧ TopTests n R ∧
      (∀ Y, ByComponents (RankAtMost n) Y → AdmissibleReturns R Y) ∧
      Revised.Strict g.home ∧ ExactRank (n+1) (Run g) ∧ ¬ (Run g).Recurrent R := by
  obtain ⟨c,hc⟩ := section15 n
  let i : Fin n := ⟨n-1,by omega⟩
  have hi : i.val+1 = n := by change n-1+1 = n; omega
  obtain ⟨U,ho,hu,V,hv,he⟩ := hc.top hi
  let R := {m : ℕ | 0 < m ∧ c.1^m ∈ V}
  have h : Captures R c.1 (c.2 (i,stop)) := ⟨V,hv,fun _ hm h => ⟨hm,h⟩⟩
  have ht : TopTests n R := by
    intro Y τ _ _ S hs
    let _ := metrizableSpaceMetric Y
    exact link_returns (hc.rank_link hn hs i hi.ge stop) h
  have hm : ¬ (Run c.1).Recurrent R := by
    intro hh
    obtain ⟨l,hl,_,x,hx,hx'⟩ := hh U ho hu
    rw [run_nat] at hx'
    exact he _ hl.2 x hx hx'
  refine ⟨R,c.1,fun h => (lt_irrefl 0) h.1,ht,?_,hc.strict,
    ⟨hc.rank_bound,fun _ hr => hm (ht.recurrent hr)⟩,hm⟩
  exact fun _ => component_transfer (fun _ hy => admissible_of_good h (hc.rank_tests hy i hi))

end Katznelson.Stack
end
