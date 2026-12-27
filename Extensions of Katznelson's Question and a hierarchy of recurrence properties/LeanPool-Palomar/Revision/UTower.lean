module
public import Revision.UInduct

/-! The finite tower conclusion: one set, all admissible measurable tests in the tower class, and the prescribed strictly ergodic nonreturn. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain



open Lifting
theorem tower_conclusion {n : ℕ} (hn : 0 < n) :
    ∃ (R : Set ℕ) (g : Motion (X n)),
      (∀ Y : Process, RankAtMost n Y → AdmissibleReturns R Y) ∧
      Revised.Strict g.home ∧ RankLE (n+1) (Run g) ∧ ¬ (Run g).Recurrent R := by
  obtain ⟨c,hc⟩ := section15 n
  let i : Fin n := ⟨n-1,by omega⟩
  have hi : i.val+1 = n := by change n-1+1 = n; omega
  obtain ⟨U,ho,hu,V,hv,he⟩ := hc.top hi
  let R := {m : ℕ | 0 < m ∧ c.1^m ∈ V}
  have h : Captures R c.1 (c.2 (i,stop)) := ⟨V,hv,fun _ hm h => ⟨hm,h⟩⟩
  refine ⟨R,c.1,fun Y hy => admissible_of_good h (hc.rank_tests hy i hi),
    hc.strict,hc.rank_bound,?_⟩
  intro hh
  obtain ⟨l,hl,_,x,hx,hx'⟩ := hh U ho hu
  rw [run_nat] at hx'
  exact he _ hl.2 x hx hx'

end Katznelson.Stack
end
