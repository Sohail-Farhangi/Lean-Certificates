module
public import Revision.MSharp

/-! Theorem B in the group-cover presentation, including both sharp ranks and the direct finite-rank topological returns. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


theorem section15_with_shape (n : ℕ) : ∃ c : State n, Loaded c ∧ Tri c.1 (drum.point 1) := by
  have h : ∀ᶠ c in genericF n, ∀ i : Fin n, i.val+1 = n → c.2 (i,stop) = J i stop :=
    eventually_countable_forall.mpr fun i =>
      eventually_countable_forall.mpr fun hi => final_fixed hi stop
  suffices ∀ᶠ c in genericF n, Loaded c ∧ Tri c.1 (drum.point 1) from this.exists
  filter_upwards [triangular n, all_tests n,law n,demands n,h] with c hc ht hl hh hf
  exact ⟨⟨rank hc,strict hc ht,hl,hh,hf⟩,hc⟩

open Lifting

theorem theoremB {n : ℕ} (hn : 0 < n) :
    ∃ (R : Set ℕ) (g : Motion (X n)), 0 ∉ R ∧ TopTests n R ∧
      (∀ Y, ByComponents (RankAtMost n) Y → AdmissibleReturns R Y) ∧
      Revised.Strict g.home ∧ ExactRank (n+1) (Run g) ∧ ¬ (Run g).Recurrent R ∧
      MeasuredSharp n g := by
  obtain ⟨c,hc,hg⟩ := section15_with_shape n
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
  have hp : ∀ Y, ByComponents (RankAtMost n) Y → AdmissibleReturns R Y :=
    fun _ => component_transfer (fun _ hy => admissible_of_good h (hc.rank_tests hy i hi))
  exact ⟨R,c.1,fun h => (lt_irrefl 0) h.1,ht,hp,hc.strict,
    ⟨hc.rank_bound,fun _ hr => hm (ht.recurrent hr)⟩,hm,measured_sharp hg hc.strict hp hm⟩

end Katznelson.Stack
end
