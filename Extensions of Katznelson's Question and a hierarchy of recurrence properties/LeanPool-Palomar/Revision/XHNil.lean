module
public import Revision.XHFilter
public import Revision.GNet
public import Katznelson.PointEquality

/-! Every phase neighborhood contains a nilsystem point-return neighborhood, even after discarding any finite prefix. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions.Printed
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace


open NilBohr NilSystems Arithmetic

theorem phase_nil {W : Set ℤ} (hW : W ∈ around) (L : ℕ) :
    NilTest {n : ℕ | L < n ∧ (n:ℤ) ∈ W} := by
  by_contra h
  let D := {n : ℕ | ¬ (L < n ∧ (n:ℤ) ∈ W)}
  have hd : NilBohrRecurrent D := by
    apply (NilBohr.Paper.nilsystem_equivalence D).1.mpr
    intro X τ hc hm hn T ht _ x V hv hx
    by_contra hh
    apply h
    refine ⟨X,τ,T,ht,x,V,hv,hx,?_⟩
    intro n hn
    exact Classical.byContradiction fun e => hh ⟨n,e,hn.1,hn.2⟩
  have hh : NilBohrRecurrent {n | n ∈ D ∧ L < n} := by
    rw [← Steps.nil_iff_arithmetic]
    intro X τ T hT x V hv hx
    apply ((nil_geometric hd _ T hT x V hv hx).sdiff (Set.finite_Iic L)).mono
    intro n e
    exact ⟨⟨e.1.1,not_le.mp e.2⟩,e.1.2⟩
  obtain ⟨n,_,⟨hn,hl⟩,hw⟩ := realizes hh (P:=fun n => n ∈ W) hW
  exact hn ⟨hl,hw⟩


end Katznelson.Expressions.Printed
end
