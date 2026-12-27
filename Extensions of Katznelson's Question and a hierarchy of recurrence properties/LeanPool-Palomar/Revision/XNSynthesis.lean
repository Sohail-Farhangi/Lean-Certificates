module
public import Revision.XNSame
public import Revision.XNAll

/-! The full statement with both Section 13 corollaries and the polynomial point tests bound by the same choices. -/
@[expose] public section
noncomputable section
namespace Katznelson.Revised
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory Paper CentralShift NilBohr Drive
open scoped Matrix.Norms.L2Operator Drive Tower.Chain

theorem fullA :
    ∃ (R : Set ℕ) (Y : Binary), 0 ∉ R ∧ (∀ r ∈ R, 4 ∣ r) ∧ Bohr R ∧
      NilReturns R ∧ NilBohrRecurrent R ∧ RankTwoWitness R ∧
      PolynomialReturns.FullNil R ∧ (∀ y : Y.states, Exceptional y.val) ∧
      Eight (Double.distances R) Y ∧
      IsClopen Y.one ∧ Strict (shift Y) ∧ FourOpen (shift Y) R Y.one ∧
      ChromaticNumber R 4 ∧ shared Y ∧
      ∀ x : Y.states, UniformWord x.val ∧ GapFour (Ones x.val) ∧
        ∀ r ∈ R, (r : ℤ) ∉ Diff (Ones x.val) := by
  obtain ⟨p,hp,hq,C,⟨H⟩⟩ := reversal_exists
  obtain ⟨Y,h⟩ := H.binary C.minimal C.unique C.away C.divides C.bohr
  have hs13 := cor13_1 h C.nil
  have h8 := cor13_2 h C.nil
  have hfour := h.exactly_four
  obtain ⟨h₀,hd,hb,hu,hf,ha⟩ := h
  exact ⟨C.chosen,Y,h₀,hd,hb,nil_geometric C.nil,C.nil,rank_two hq C H,
    PolynomialReturns.full C.nil,hs13,h8,Y.clopen,
    ⟨dense_orbits Y,unique hu⟩,⟨Y.clopen.isOpen,ha.1,covers hf,misses h₀ ha⟩,
    hfour,uniform_over_subshift hu,fun x =>
    ⟨Y.uniform_word x,Y.gap x hf,fun _ hr => Y.avoid_diff x ha hr
      (Nat.pos_of_ne_zero (fun e => h₀ (e ▸ hr)))⟩⟩


end Katznelson.Revised
end
