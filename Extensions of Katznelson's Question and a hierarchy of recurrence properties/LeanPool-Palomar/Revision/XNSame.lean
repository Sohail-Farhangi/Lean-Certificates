module
public import Revision.TheoremA
public import Katznelson.NilWordConclusion
public import Katznelson.EightTranslates

/-! The two symbolic corollaries, now parameterized by the very witness used for the rank assertion. -/
@[expose] public section
noncomputable section
namespace Katznelson.Revised
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Paper MeasureTheory NilBohr Arithmetic

def Exceptional (y : Bits) : Prop :=
  UniformWord y ∧ frequencies y ∧ GapFour (Ones y) ∧
      (∀ B : Set ℤ, positivePart B ∈ arithmeticFilter →
        ¬ B ⊆ Diff (Ones y) ∧ NilBohrRecurrent (positivePart (B \ Diff (Ones y))) ∧
          NilReturns (positivePart (B \ Diff (Ones y)))) ∧
      ∃ B : Box, upperBanach (B.region \ Diff (Ones y)) = 0 ∧
        upperBanach (Int.ofNat '' positivePart (B.region \ Diff (Ones y))) = 0

theorem cor13_1 {R : Set ℕ} {Y : Binary} (h : FourWitness R Y) (hR : NilBohrRecurrent R)
    (y : Y.states) : Exceptional y.val := by
  obtain ⟨_,_,_,hs,h4,hav⟩ := h
  have hg := Y.gap y h4
  refine ⟨Y.uniform_word y,strict_frequencies hs y,hg,fun B hB => ?_,?_⟩
  · have hh : NilBohrRecurrent (positivePart (B \ Diff (Ones y.val))) := by
      intro m hm P ε hε
      have ht : specialNeighborhood P ε ∈ arithmeticFilter :=
        mem_arithmeticFilter.mpr ⟨m,hm,P,ε,hε,Set.Subset.rfl⟩
      obtain ⟨d,hd,⟨hp,hb⟩,_,hw⟩ := nil_hits hR (inter_mem hB ht)
      exact ⟨d,hp,⟨hp,hb,Y.avoid_diff y hav hd hp⟩,hw⟩
    obtain ⟨r,hr,hp,hb⟩ := nil_hits hR hB
    exact ⟨fun h => Y.avoid_diff y hav hr hp (h hb),hh,nil_geometric hh⟩
  obtain ⟨B,hB⟩ := folner hg.positive
  refine ⟨B,(zero_iff _).mpr hB,(zero_iff _).mpr (fun hp => hB (hp.mono ?_))⟩
  rintro _ ⟨n,hn,rfl⟩
  exact hn.2

def Eight (D : Set ℕ) (Y : Binary) : Prop :=
  ∃ (F : (Y.states × Bool) ≃ₜ (Y.states × Bool))
      (U : Set (Y.states × Bool)),
      0 ∉ D ∧ NilBohr.Syndetic D ∧ NilBohr.TwoLarge D ∧ ChromaticNumber D 8 ∧
      (∀ x, Dense (Set.range (fun n : ℤ => (F ^ n) x))) ∧
      (∃! μ : ProbabilityMeasure (Y.states × Bool),
        MeasurePreserving F (μ : Measure (Y.states × Bool)) μ) ∧
      IsClopen U ∧ U.Nonempty ∧ (⋃ i : Fin 8, (F : _ → _)^[i.val] ⁻¹' U) = univ ∧
      missed F D U

theorem cor13_2 {R : Set ℕ} {Y : Binary} (h : FourWitness R Y) (hR : NilBohrRecurrent R) :
    Eight (Double.distances R) Y := by
  have hm := h.exactly_four
  obtain ⟨hz,_,_,hs,hf,ha⟩ := h
  have hu : ∃! μ, (action (shift Y)).InvariantLaw μ := by
    rw [shift,recover]; exact hs
  refine ⟨Double.lift (shift Y),Y.one ×ˢ {false},
    Double.no_zero hz,Double.syndetic _,Double.large hR,Double.eight hm,
    (minimal_iff _).mp (Double.minimal _ ((minimal_iff _).mpr (dense_orbits Y))),
    ?_,?_,?_,?_,Double.avoids _ _ (misses hz ha)⟩
  · simp_rw [← invariant_iff]
    exact Double.unique_lift _ hu
  · exact Y.clopen.prod ⟨isClosed_discrete _,isOpen_discrete _⟩
  · obtain ⟨x,hx⟩ := ha.1
    exact ⟨(x,false),hx,rfl⟩
  apply Double.covered
  rw [shift,recover]
  exact hf


end Katznelson.Revised
end
