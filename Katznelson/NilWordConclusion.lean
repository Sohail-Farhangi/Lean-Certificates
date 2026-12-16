module
public import Katznelson.WordConclusion
public import Katznelson.NilGeometry
public import Katznelson.NilFour

@[expose] public section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology NilBohr Arithmetic

/-- Simultaneously the exceptional set inside every nil-neighborhood
remains nil-Bohr recurrent and for a basic Bohr box it has zero upper
Banach density. Both conclusions refer to this single sequence. -/
theorem nil_with_frequencies :
    ∃ y : Bits, UniformWord y ∧ frequencies y ∧ GapFour (Ones y) ∧
      (∀ B : Set ℤ, positivePart B ∈ arithmeticFilter →
        ¬ B ⊆ Diff (Ones y) ∧ NilBohrRecurrent (positivePart (B \ Diff (Ones y))) ∧
          NilReturns (positivePart (B \ Diff (Ones y)))) ∧
      ∃ B : Box, upperBanach (B.region \ Diff (Ones y)) = 0 ∧
        upperBanach (Int.ofNat '' positivePart (B.region \ Diff (Ones y))) = 0 := by
  obtain ⟨R,Y,⟨_,_,_,hs,h4,hav⟩,hR⟩ := nil_four
  obtain ⟨y⟩ := Y.ne.to_subtype
  have hg := Y.gap y h4
  refine ⟨y.val,Y.uniform_word y,strict_frequencies hs y,hg,fun B hB => ?_,?_⟩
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

end Katznelson.Paper
end
