module
public import Katznelson.CylinderFrequency
public import Katznelson.Banach
public import Katznelson.TheoremA

/-! Bohr special case of Corollary 13.1 and its following assertion on uniform frequencies, with the same sequence. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


/-- Uniform recurrence applies to every finite pattern actually seen,
not just the initial segment or the pattern centered at zero. -/
theorem every_pattern {y : Bits} (hy : UniformWord y)
    (F : Finset ℤ) (w : Bits) (a : ℤ) (h : ∀ i ∈ F, y (i+a) = w i) :
    Syndetic {t : ℤ | ∀ i ∈ F, y (i+t) = w i} := by
  obtain ⟨G,hG⟩ := hy (F.image fun i => i+a)
  refine ⟨G,fun b => ?_⟩
  obtain ⟨j,hj,hp⟩ := hG (b-a)
  refine ⟨j,hj,fun i hi => ?_⟩
  rw [← h i hi,show i+(b+j) = i+a+(b-a+j) by ring]
  exact hp _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)


theorem with_frequencies :
    ∃ y : Bits, UniformWord y ∧ frequencies y ∧ GapFour (Ones y) ∧
      (∀ B : Box, ¬ B.region ⊆ Diff (Ones y)) ∧
      (∀ B : Box, Bohr (positivePart (B.region \ Diff (Ones y)))) ∧
      ∃ B : Box, upperBanach (B.region \ Diff (Ones y)) = 0 ∧
        upperBanach (Int.ofNat '' positivePart (B.region \ Diff (Ones y))) = 0 := by
  obtain ⟨R,Y,_,_,hR,hs,h4,hav⟩ := bohr_corollary
  obtain ⟨y⟩ := Y.ne.to_subtype
  have hg := Y.gap y h4
  have hb (B : Box) := hR.inside B (fun _ hn hp => Y.avoid_diff y hav hn hp)
  refine ⟨y.val,Y.uniform_word y,strict_frequencies hs y,hg,fun B hs => ?_,hb,?_⟩
  · obtain ⟨n,⟨_,hn,hd⟩,_⟩ := (hb B).exists_pos
    exact hd (hs hn)
  obtain ⟨B,hB⟩ := folner hg.positive
  refine ⟨B,(zero_iff _).mpr hB,(zero_iff _).mpr (fun hp => hB (hp.mono ?_))⟩
  rintro _ ⟨n,hn,rfl⟩
  exact hn.2

end Katznelson.Paper
end
