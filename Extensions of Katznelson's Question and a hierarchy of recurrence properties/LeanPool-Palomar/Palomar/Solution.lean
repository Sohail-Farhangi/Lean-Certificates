module
public import Palomar.Challenge
public import Katznelson
public import Revision.XNSynthesis
public import Revision.PaperRank
public import Revision.PaperDistal
public import Revision.Boundaries
public import Covers.Rank
public import Covers.Distal
public import Covers.Boundary
public import Covers.Singleton
public import Covers.Cases

@[expose] public section
namespace Katznelson.Submission

theorem sharp : Sharp := by
  obtain ⟨R,Y,h,hn,ha,hc⟩ := theoremA
  exact ⟨R,h.1,h.2.1,h.2.2.1,hn,ha,hc,Y,h.2.2.2⟩

theorem boundaries : BoundaryProblem := theoremB

theorem minima : Minima := fun _ hd => exact_minima hd
theorem exceptional_word : ExceptionalWord := exceptional
theorem budget : Budget := fun _ _ _ _ [_] hk hd hm _ ha =>
  Hamming.uniform_exception hk ha hd hm

/-- All parts of Theorem A, including the polynomial strengthening
and the two consequences for the same construction in Section 13. -/
theorem articleA : ArticleA := Revised.fullA

/-- Theorem B, one set at each positive rank and four consecutive translates. -/
theorem articleB : ArticleB := fun _ h => Stack.Clock.paperB h

/-- Theorem C, with the pointwise, measurable and four-cover conclusions on one S. -/
theorem articleC : ArticleC := Revised.paperC_four

/-- Theorem D: injection in one direction, homeomorphism and an eleven-cover for the example. -/
theorem articleD : ArticleD := Revised.paperD_eleven

end Katznelson.Submission
