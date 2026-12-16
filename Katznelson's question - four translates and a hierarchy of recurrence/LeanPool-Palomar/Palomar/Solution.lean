module
public import Palomar.Challenge
public import Katznelson

@[expose] public section
namespace Katznelson.Submission

theorem sharp : Sharp := by
  obtain ⟨R,Y,h⟩ := theoremA
  exact ⟨R,h.1,h.2.1,h.2.2.1,h.exactly_four,Y,h.2.2.2⟩

theorem boundaries : BoundaryProblem := theoremB

theorem minima : Minima := fun _ hd => exact_minima hd
theorem exceptional_word : ExceptionalWord := exceptional
theorem budget : Budget := fun _ _ _ _ [_] hk hd hm _ ha =>
  Hamming.uniform_exception hk ha hd hm

end Katznelson.Submission
