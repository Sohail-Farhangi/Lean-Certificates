module
public import Katznelson.NilFour
public import Katznelson.NilGeometry
public import Katznelson.Exception

/-! Nil-Bohr recurrence and the strictly ergodic witness. -/
@[expose] public section
namespace Katznelson

/-- Theorem A. One subset of the positive multiples of four, for all
finite-step nilsystems simultaneously and with a four-translate witness. -/
theorem theoremA : ∃ R Y, FourWitness R Y ∧ NilReturns R ∧
    NilBohr.NilBohrRecurrent R ∧ ChromaticNumber R 4 := by
  obtain ⟨R,Y,h,hR⟩ := nil_four
  exact ⟨R,Y,h,nil_geometric hR,hR,h.exactly_four⟩

theorem bohr_corollary : FourTranslates := by
  obtain ⟨R,Y,h,_⟩ := theoremA
  exact ⟨R,Y,h⟩

/-- Corollary 4.1. -/
theorem exact_minima {d : ℕ} (hd : 0 < d) :
    LeastColors (fun S => BohrRank S d) 4 ∧ LeastColors (FiniteTest d) (min (d+1) 4) :=
  exact_minima_of_four bohr_corollary hd

/-- Ordinary Bohr version; see Paper.nil_with_frequencies for Corollary 13.1. -/
theorem exceptional : ExceptionalWord := exceptional_of_four bohr_corollary

end Katznelson
