module
public import Katznelson.UniqueTower
public import Katznelson.Exception

/-! The sharp strictly ergodic witness and its consequences. -/
@[expose] public section
namespace Katznelson
open scoped Tower.Chain

/-- Theorem A. A single Bohr recurrent subset of 4ℕ has a strictly
ergodic binary witness with four consecutive translates. -/
theorem theoremA : FourTranslates := by
  obtain ⟨C⟩ := Tower.chain
  exact ⟨C.chosen,reversal_implies_four C.reversal C.unique C.zero_out C.divides C.bohr⟩

/-- Corollary 4.1. -/
theorem exact_minima {d : ℕ} (hd : 0 < d) :
    LeastColors (fun S => BohrRank S d) 4 ∧ LeastColors (FiniteTest d) (min (d+1) 4) :=
  exact_minima_of_four theoremA hd

/-- Corollary 7.1. -/
theorem exceptional : ExceptionalWord := exceptional_of_four theoremA

end Katznelson
