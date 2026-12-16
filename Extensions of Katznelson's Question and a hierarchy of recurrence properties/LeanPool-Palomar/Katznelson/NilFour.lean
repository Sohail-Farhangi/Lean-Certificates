module
public import Katznelson.NilChain
public import Katznelson.UniqueTower

@[expose] public section
noncomputable section
namespace Katznelson
open NilBohr
open scoped Tower.Chain

/-- The same set gives the four-translate witness and the full
arithmetic nil-Bohr property. No appeal to an equivalence is needed. -/
theorem nil_four : ∃ (R : Set ℕ) (Y : Binary), FourWitness R Y ∧ NilBohrRecurrent R := by
  obtain ⟨C,hC⟩ := Tower.chain_saturated
  obtain ⟨Y,hY⟩ := reversal_implies_four C.reversal C.unique C.zero_out C.divides C.bohr
  exact ⟨C.chosen,Y,hY,hC.nil⟩

theorem bohr_four_of_nil : FourTranslates := by
  obtain ⟨R,Y,h,_⟩ := nil_four
  exact ⟨R,Y,h⟩

end Katznelson
end
