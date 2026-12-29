module
public import Covers.Window

/-! Well-defined minima and the proved range of both covering numbers. No optimality assertion. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Set Filter Topology Function MeasureTheory TopologicalSpace

def coverNumber (P : Set Profile) := sInf {n | loose P n}
def consecutiveNumber (P : Set Profile) := sInf {n | consecutive P n}

theorem range_cover {P : Set Profile} (hp : P.Nontrivial) (hc : IsClosed P) :
    loose P (coverNumber P) ∧ consecutive P (consecutiveNumber P) ∧
    4 ≤ coverNumber P ∧ coverNumber P ≤ consecutiveNumber P ∧ consecutiveNumber P ≤ 11 := by
  have ht := cons11 hp.nonempty hc
  have ha : loose P (coverNumber P) := Nat.sInf_mem (s:={n | loose P n}) ⟨11,arbitrary ht⟩
  have hb : consecutive P (consecutiveNumber P) :=
    Nat.sInf_mem (s:={n | consecutive P n}) ⟨11,ht⟩
  exact ⟨ha,hb,at_least_four hp ha,Nat.sInf_le (s:={n | loose P n}) (arbitrary hb),
    Nat.sInf_le (s:={n | consecutive P n}) ht⟩

/-- Question 29.2 (one possible affirmative answer). Not a theorem. -/
def UniformFour : Prop :=
  ∀ P : Set Profile, P.Nonempty → IsClosed P → loose P 4

/-- The consecutive version of the same question. -/
def UniformFourConsecutive : Prop :=
  ∀ P : Set Profile, P.Nonempty → IsClosed P → consecutive P 4

end Katznelson.Eleven
end
