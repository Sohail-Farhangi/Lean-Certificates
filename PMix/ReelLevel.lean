module

public import PMix.ReelBij
public import PMix.ReelBorel

/-! # The integer action shifting the central level -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory


namespace Reel
open PMix.Sectors
variable {Y : Type*} [MeasurableSpace Y] {A : U.Admitted ω D δ} (B : Reel A Y)

def retreat [StandardBorelSpace Y] : B.Space ≃ᵐ B.Space :=
  let E := Equiv.ofBijective _ B.bij
  ⟨E,B.mback,inverse_meas E B.mback⟩

def advance : Equiv.Perm B.Space := (Equiv.ofBijective _ B.bij).symm

theorem ab (x : B.Space) : B.advance (B.back x) = x := B.advance.apply_symm_apply x

theorem ba (x : B.Space) : B.back (B.advance x) = x := B.advance.symm_apply_apply x

def level (a : ℤ) : B.Space → B.Space := ⇑(B.advance ^ a)

theorem lzero : B.level 0 = id := by rw [level,_root_.zpow_zero]; rfl

theorem lone : B.level 1 = B.advance := by rw [level,_root_.zpow_one]

theorem ladd (a b : ℤ) : B.level (a+b) = B.level a ∘ B.level b := by
  rw [level,_root_.zpow_add]; rfl

theorem lsucc (a : ℤ) : B.level (a+1) = B.advance ∘ B.level a := by
  rw [add_comm,B.ladd,B.lone]

theorem lpred (a : ℤ) : B.level (a-1) = B.back ∘ B.level a := by
  have he : B.level (-1) = B.back := by rw [level,_root_.zpow_neg,_root_.zpow_one]; rfl
  rw [sub_eq_add_neg,add_comm,B.ladd,he]

end Reel
end PMix.Reversal.Atlas
