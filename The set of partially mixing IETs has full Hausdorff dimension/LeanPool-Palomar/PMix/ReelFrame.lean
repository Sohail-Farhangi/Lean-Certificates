module

public import PMix.ReelLaw
public import PMix.ReelKey

/-! # The countable family is normal under changes of level -/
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

variable {ν : Measure B.Space}

theorem switch_key (i : ℤ × ℚ) (x : B.Space) : B.key (B.switch i x) = B.key x :=
  (B.shifted_key (B.key_pulse i.2 (B.level i.1 x)) (-i.1)).trans
    (congrArg B.key (B.inverse_level i.1 x))

theorem switch_level (a : ℤ) (i : ℤ × ℚ) :
    B.level a ∘ B.switch i = B.switch (i.1-a,i.2) ∘ B.level a := by
  simp only [switch,← Function.comp_assoc,← B.ladd]
  rw [show a + -i.1 = -(i.1-a) by omega]
  rw [Function.comp_assoc,Function.comp_assoc,← B.ladd,sub_add_cancel]
  rfl

theorem frame [StandardBorelSpace Y] (h : B.Law ν) :
    Components.Frame ν B.switch B.key B.level := by
  refine ⟨B.switch_law h,B.level_law h,?_,?_,?_,B.mkey,?_⟩
  · rw [B.lzero]; exact fun _ ↦ rfl
  · intro a; rw [B.ladd]
  · exact fun a i ↦ ⟨(i.1-a,i.2),EventuallyEq.of_eq (B.switch_level a i)⟩
  exact fun i ↦ EventuallyEq.of_eq (funext (B.switch_key i))

end Reel
end PMix.Reversal.Atlas
