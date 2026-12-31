module

public import PMix.TapeFamily

/-! # A history chosen before subsequent phase tests -/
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

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y]

def Admitted.Splits (u : U.states ω) (J : ProbabilityMeasure Graph) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∃ (X : Type) (_ms : MeasurableSpace X) (m : Measure X),
    IsProbabilityMeasure m ∧ ∃ L : Kernel X (A.Frame u).Pair, IsMarkovKernel L ∧
      L ∘ₘ m = A.intrinsic u J ∧ ∀ᵐ x ∂m, A.Ladder b u (L x)

namespace Index
variable (I : U.Index ω Y)

theorem choose [StandardBorelSpace Y] [Nonempty Y] {m : Measure Y} [IsProbabilityMeasure m]
    (h : MeasurePreserving I.shift m m) :
    ∃ y : Y, A.Splits (I.node y) (I.pairLaw y) := by
  obtain ⟨b,hb,ht⟩ := (I.reel A).decomposition (I.family A h)
  obtain ⟨y,L,hL,h₁,h₂⟩ := ht.exists
  exact ⟨y,b,hb,(I.reel A).Space,inferInstance,(I.reel A).lifted I.kernel y,
    inferInstance,L,hL,h₁,h₂⟩

end Index
end PMix.Reversal.Atlas
