module

public import PMix.ReelParts

/-! # Separation and ergodic decomposition before choosing auxiliary phases -/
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

variable {κ : Kernel Y Graph} [IsMarkovKernel κ] {m : Measure Y}

variable [IsProbabilityMeasure m] [StandardBorelSpace Y] [Nonempty Y]

theorem decomposition (h : B.Family m κ) :
    ∃ b > 0, ∀ᵐ y ∂m, ∃ L : Kernel B.Space (B.pair y),
      IsMarkovKernel L ∧ L ∘ₘ B.lifted κ y = B.inside κ y ∧
        ∀ᵐ x ∂B.lifted κ y, A.Ladder b (B.state y) (L x) := by
  let H := B.frame (B.assembled h)
  have : Nonempty B.Space := ⟨B.pin (Classical.arbitrary Y) 0⟩
  obtain ⟨b,hb,hl⟩ := A.ladder_recording H B.recoding
  have he := component_identity H (Eventually.of_forall (B.lifted_key κ))
  refine ⟨b,hb,?_⟩
  filter_upwards [he,Measure.ae_ae_of_ae_comp hl] with y hy hl'
  refine ⟨B.parts y H.kernel,B.parts_prob _ _,B.parts_total y H.kernel hy,?_⟩
  filter_upwards [hl',B.lifted_key κ y] with x hx hk
  rw [B.parts_at,← hk]
  exact hx

end Reel
end PMix.Reversal.Atlas
