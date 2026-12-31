module

public import PMix.MarkedVanish
public import PMix.ReelDecomposition

/-! # Disintegrating after a stationary marking, without conditioning on samples -/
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

open PMix.Twist PMix.Sectors PMix.Isolation


namespace Reel
open PMix.Sectors
variable {Y : Type*} [MeasurableSpace Y] {A : U.Admitted ω D δ} (B : Reel A Y)

variable {κ : Kernel Y Graph} [IsMarkovKernel κ] {m : Measure Y}

open Admitted


variable {π : Kernel Y (Book (n+2))} [IsMarkovKernel π]

omit [IsMarkovKernel π] in
theorem lift_stream (hs : Stream B.state B.step π) :
    Stream B.chart (B.level 1) (π.comap B.key B.mkey) where
  tuned x := hs.tuned (B.key x)
  diffuse x := hs.diffuse (B.key x)
  push x := by
    rw [B.lone]
    change MeasurePreserving _ (π (B.key x)) (π (B.key (B.advance x)))
    rw [B.key_forward]
    exact hs.push _

variable [IsProbabilityMeasure m] [StandardBorelSpace Y] [Nonempty Y]

theorem mark_decomp (h : B.Family m κ) (hs : Stream B.state B.step π) :
    ∀ᵐ y ∂m, ∃ L : Kernel B.Space (B.pair y),
      IsMarkovKernel L ∧ L ∘ₘ B.lifted κ y = B.inside κ y ∧
        ∀ᵐ x ∂B.lifted κ y, A.Vanish (B.state y) (L x) (π y) := by
  let H := B.frame (B.assembled h)
  have : Nonempty B.Space := ⟨B.pin (Classical.arbitrary Y) 0⟩
  have hl := A.vanish_recording H B.recoding (B.lift_stream hs)
  have he := component_identity H (Eventually.of_forall (B.lifted_key κ))
  filter_upwards [he,Measure.ae_ae_of_ae_comp hl] with y hy hl'
  refine ⟨B.parts y H.kernel,B.parts_prob _ _,B.parts_total y H.kernel hy,?_⟩
  filter_upwards [hl',B.lifted_key κ y] with x hx hk
  rw [B.parts_at,← hk]
  exact hx

end Reel
end PMix.Reversal.Atlas
