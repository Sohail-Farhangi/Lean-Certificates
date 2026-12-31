module

public import PMix.MarkedParts
public import PMix.TwistMixture

/-! # The marked stationary choice for a single test -/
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
  [IsProbabilityMeasure m] [StandardBorelSpace Y] [Nonempty Y]

theorem whole (h : B.Family m κ) (hs : Stream B.state B.step π) :
    ∀ᵐ y ∂m, (A.Frame (B.state y)).Alone (B.inside κ y) (π y) := by
  filter_upwards [B.mark_decomp h hs] with y hy
  obtain ⟨L,hL,he,hv⟩ := hy
  rw [← he]
  apply (A.Frame (B.state y)).alone_mixture
  filter_upwards [hv] with x hx
  rcases hx with hd|hr
  · exact (A.Frame _).alone_diag hd
  exact (A.Frame _).alone_reject (hs.tuned _) hr

end Reel
end PMix.Reversal.Atlas
