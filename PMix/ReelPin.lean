module

public import PMix.ReelRecording

/-! # Inserting a planar conditional law into the pair space -/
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

def pin (y : Y) (p : Graph) := B.atKey y ((A.Frame (B.state y)).decode p)

theorem mpin : Measurable (Function.uncurry B.pin) :=
  (measurable_fst.prodMk ((A.canopy (B.meas.comp measurable_fst)).watch
    measurable_snd)).subtype_mk

theorem mpin_y (y : Y) : Measurable (B.pin y) :=
  B.mpin.comp (measurable_const.prodMk measurable_id)

def lifted (κ : Kernel Y Graph) [IsMarkovKernel κ] : Kernel Y B.Space where
  toFun y := (κ y).map (B.pin y)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun E he ↦ ?_
    simp only [Measure.map_apply (B.mpin_y _) he]
    exact Kernel.measurable_kernel_prodMk_left (B.mpin he)

theorem lifted_eq (κ : Kernel Y Graph) [IsMarkovKernel κ] (y : Y) :
    B.lifted κ y = (κ y).map (B.pin y) := rfl

instance lifted_markov (κ : Kernel Y Graph) [IsMarkovKernel κ] :
    IsMarkovKernel (B.lifted κ) := by
  constructor
  intro y
  rw [B.lifted_eq]
  constructor
  rw [Measure.map_apply (B.mpin_y _) MeasurableSet.univ,preimage_univ,measure_univ]

end Reel
end PMix.Reversal.Atlas
