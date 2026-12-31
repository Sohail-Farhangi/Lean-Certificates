module

public import PMix.ReelPin

/-! # The lifted law in the intrinsic pair coordinates -/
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

def inside (κ : Kernel Y Graph) (y : Y) : Measure (B.pair y) :=
  (κ y).map (A.Frame (B.state y)).decode

theorem at_meas (y : Y) : Measurable (B.atKey y) :=
  (measurable_const.prodMk (A.Frame (B.state y)).snapshot_emb.measurable).subtype_mk

theorem at_preserves (κ : Kernel Y Graph) [IsMarkovKernel κ] (y : Y) :
    MeasurePreserving (B.atKey y) (B.inside κ y) (B.lifted κ y) := by
  refine ⟨B.at_meas y,?_⟩
  rw [inside,Measure.map_map (B.at_meas y) (A.Frame (B.state y)).mdecode]
  rfl

theorem pin_preserves (κ : Kernel Y Graph) [IsMarkovKernel κ] (y : Y) :
    MeasurePreserving (B.pin y) (κ y) (B.lifted κ y) := ⟨B.mpin_y _,rfl⟩

theorem pulse_at (y : Y) (p : B.pair y) (t : ℝ) :
    B.pulse t (B.atKey y p) = B.atKey y ((A.Frame (B.state y)).V.together.move t p) :=
  congrArg (fun a ↦ B.atKey y ((A.Frame (B.state y)).V.together.move t a)) (B.read_put y p)

end Reel
end PMix.Reversal.Atlas
