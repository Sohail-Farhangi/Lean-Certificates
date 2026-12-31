module

public import PMix.ReelLadder

/-! # Fiberwise mixture of components with separated future histories -/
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

def parts (y : Y) (H : Kernel B.Space B.Space) :=
  H.map (A.sample (B.state y) B.view)

theorem parts_at (y : Y) (H : Kernel B.Space B.Space) (x : B.Space) :
    B.parts y H x = (H x).map (A.sample (B.state y) B.view) :=
  Kernel.map_apply _ (A.msample _ B.mview) _

theorem parts_prob (y : Y) (H : Kernel B.Space B.Space) [IsMarkovKernel H] :
    IsMarkovKernel (B.parts y H) := by
  constructor
  intro x
  rw [B.parts_at]
  constructor
  rw [Measure.map_apply (A.msample _ B.mview) MeasurableSet.univ,preimage_univ,measure_univ]

theorem parts_total (y : Y) (H : Kernel B.Space B.Space)
    (h : H ∘ₘ B.lifted κ y = B.lifted κ y) :
    B.parts y H ∘ₘ B.lifted κ y = B.inside κ y := by
  rw [parts,← Measure.map_comp _ _ (A.msample _ B.mview),h,
    ← (B.at_preserves κ y).map_eq,Measure.map_map (A.msample _ B.mview) (B.at_meas y)]
  have he : A.sample (B.state y) B.view ∘ B.atKey y = id := funext (B.read_put y)
  rw [he,Measure.map_id]

end Reel
end PMix.Reversal.Atlas
