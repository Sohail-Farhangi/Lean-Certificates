module

public import PMix.ReelBase

/-! # Changing the level of a valid encoded pair -/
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

abbrev pair (y : Y) := (A.Frame (B.state y)).Pair

def read (x : B.Space) : B.pair (B.key x) := (A.Frame (B.chart x)).decode (B.view x)

theorem put_read (x : B.Space) : B.atKey (B.key x) (B.read x) = x :=
  Subtype.ext (Prod.ext rfl (B.snap x))

theorem read_put (y : Y) (p : B.pair y) : B.read (B.atKey y p) = p :=
  (A.Frame (B.state y)).decode_snap p

theorem prev (y : Y) : U.Link (B.state (B.step.symm y)).val (B.state y).val := by
  simpa only [MeasurableEquiv.apply_symm_apply] using B.link (B.step.symm y)

def roll (y : Y) : B.pair y ≃ᵐ B.pair (B.step.symm y) :=
  (A.returns (B.prev y)).pairs _ _

def back (x : B.Space) := B.atKey (B.step.symm (B.key x)) (B.roll _ (B.read x))

theorem back_put (y : Y) (p : B.pair y) :
    B.back (B.atKey y p) = B.atKey (B.step.symm y) (B.roll y p) :=
  congrArg (fun a ↦ B.atKey (B.step.symm y) (B.roll y a)) (B.read_put y p)

end Reel
end PMix.Reversal.Atlas
