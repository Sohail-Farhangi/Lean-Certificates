module

public import PMix.ChartSeparation

/-! # One central planar pair over a two-sided history -/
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


structure Reel (A : U.Admitted ω D δ) (Y : Type*) [MeasurableSpace Y] where
  step : Y ≃ᵐ Y
  state : Y → U.states ω
  meas : Measurable state
  link : ∀ y, U.Link (state y).val (state (step y)).val

namespace Reel
open PMix.Sectors
variable {Y : Type*} [MeasurableSpace Y] {A : U.Admitted ω D δ} (B : Reel A Y)

def frames : Set (Y × Graph) :=
  {x | (A.Frame (B.state x.1)).snapshot ((A.Frame (B.state x.1)).decode x.2) = x.2}

theorem frames_meas : MeasurableSet B.frames :=
  measurableSet_eq_fun ((A.canopy (B.meas.comp measurable_fst)).watch measurable_snd) measurable_snd

abbrev Space := ↥B.frames

instance borel [StandardBorelSpace Y] : StandardBorelSpace B.Space :=
  B.frames_meas.standardBorel

def key (x : B.Space) : Y := x.val.1
def view (x : B.Space) : Graph := x.val.2
def chart (x : B.Space) := B.state (B.key x)

theorem mkey : Measurable B.key := measurable_subtype_coe.fst
theorem mview : Measurable B.view := measurable_subtype_coe.snd
theorem mchart : Measurable B.chart := B.meas.comp B.mkey

def atKey (y : Y) (p : (A.Frame (B.state y)).Pair) : B.Space :=
  ⟨(y,(A.Frame (B.state y)).snapshot p),by
    change (A.Frame (B.state y)).snapshot ((A.Frame (B.state y)).decode
      ((A.Frame (B.state y)).snapshot p)) = _
    rw [Board.Rows.decode_snap]⟩

theorem snap (x : B.Space) :
    (A.Frame (B.chart x)).snapshot ((A.Frame (B.chart x)).decode (B.view x)) = B.view x :=
  x.property

end Reel
end PMix.Reversal.Atlas
