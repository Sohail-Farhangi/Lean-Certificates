module

public import PMix.TapeAdjacent

/-! # Stationary systems of realized tapes give measurable pair kernels -/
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

structure Index (U : Atlas n) (ω : ℕ → Fin U.L.m) (Y : Type)
    [MeasurableSpace Y] [TopologicalSpace Y] where
  shift : Y ≃ᵐ Y
  play : Y → U.Tape
  cont : Continuous play
  real : ∀ y, play y ∈ U.actual ω
  next : ∀ y, play (shift y) = move 1 (play y)

namespace Index
variable (I : U.Index ω Y)

def node (y : Y) : U.states ω := ⟨(I.play y 0).1, actual_state (I.real y)⟩

def pairLaw (y : Y) := (I.play y 0).2.map Prod.fst

omit [OpensMeasurableSpace Y] in
theorem node_cont : Continuous I.node :=
  (((continuous_apply (0:ℤ)).comp I.cont).fst).subtype_mk _

omit [OpensMeasurableSpace Y] in
theorem law_cont : Continuous I.pairLaw := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have h := ((continuous_apply (0:ℤ)).comp I.cont).snd.tendsto y
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h continuous_fst

def kernel : Kernel Y Graph := Weak.kernel I.law_cont

instance : IsMarkovKernel I.kernel := by unfold kernel; infer_instance

omit [OpensMeasurableSpace Y] in
theorem next_zero (y : Y) : I.play (I.shift y) 0 = I.play y 1 := by
  rw [I.next,move,zero_add]

def reel : Reel A Y where
  step := I.shift
  state := I.node
  meas := I.node_cont.measurable
  link y := by
    change U.Link (I.play y 0).1 (I.play (I.shift y) 0).1
    rw [I.next_zero]
    exact A.actual_link (I.real y)

end Index
end PMix.Reversal.Atlas
