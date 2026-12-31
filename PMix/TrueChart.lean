module

public import PMix.AccessRecording
public import PMix.BlocksMove

/-! # The planar tower chart at an actual (integral-height) stage -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

def domain (w r : Row (n+2)) : Set Plane :=
  {p | ∃ i, p.1 ∈ piece (reversal (n+1)).top w i ∧ p.2 ∈ Ico 0 (r i)}

theorem domain_meas (w r : Row (n+2)) : MeasurableSet (domain w r) := by
  rw [domain,ofPred_exists]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_Ico.prod measurableSet_Ico

def squareUnit : Set Plane := Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1

theorem square_meas : MeasurableSet squareUnit := measurableSet_Ico.prod measurableSet_Ico

theorem square_law : volume.restrict squareUnit = μ.prod μ := by
  rw [squareUnit,Measure.volume_eq_prod,μ,Measure.prod_restrict]

def climb (x : Row (n+2)) (k : ℕ) (u : ℝ) := (exchange (evenOrder n) x)^[k] u

def flatten (x : Row (n+2)) (p : Plane) : Plane :=
  (climb x ⌊p.2⌋₊ p.1,p.2 - ⌊p.2⌋₊)

theorem mflatten : Measurable (flatten x) := by
  have h : Measurable (fun p : Plane ↦ ⌊p.2⌋₊) := measurable_snd.nat_floor
  have hf (i : ℕ) : Measurable (fun p : Plane ↦ climb x i p.1) :=
    ((measurable_exchange _ _).iterate i).comp measurable_fst
  exact (Figure.along (f := fun p : Plane ↦ fun i ↦ climb x i p.1) hf h).prodMk
    (measurable_snd.sub ((measurable_of_countable (fun i : ℕ ↦ (i:ℝ))).comp h))

end PMix.Reversal
