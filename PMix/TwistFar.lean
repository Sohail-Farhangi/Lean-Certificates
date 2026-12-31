module

public import PMix.TwistBeat
public import PMix.TwistSparse

/-! # Separation of rational-time transfer functions in the chart L1 space -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Pair}

open PMix.Twist PMix.Variation PMix.Zip Period
open scoped Classical Matrix
variable {z w : Book (n+1)} {p : C.Points} {s t : ℝ}

open PMix.Components


def Transfers (ν : Measure C.Pair) (z : Book (n+1)) (f : C.Pair → ℂ) :=
  Hull.Fixed ν (fun q : ℚ ↦ action C.V.together q) (fun q ↦ C.beat z q) f

theorem transfers_far [IsFiniteMeasure ν] (hm : ∀ t, MeasurePreserving (C.V.together.move t) ν ν)
    {f g : C.Pair → ℂ} {d : ℝ} (hz : Tuned z) (hw : Tuned w)
    (hf : IsPhase f) (hg : IsPhase g) (hi : C.Transfers ν z f) (hj : C.Transfers ν w g)
    (hn : ¬ Good ν (C.voice (quotient z w)) d) :
    d/2 ≤ dist ((hf.int (m:=ν)).toL1 f) ((hg.int (m:=ν)).toL1 g) := by
  rw [phase_dist hf hg]
  by_contra! h
  apply hn
  apply C.good_of_rat (hz.quotient hw)
  intro q
  rw [C.beat_gap hz hw]
  exact (twist_gap (hm q) (C.beat_one hz _) (C.beat_one hw _) hf hg (hi q) (hj q)).trans
    (by linarith)

end PMix.Sectors.Board.Rows
