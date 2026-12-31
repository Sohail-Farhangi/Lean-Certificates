module

public import PMix.TwistGap
public import PMix.TwistRational

/-! # The difference cocycle on two copies of a chart -/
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


open scoped ComplexConjugate

def beat (z : Book (n+1)) (t : ℝ) := pairPhase (C.voice z t)

theorem beat_one (hz : Tuned z) (t : ℝ) : IsPhase (C.beat z t) :=
  ((C.voiced hz).unit t).pair

theorem beat_gap (hz : Tuned z) (hw : Tuned w) (t : ℝ) :
    diff ν (C.voice (quotient z w) t) =
      ∫ p, ‖C.beat z t p - C.beat w t p‖ ∂ν := by
  apply integral_congr_ae
  refine .of_forall fun p ↦ ?_
  have h : pairPhase (C.voice (quotient z w) t) p =
      C.beat z t p * conj (C.beat w t p) := by
    simp only [beat,pairPhase,voice,quotient,map_mul]
    ring
  dsimp only
  rw [← phase_ratio (((C.voiced (hz.quotient hw)).unit t).2 p.2),
    ← phase_ratio ((C.beat_one hw t).2 p)]
  exact congrArg (fun z : ℂ ↦ ‖z-1‖) h

end PMix.Sectors.Board.Rows
