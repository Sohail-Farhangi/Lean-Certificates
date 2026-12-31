module

public import PMix.TwistPlan
public import PMix.TwistSmall

/-! # Time addition for finite averages on the phase bundle -/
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

open ProbabilityTheory
open scoped ProbabilityTheory
variable {π : Measure (Book (n+1))}


open PMix.Twist.Hull

theorem engine_zero (p : C.Air) : C.engine 0 p = 1 := by
  by_cases hz : Tuned p.1
  · simp [engine,hz,beat,pairPhase,(C.voiced hz).zero]
  simp [engine,hz]

theorem engine_add (p : C.Air) (q t : ℚ) :
    C.engine (q+t) p = C.engine q p * C.engine t (C.ride q p) := by
  have he : (C.ride q p).1 = p.1 := rfl
  unfold engine
  rw [he]
  by_cases hz : Tuned p.1
  · simp only [ite_eq_left hz,beat,pairPhase,Rat.cast_add,(C.voiced hz).add,map_mul]
    simp only [ride,Prod.map,Motion.together,Equiv.prodCongr_apply]
    ring
  rw [ite_eq_right hz,ite_eq_right hz,ite_eq_right hz,one_mul]

def planMean (u : C.Air → ℂ) (v : Plan) (p : C.Air) :=
  v.eval (fun q ↦ act C.ride C.engine q u p)

theorem planMean_delay (u : C.Air → ℂ) (v : Plan) (q : ℚ) :
    C.planMean u (v.delay q) = act C.ride C.engine q (C.planMean u v) := by
  funext p
  apply Plan.scaled
  intro t
  have he : C.ride (q+t) p = C.ride t (C.ride q p) :=
    Prod.ext rfl (by simp only [ride,Prod.map,Rat.cast_add,C.V.together.add])
  rw [act,act,C.engine_add,he,mul_assoc]

end PMix.Sectors.Board.Rows
