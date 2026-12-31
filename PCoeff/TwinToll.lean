module

public import PCoeff.TwinHit
public import PCoeff.TwinMean

/-! # The log height cost of a balanced visit -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Dock
open PMix.Rauzy Return PMix.Marker Suspend Radial Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {A J l v t b : List (Arrow (Fin k))} {x y z : Space k}
  {g : Gaps r A J} {F G : Set (Space k × Space k)}

open Sector
variable {a : Space k × Space k} {P : Space k × Space k → ℝ}

open PMix.Fixed.Clock Traverse.Twins
variable {u d b' : ℝ} {i j o : Fin k}


def toll (A : List (Arrow (Fin k))) (d : ℝ) := Real.log (1 + d * (Speed.length A)⁻¹)

theorem toll_pos (C : Return.Cut r A J) (hd : 0 < d) : 0 < toll A d :=
  Real.log_pos (lt_add_of_pos_right _ (mul_pos hd (fee_pos C)))

namespace Port
def Active (D : Port r A J p) (d : ℝ) :=
  ∃ z ∈ inlet r A, balanced p d (undo D.start z)

def price (D : Port r A J p) := Real.log (Speed.length D.start)

theorem price_nn (D : Port r A J p) (C : Return.Cut r A J) : 0 ≤ D.price :=
  Real.log_nonneg (C.large.le.trans (Speed.length_ge _))

theorem step (D : Port r A J p) (C : Return.Cut r A J) (hs : Standard r)
    (hd : 0 < d) (ha : D.Active d) (hv : v ≠ []) :
    D.price + toll A d ≤ Real.log (Speed.length (D.start ++ v)) := by
  have : NeZero k := C.ne
  obtain ⟨z,hz,hb⟩ := ha
  obtain ⟨e,t,rfl⟩ := List.exists_cons_of_ne_nil hv
  have hl := Speed.length_pos D.start
  have hu := fee_pos C
  rw [price,toll,← Real.log_mul hl.ne' (by positivity)]
  apply Real.log_le_log (by positivity)
  rw [show e :: t = [e] ++ t by rfl,← List.append_assoc]
  refine le_trans ?_ (Speed.length_mono _ _)
  have hw := (mul_le_mul_of_nonneg_left (after_floor C hs D.left (inlet_source hz))
    hd.le).trans ((hb e.winner).trans (after_high C hs D.left (inlet_source hz) e.winner))
  rw [show Speed.length (D.start ++ [e]) = Speed.length D.start + tick D.start e.winner by
    simp only [Speed.length,Speed.final_append,Speed.final_cons,Speed.final_nil,gain_sum]
    rfl]
  nlinarith only [hw]

end Port

end Dock
end PMix.Fixed
