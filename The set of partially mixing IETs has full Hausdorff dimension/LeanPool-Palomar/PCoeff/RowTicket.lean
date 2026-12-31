module

public import PCoeff.LoomDesign

/-! # Advancing a future-visit ticket by one step -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open Prism.Hinge.Strand Matrix
variable {P W : List (Fin k)}

namespace PrismPair
variable {L J : ℝ}

open scoped Classical
variable {P Q : Span} {D E R : Finset Span}

namespace Loom
variable {A B C F G : Finset ℝ} {q q' o o' : ℝ → ℝ} {ξ η : ℝ → List ℝ}
  {X Y Z H : List ℝ}

namespace RowArc


theorem ticket_step (T : ℝ → ℝ) (Q : Span) (a : ℝ) (hj : j < m) :
    ticket T Q a m j = ticket T Q a m (j+1) +
      band Q.hi (Q.hi-Q.lo) (T^[j+1] a) := by
  unfold ticket
  rw [show m-j = 1+(m-(j+1)) by omega,pay_add,Function.iterate_one,
    Function.iterate_succ_apply']
  simp [pay,add_comm]

theorem ticket_last (T : ℝ → ℝ) (Q : Span) (a : ℝ) (m : ℕ) :
    ticket T Q a m m = 0 := by simp [ticket,pay]

theorem high_end (Q : Span) : band Q.hi (Q.hi-Q.lo) Q.hi = 1 :=
  band_on (by rw [sub_sub_cancel]; exact Q.lt) le_rfl

theorem low_end (Q : Span) : band Q.hi (Q.hi-Q.lo) Q.lo = 0 := by
  simp [drift_eq]

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
