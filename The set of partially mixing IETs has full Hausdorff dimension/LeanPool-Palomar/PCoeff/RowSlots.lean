module

public import PCoeff.RowCharge

/-! # Integrality and lower bounds for the two kinds of slots -/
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


theorem slot_open (T : ℝ → ℝ) (Q : Span) (a : ℝ) (n j : ℕ) :
    Slot (ticket T Q a n j) :=
  slot (pay_whole ..) (ticket_nn ..)

theorem slot_shut (he : T^[m] a = Q.hi) (hj : j < m) :
    Slot (ticket T Q a m j - 1) :=
  slot ((pay_whole ..).sub ⟨1,by simp⟩) (sub_nonneg.mpr (ticket_one he hj))

theorem slot_zero : Slot 0 := ⟨0,by simp⟩

theorem capacity (h : Link p x P Q m n) (hy : y ∈ base x)
    (hc : c = fare (p.iet x) P Q m n l y) (hj : 0 < j) (hl : j ≤ l) :
    ticket (p.iet x) Q y l j ≤ stock (p.iet x) P m n c ((p.iet x)^[j] y) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [h.stock_eq hy hc hl]
  exact le_add_of_nonneg_left (pay_nn _ (sub_nonneg.mpr P.lt.le) _ _ _)

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
