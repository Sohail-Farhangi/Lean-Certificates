module

public import PCoeff.RowSplit
public import PCoeff.RowTicket

/-! # Choosing the position of an interior event -/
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


def charge (T : ℝ → ℝ) (a : ℝ) (m : ℕ) (Q : Span) (r t : ℝ) :=
  if h : ∃ j, 0 < j ∧ j < m ∧ T^[j] a = t then
    ticket T Q a m h.choose - r else 0

theorem Arc.charge_at (h : Arc T a b L m) (hj : 0 < j) (hl : j < m) (Q : Span) (r : ℝ) :
    charge T a m Q r (T^[j] a) = ticket T Q a m j - r := by
  have he : ∃ i, 0 < i ∧ i < m ∧ T^[i] a = T^[j] a := ⟨j,hj,hl,rfl⟩
  rw [charge,dite_eq_left he,h.inject he.choose_spec.2.2]

theorem charge_out (ht : t ∉ pool T a m) (Q : Span) (r : ℝ) :
    charge T a m Q r t = 0 := by
  rw [charge,dite_eq_right (mt mem_pool.mpr ht)]

def seats (T : ℝ → ℝ) (P Q : Span) (m n : ℕ) (t : ℝ) :=
  charge T P.lo n Q 0 t + charge T P.hi m Q 1 t

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
