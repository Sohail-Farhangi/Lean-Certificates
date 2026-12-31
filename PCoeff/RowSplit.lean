module

public import PCoeff.RowCount

/-! # Separation of the two finite orbits -/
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


structure SplitPair (T : ℝ → ℝ) (P Q : Span) (m n : ℕ) (L c : ℝ) (A B : Finset ℝ) : Prop where
  low : Arc T P.lo Q.lo L n
  high : Arc T P.hi Q.hi L m
  far : ∀ i ≤ n, ∀ j ≤ m, T^[i] P.lo ≠ T^[j] P.hi
  cost : Offset T P Q m n c
  left : A = padded T P.lo n c 0
  right : B = padded T P.hi m (1-c) L

theorem not_zero (L : ℝ) : (0:ℝ) ∉ Ioo 0 L := fun h ↦ (lt_irrefl _) h.1
theorem not_length (L : ℝ) : L ∉ Ioo 0 L := fun h ↦ (lt_irrefl _) h.2

theorem SplitPair.full (h : SplitPair T P Q m n L c A B) : 0 < L :=
  h.low.first_room.1.trans h.low.first_room.2

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
