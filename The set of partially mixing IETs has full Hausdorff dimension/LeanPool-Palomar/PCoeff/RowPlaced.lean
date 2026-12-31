module

public import PCoeff.RowSplit

/-! # Generic placement of the two orbit segments -/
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


structure Placed (p : Rows (Fin k)) (x : Fin k → ℝ) (P Q : Span) (m n : ℕ) (L : ℝ) : Prop where
  high : Arc (p.iet x) P.hi Q.hi L m
  low : Arc (p.iet x) P.lo Q.lo L n
  far : ∀ i ≤ n, ∀ j ≤ m, (p.iet x)^[i] P.lo ≠ (p.iet x)^[j] P.hi
  avoid : ∀ i, ∀ j < m, (p.iet x)^[j] P.hi ≠ hub p x i
  center : ∀ j < m, (p.iet x)^[j] P.hi ≠ L/2

theorem Placed.split (h : Placed p x P Q m n L) (hc : Offset (p.iet x) P Q m n c) :
    ∃ A B, SplitPair (p.iet x) P Q m n L c A B :=
  ⟨_,_,h.low,h.high,h.far,hc,rfl,rfl⟩

theorem Placed.link (h : Placed p x P Q U.length V.length L)
    (hp : Standard p) (hx : ∀ i, 0 < x i)
    (hL : L = ∑ i, x i) (hu : follows p x U P.hi Q.hi) (hv : follows p x V P.lo Q.lo)
    (hj : Suspend.height p (vector V - vector U) = 0)
    (he : P.hi-Q.hi = P.lo-Q.lo) (hs : P.lo < position p.top x i)
    (ht : position p.top x i ≤ P.hi) :
    Link p x P Q U.length V.length := by
  have ha := h.high.first_room
  have hb := h.low.first_room
  rw [hL] at ha hb
  refine ⟨hp,hx,⟨ha.1.le,ha.2⟩,⟨hb.1.le,hb.2⟩,h.high.inject,⟨i,hs,ht⟩,?_,he⟩
  exact ⟨vector U,vector V,⟨U,by rwa [sub_sub_cancel],rfl,rfl⟩,
    ⟨V,by rwa [he,sub_sub_cancel],rfl,rfl⟩,same_jump hj⟩

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
