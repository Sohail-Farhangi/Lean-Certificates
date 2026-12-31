module

public import PCoeff.RowFit
public import PCoeff.RowOffset

/-! # The exceptional value cannot occur for a separated pair -/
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


theorem Placed.obstruction (h : Placed p x P Q U.length V.length L)
    (hk : 4 ≤ k) (hp : Standard p) (hx : ∀ i, 0 < x i)
    (hr : p.bottom = p.top.reverse) (h₀ : ¬ Ahead p x 0)
    (hL : L = ∑ i, x i) (hu : follows p x U P.hi Q.hi) (hv : follows p x V P.lo Q.lo)
    (hj : Suspend.height p (vector V - vector U) = 0)
    (he : P.hi-Q.hi = P.lo-Q.lo) (hs : P.lo < position p.top x i)
    (ht : position p.top x i ≤ P.hi) (hn : |(V.length:ℝ)-U.length|=1) :
    skewSum p V - skewSum p U ≠ 1 := by
  intro heq
  have hl := h.link hp hx hL hu hv hj he hs ht
  obtain ⟨c,hc⟩ := h.offset hl hu hv hj hn heq
  obtain ⟨A,B,hab⟩ := h.split hc
  obtain ⟨R,hR⟩ := hab.fit hl hx hr hL h.avoid h.center
  have hP : frame P L := ⟨h.low.first_room.1.le,h.high.first_room.2.le⟩
  have hQ : frame Q L := ⟨h.low.last_room.1.le,h.high.last_room.2.le⟩
  exact heq.not_gt (hR.obstruction hk hp.1 hr hL h₀ hP hQ hu hv hj hc.gap)

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
