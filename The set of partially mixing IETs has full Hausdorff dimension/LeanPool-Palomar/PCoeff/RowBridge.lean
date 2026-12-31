module

public import PCoeff.RowShiftHigh
public import PCoeff.RowShiftLow
public import PCoeff.RowObstruction

/-! # The reflected bridge obstruction without any separation assumption -/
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


theorem obstruction (hk : 4 ≤ k) (hp : Standard p) (hx : ∀ i, 0 < x i)
    (hr : p.bottom = p.top.reverse)
    (hi : PMix.Window.Independent x) (hz : ∀ i, 0 < Suspend.height p z i)
    (ha : a ∈ base x) (ha' : a-d ∈ base x) (hd : 0 < d)
    (hu : follows p x U a b) (hv : follows p x V (a-d) (b-d))
    (hm : 0 < U.length) (hn : 0 < V.length)
    (hj : Suspend.height p (vector V - vector U) = 0)
    (hs : a-d < position p.top x i) (ht : position p.top x i ≤ a)
    (he : |(V.length:ℝ)-U.length|=1) :
    skewSum p V - skewSum p U ≠ 1 := by
  obtain ⟨t,h₀,hU,h₁,h₂,h₃⟩ := shift_high hp.1 hx hi hz rfl ha hu hm
  obtain ⟨u,h₄,h₅,hV,h₆,h₇⟩ := shift_low hp.1 hx hi hz rfl ha' hv hn hs hd (a+t) U.length
  let P : Span := ⟨a-d+u,a+t,by linarith only [h₀,h₄]⟩
  let Q : Span := ⟨b-d+u,b+t,by linarith only [h₀,h₄]⟩
  have hh : Placed p x P Q U.length V.length (∑ i, x i) := ⟨h₁,h₆,h₇,h₂,h₃⟩
  exact hh.obstruction hk hp hx hr (no_null hp.1 hi hz) rfl hU hV hj
    (by dsimp only [P,Q]; ring) h₅ (ht.trans (le_add_of_nonneg_right h₀.le)) he

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
