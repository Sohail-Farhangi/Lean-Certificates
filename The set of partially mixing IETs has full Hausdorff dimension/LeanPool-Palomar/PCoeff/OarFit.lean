module

public import PCoeff.OarHub
public import PCoeff.OarWall

/-! # A matching certificate excluding the one-step exception -/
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


structure Fit (p : Rows (Fin k)) (x : Fin k → ℝ) (hx : ∀ i, 0 < x i)
    (P Q : Span) (m n : ℕ) (L c : ℝ) (R : Finset Span) : Prop where
  left : P ∉ R
  right : Q ∉ R
  bounds : ∀ A ∈ R, frame A L
  ledger : Ledger (p.iet x) L c P m n R
  clean : ∀ i, Avoid (insert P R) (hub p x i)
  middle : Avoid R (L/2)
  ties : ∀ i, Align (branch p x hx i) (p.jump x i) (insert P R) (insert Q R)

variable {hx : ∀ i, 0 < x i}

theorem Fit.woven (h : Fit p x hx P Q U.length V.length L c R)
    (hp : p.Valid) (hr : p.bottom = p.top.reverse)
    (hl : L = ∑ i, x i) (hu : follows p x U P.hi Q.hi) (hv : follows p x V P.lo Q.lo)
    (hc : 2*c+((V.length:ℝ)-U.length)=1) (hf : frame P L) :
    Woven p x hx L (insert P R) (insert Q R) := by
  have hg : ∀ A ∈ insert P R, frame A L := by
    intro A hA
    rcases Finset.mem_insert.mp hA with rfl|ha
    · exact hf
    exact h.bounds A ha
  refine ⟨hg,?_,h.ties⟩
  intro A hA B hB i
  have he (t) := h.ledger.no_cross (i:=i) (t:=t) hp hx hr hl hu hv hc h.left h.right (hg A hA) hA hB
  exact ⟨he _ (Or.inl rfl),he _ (Or.inr rfl)⟩

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
