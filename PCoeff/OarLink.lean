module

public import PCoeff.AxisDivided
public import PCoeff.AxisSlopes

/-! # Orbit arcs crossing an initial cut -/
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

variable {P Q : Span}


structure Link (p : Rows (Fin k)) (x : Fin k → ℝ) (P Q : Span) (m n : ℕ) : Prop where
  valid : Standard p
  pos : ∀ i, 0 < x i
  hi : P.hi ∈ base x
  lo : P.lo ∈ base x
  hi_inj : Function.Injective (fun i : ℕ ↦ (p.iet x)^[i] P.hi)
  cut : ∃ i, P.lo < position p.top x i ∧ position p.top x i ≤ P.hi
  arcs : ∃ f g, Run p x f m (P.hi-Q.hi) P.hi ∧ Run p x g n (P.hi-Q.hi) P.lo ∧
    p.jump g = p.jump f
  equal : P.hi-Q.hi = P.lo-Q.lo

theorem Link.endpoints (h : Link p x P Q m n) :
    (p.iet x)^[m] P.hi = Q.hi ∧ (p.iet x)^[n] P.lo = Q.lo := by
  obtain ⟨_,_,h₁,h₂,_⟩ := h.arcs
  exact ⟨h₁.endpt.trans (sub_sub_cancel ..),h₂.endpt.trans (by rw [h.equal,sub_sub_cancel])⟩

theorem Link.step (h : Link p x P Q m n) (hy : y ∈ base x) :
    delta (p.iet x) n m P.lo P.hi (p.iet x y) +
        band Q.hi (Q.hi-Q.lo) (p.iet x y) =
      delta (p.iet x) n m P.lo P.hi y + band P.hi (P.hi-P.lo) (p.iet x y) := by
  obtain ⟨f,g,h₁,h₂,hg⟩ := h.arcs
  have he := balance h.valid.1 h.pos hy h₂ h₁ hg
  simp only [band,sub_sub_cancel] at he ⊢
  rw [show P.lo-(P.hi-Q.hi) = Q.lo by rw [h.equal,sub_sub_cancel]] at he
  linarith only [he]

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
