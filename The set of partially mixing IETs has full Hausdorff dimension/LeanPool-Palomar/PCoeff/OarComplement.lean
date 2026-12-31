module

public import PCoeff.OarOffset

/-! # Complementary ranks at reflected branch endpoints -/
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


theorem complementary (hp : p.Valid) (hx : ∀ i, 0 < x i) (hr : p.bottom = p.top.reverse)
    (hl : L = ∑ i, x i) (hf : follows p x U a b) (i : Fin k)
    (he : t = position p.top x i ∨ t = position p.top x i + x i) :
    rank (p.iet x) U.length a t +
      rank (p.iet x) U.length (p.iet x a) (L-t) = U.length := by
  have h (y : Fin k → ℝ) := Reflected.flip hp.1 (hp.2.2 i).1 y
  simp only [← hr,spanLen_full hp.1 (fun j ↦ (hp.2.2 j).1)] at h
  have h₁ := h (vector U)
  rw [Prism.Hinge.Ink.total] at h₁
  have h₂ := h x
  obtain ⟨ha,hb⟩ := chart_left hp hx hf i
  obtain ⟨hc,hd⟩ := chart_right hp hx hf i
  rcases he with rfl|rfl
  · rw [show L-position p.top x i = position p.bottom x i+x i by linarith only [hl,h₂],ha,hd]
    linarith only [h₁]
  rw [show L-(position p.top x i+x i) = position p.bottom x i by linarith only [hl,h₂],hc,hb]
  exact h₁

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
