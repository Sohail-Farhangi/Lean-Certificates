module

public import PCoeff.CutRim

/-! # Bounding each transfer coefficient by a single final flag -/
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

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


def Caps (p : Rows (Fin k)) (z : Fin k → ℝ) (K : ℝ) :=
  ∀ i, Suspend.up p z i ≤ K ∧ dn p z i ≤ K

theorem Caps.before (hc : Caps q z K) (h : Cuts p q e τ z) (ht : τ ∈ cone p) :
    Caps p τ K := fun i ↦
  ⟨(flags_inc h ht i).1.trans (hc i).1,(flags_inc h ht i).2.trans (hc i).2⟩

theorem Caps.amount (hc : Caps q z K) (h : Cuts p q e τ z) (ht : τ ∈ cone p) :
    |z e.winner| ≤ K := by
  have hw := h.win_tail
  have hl := h.lose_tail
  have hm := h.moved
  have ha := hc e.loser
  have h₁ := ht.1 e.winner
  have h₂ := ht.2 e.winner
  have h₃ := ht.1 e.loser
  have h₄ := ht.2 e.loser
  simp only [Suspend.up,dn] at ha h₁ h₂ h₃ h₄
  apply abs_le.mpr
  cases hs : e.side <;>
    simp only [hs,Rows.winning,Rows.losing] at hw hl hm <;>
    constructor <;> linarith

end RankBand

end PMix.Fixed
