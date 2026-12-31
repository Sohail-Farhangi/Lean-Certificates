module

public import PCoeff.BackOver
public import PCoeff.BackLosing

/-! # A new outside corner cannot be a proper contact -/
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


namespace Tide
open Prism

open Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}

namespace Back


def inside (p : Rows (Fin k)) (z : Fin k → ℝ) (i : Fin k) :=
  0 < corner p z i ∧ corner p z i ≤ height p z i

theorem outside (he : Step p e q) (hp : p.Valid)
    (hz : e.matrix ℝ *ᵥ z ∈ interior (cone p)) :
    ¬ inside q z e.winner := by
  rintro ⟨hl,hh⟩
  have hc := signed he hp z
  have hv := hc.win e.winner
  have ht := hc.win_tail
  have ho := hc.lose_tail
  cases hs : e.side with
  | top =>
    have hn := (interior_subset hz).2 e.loser
    simp only [hs,Rows.winning,Rows.losing] at hv ht ho
    simp only [corner,Suspend.up,dn] at hl hn
    linarith only [hv,ht,ho,hl,hn]
  | bottom =>
    have hn := over he hp hz hs
    simp only [hs,Rows.winning] at hv ht
    simp only [corner,height_eq,Suspend.up,dn] at hh
    linarith only [hv,ht,hh,hn]

end Back

end Tide
end RankBand
end PMix.Fixed
