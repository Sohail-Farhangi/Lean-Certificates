module

public import PCoeff.BackWitness
public import PCoeff.TideReport

/-! # The two legs at the right corner of the losing column -/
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


def corner (p : Rows (Fin k)) (z : Fin k → ℝ) (i : Fin k) :=
  Suspend.up p z i + z i

theorem losing (he : Step p e q) (hp : p.Valid) (z : Fin k → ℝ) :
    let t := e.matrix ℝ *ᵥ z
    let i := if e.side = Side.top then e.loser else e.winner
    let j := if e.side = Side.top then e.winner else e.loser
    corner q z e.loser = corner p t i ∧
      corner q z e.loser = height p t i + corner p t j ∧
      height q z e.loser = height p t i + height p t j := by
  have hh := signed he hp z
  have ht := hh.win_tail
  have hl := hh.lose_tail
  have hm := hh.moved
  have hb := hh.win e.loser
  have hr := height_step hh
  simp only [hr,Pairs.apply_row,Pairs.move,↓reduceIte]
  have hw := e.mul_winner z
  have hv := e.mul_other z he.1.symm
  cases hs : e.side <;>
    simp only [hs,Rows.winning,Rows.losing] at ht hl hm hb <;>
    simp [corner,height_eq,Suspend.up,dn,↓reduceIte] <;>
    constructor
  all_goals try constructor
  all_goals linarith only [ht,hl,hm,hb,hw,hv]

end Back

end Tide
end RankBand
end PMix.Fixed
