module

public import PCoeff.BackBoth
public import PCoeff.BackLosing

/-! # Unchanged right strips and corners -/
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


theorem still (he : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (hi : i ≠ e.winner) (hj : i ≠ e.loser) (z : Fin k → ℝ) (d : ℝ) :
    strip q.top y i d = strip p.top x i d ∧
    corner q z i = corner p (e.matrix ℝ *ᵥ z) i ∧
    height q z i = height p (e.matrix ℝ *ᵥ z) i := by
  have hc := he.cuts hp hw
  have ht : position q.top y i = position p.top x i := by
    cases hs : e.side with
    | top => simpa only [hs,Rows.winning] using hc.win i
    | bottom => simpa only [hs,Rows.losing] using hc.lose i hj
  have hh := signed he hp z
  refine ⟨by rw [strip,strip,piece,piece,ht,hw.2.2.2 _ hi],?_,?_⟩
  · simp [corner,(flag_step hh i).1,hj,e.mul_other z hi]
  rw [height_step hh,Pairs.apply_row,Pairs.move,ite_eq_right hj]

def Report (p q : Rows (Fin k)) (l : List (Arrow (Fin k))) (x y z : Fin k → ℝ)
    (K d : ℝ) :=
  ∀ i, 0 < corner q z i → corner q z i ≤ height q z i →
    ∃ m < (itinerary l i).length, Signal p q x y i d m ∧ corner q z i ≤ ((m:ℝ)+1)*K

end Back

end Tide
end RankBand
end PMix.Fixed
