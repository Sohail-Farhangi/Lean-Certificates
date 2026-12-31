module

public import PCoeff.BackWitness
public import PCoeff.TideReport

/-! # A right strip follows both old right strips in order -/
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


theorem both (he : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (ha : a ∈ strip q.top y e.loser d) :
    let i := if e.side = Side.top then e.loser else e.winner
    let j := if e.side = Side.top then e.winner else e.loser
    a ∈ strip p.top x i d ∧ p.iet x a ∈ strip p.top x j d := by
  have h := he.cuts hp hw
  have ht := h.win_tail
  have hl := h.lose_tail
  have hm := h.moved
  have hb := h.win e.loser
  have hv := hw.2.2.2 _ he.1.symm
  have hy := (he.width_iff.mp hw).1 e.winner
  have hw' := hw.2.2.1
  simp only [strip,piece,mem_inter_iff,mem_Ico,mem_Ici] at ha
  rcases ha with ⟨⟨h₀,h₁⟩,h₂⟩
  have hf (i j : Fin k) (h₃ : a ∈ strip p.top x i d)
      (h₄ : a+p.jump x i ∈ strip p.top x j d) :
      a ∈ strip p.top x i d ∧ p.iet x a ∈ strip p.top x j d :=
    ⟨h₃,by rw [hp.iet_apply hw.1 h₃.1]; exact h₄⟩
  cases hs : e.side <;>
    simp only [hs,Rows.winning,Rows.losing] at ht hl hm hb <;>
    apply hf <;>
    simp [strip,piece,Rows.jump] <;>
    refine ⟨⟨?_,?_⟩,?_⟩ <;>
    linarith only [ht,hl,hm,hb,hw',hv,hy,h₀,h₁,h₂]

end Back

end Tide
end RankBand
end PMix.Fixed
