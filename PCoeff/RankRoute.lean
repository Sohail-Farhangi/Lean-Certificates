module

public import PCoeff.RankBoard

/-! # Tracing displacements on the finite model -/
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

open Prism.Hinge.Rank
variable {P Q : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}

variable {δ : Fin n → ℝ} {G : Fin n → Set ℝ} {B L : ℝ}

variable {D : Board p x f n d} {A : Set ℝ}


def Board.sectionAt (D : Board p x f n d) (A : Set ℝ) (j : Fin n) :=
  A ∩ {a | rank (p.iet x) n a a = D.record j}

def Board.fibre (D : Board p x f n d) (A : Set ℝ) (j : Fin n) :=
  (fun t ↦ t+D.basePt j) ⁻¹' D.sectionAt A j

theorem Board.trace (D : Board p x f n d) (j : Fin n) (t : ℝ) :
    Trace p x f (fun l ↦ t-cost D.perm D.drop j l + D.basePt (D.perm^[l] j))
      (fun l ↦ D.record (D.perm^[l] j)) := by
  intro l
  obtain ⟨i,hi,h₁,h₂⟩ := D.step (D.perm^[l] j)
  simp only [Function.iterate_succ_apply',cost_succ]
  refine ⟨i,hi,h₁,?_⟩
  linarith only [h₂]

end RankBand

end PMix.Fixed
