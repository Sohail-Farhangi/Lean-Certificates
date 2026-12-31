module

public import PCoeff.HarborPaired

/-! # Integral periods of short passages -/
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


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

open Prism.Hinge.Strand
variable {A G B : Set ℝ}

open PMix.Window PMix.Fixed.Absolute.Frame
variable {w o : Fin k} {L R : List (Fin k)}


def prior (L : List (Fin k)) (i : Fin k) := L.takeWhile (fun j ↦ i != j)

theorem prior_eq (L : List (Fin k)) (x : Fin k → ℝ) (i : Fin k) :
    position L x i = spanLen (prior L i) x := by
  induction L with
  | nil => simp [position,prior,spanLen]
  | cons j L ih =>
    by_cases he : i = j
    · simp [he,position,prior,spanLen]
    rw [position,ite_eq_right he,ih]
    simp [prior,he,spanLen]

def period (p : Rows (Fin k)) (i j : Fin k) (U : List (Fin k)) :=
  vector (prior p.bottom i) - vector (prior p.top j) + height p (vector U)

theorem period_grid (p : Rows (Fin k)) (i j : Fin k) (U : List (Fin k)) :
    Grid (period p i j U) := by
  have hg := (vector_grid (prior p.bottom i)).sub (vector_grid (prior p.top j))
  have he := (grid_zero k).sub (grid_height p (vector_grid U))
  simpa only [period,zero_sub,sub_neg_eq_add] using hg.sub he

theorem period_eq (hp : p.Valid) (i j : Fin k) (U : List (Fin k)) (x : Fin k → ℝ) :
    x ⬝ᵥ period p i j U =
      position p.bottom x i - position p.top x j + (p.jump x ⬝ᵥ vector U) := by
  rw [period,dotProduct_add,dotProduct_sub,← Defect.Riding.span_vector,
    ← Defect.Riding.span_vector,← prior_eq,← prior_eq,Arc.dual hp,dotProduct_comm x (Suspend.height p (vector U))]

end Harbor
end RankBand
end PMix.Fixed
