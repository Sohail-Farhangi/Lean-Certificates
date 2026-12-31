module

public import PCoeff.HarborPeriod

/-! # Bounds for the vertical coordinate of a short passage -/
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


theorem vertical (hp : p.Valid) (hz : z ∈ cone p) (ht : total p z = 1)
    (i j : Fin k) (U : List (Fin k)) :
    -(U.length:ℝ)-2 ≤ z ⬝ᵥ period p i j U ∧ z ⬝ᵥ period p i j U ≤ 0 := by
  have h₀ : z ⬝ᵥ period p i j U =
      -dn p z i - Suspend.up p z j - (Suspend.height p z ⬝ᵥ vector U) := by
    rw [period_eq hp,dn,Suspend.up,height_jump,neg_dotProduct]
    ring
  have h₁ : 0 ≤ Suspend.height p z ⬝ᵥ vector U :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (height_nn hz _) (Prism.Hinge.counts_nn U l)
  have h₂ : Suspend.height p z ⬝ᵥ vector U ≤ U.length := by
    rw [← Prism.Hinge.Ink.total]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    exact mul_le_of_le_one_left (Prism.Hinge.counts_nn U l) ((height_le hz l).trans_eq ht)
  rw [h₀]
  constructor
  · linarith only [ht,(up_le hz j).trans (height_le hz j),
      (dn_le hz i).trans (height_le hz i),h₂]
  linarith only [hz.1 j,hz.2 i,h₁]

end Harbor
end RankBand
end PMix.Fixed
