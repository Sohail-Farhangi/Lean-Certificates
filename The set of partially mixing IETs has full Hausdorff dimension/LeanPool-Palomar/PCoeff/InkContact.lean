module

public import PCoeff.InkEdges
public import PCoeff.PrismTwist

/-! # A terminal confrontation produces coincident roof functions -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Ink
variable {F' : ℝ → ℝ} {n : ℕ} {y : Fin k → ℝ} {C D E : List (Fin k)}


variable {e : Arrow (Fin k)} {σ : Side}

theorem zero_step (he : v e.loser = 0) : e.matrix ℝ *ᵥ v = v := by
  funext o
  by_cases h : o = e.winner
  · rw [h,Arrow.mul_winner,he,add_zero]
  exact Arrow.mul_other _ _ h

theorem zero_run (σ : Side) (i : Fin k) (he : ∀ o ∈ A, v o = 0) :
    product ℝ (arrows σ i A) *ᵥ v = v := by
  induction A with
  | nil => simp [product,arrows]
  | cons j A ih =>
    change (Arrow.matrix ℝ ⟨σ,i,j⟩ * product ℝ (arrows σ i A)) *ᵥ v = _
    rw [← mulVec_mulVec,ih (fun o ho ↦ he o (List.mem_cons_of_mem _ ho))]
    exact zero_step (he j List.mem_cons_self)

theorem touch (i : Fin k) (hw : w ≠ j) :
    (Arrow.matrix ℝ ⟨σ,i,j⟩) *ᵥ (Pi.single j 1 - Pi.single w 1) = delta [i,j] w := by
  rw [triple,mulVec_sub,Pairs.col,Pairs.col]
  simp [Pairs.move,hw,add_comm]

end Ink

end Hinge

end Prism
end PMix.Fixed
