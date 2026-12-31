module

public import PCoeff.ScoreUnion
public import PCoeff.ScoreScale

/-! # A continuous finite alignment score in the two projective variables -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Clock
open PMix.Rauzy Suspend Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {l v : List (Arrow (Fin k))}
  {x y z : Fin k → ℝ} {i j : Fin k} {a b t : ℝ} {u w : List (Fin k)}

namespace Score
variable {D : Finset (List (Fin k))}


def power (r : Rows (Fin k)) (D : Finset (List (Fin k))) (x z : Fin k → ℝ) :=
  z ⬝ᵥ lengths r D x

theorem power_scale (ht : 0 < t) (r : Rows (Fin k)) (D : Finset (List (Fin k)))
    (x z : Fin k → ℝ) : power r D (t • x) z = t * power r D x z := by
  have he : lengths r D (t • x) = t • lengths r D x := by
    funext i
    simp only [lengths,mass_smul ht,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [power,he,dotProduct_smul]
  rfl

theorem power_cont (r : Rows (Fin k)) (D : Finset (List (Fin k))) :
    Continuous (fun e : (Fin k → ℝ) × (Fin k → ℝ) ↦ power r D e.1 e.2) := by
  unfold power dotProduct lengths
  refine continuous_finsetSum _ fun i _ ↦ Continuous.mul ?_ ?_
  · exact (continuous_apply i).comp continuous_snd
  exact continuous_finsetSum _ fun w _ ↦ (mass_cont r i w).comp continuous_fst

end Score

end Clock

end PMix.Fixed
