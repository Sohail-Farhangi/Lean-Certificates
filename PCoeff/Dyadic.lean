module

public import PCoeff.Scales
public import PCoeff.TraceIntegral

/-! # A square-summable energy bound at every dyadic step -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {P : Law ι} {Q : Law κ} {y : ι → Space d} {t : κ → ℝ} {r s R A J τ : ℝ}


variable {γ : Type*} [Fintype γ] {T : Law γ} {v : γ → Space d} {B : ℝ}

def shot (P : Law ι) (y : ι → Space d) (Q : Law κ) (t : κ → ℝ)
    (n : ℕ) (x z : Space d) :=
  blur (Q.prod P) (fun ij ↦ y ij.2) (fun ij ↦ t ij.1) (rad n) x z

def stepCost (d : ℕ) (R A B J : ℝ) := traceConst d * B * ((1+J)*(shellConst d R*A))

theorem dyadic (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (n : ℕ) (hp : P.Bound y (rad n) ((2:ℝ)^n*A)) (hq : Q.Spread t (gapSize n) J)
    (ht : T.Bound v (rad n) ((2:ℝ)^n*B)) :
    (∫ z, cone R z*T.avg (fun i ↦
      (shot P y Q t (n+1) (v i) z - shot P y Q t n (v i) z)^2)) ≤
      stepCost d R A B J * mesh n ^ 2 := by
  unfold shot
  rw [rad_next]
  refine (trace_integral (rad_pos n) ht _ _ _ R).trans ?_
  have he := ray_energy (by positivity) hR (rad_pos n) (gap_pos n) (rad_le n)
    (rad_gap n).le hp hq
  refine (mul_le_mul_of_nonneg_left he (mul_nonneg (trace_pos d).le (by positivity))).trans_eq ?_
  unfold stepCost gapSize mesh
  field_simp

end Radial

end PMix.Fixed
