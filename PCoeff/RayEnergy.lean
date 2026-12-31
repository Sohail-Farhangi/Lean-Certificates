module

public import PCoeff.BeamEnergy

/-! # An L2 estimate uniform in the sampling mesh -/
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


def ray (P : Law ι) (y : ι → Space d) (Q : Law κ) (t : κ → ℝ) :=
  beam (Q.prod P) (fun ij ↦ y ij.2) (fun ij ↦ t ij.1)

theorem ray_energy (hA : 0 ≤ A) (hR : 0 ≤ R) (hr : 0 < r)
    (hτ : 0 < τ) (hτ' : r ≤ τ) (hτ'' : r ≤ τ*τ)
    (hp : P.Bound y r A) (hq : Q.Spread t τ J) :
    (∫ z, cone R z * ∫ x, (ray P y Q t r (r/256) x z)^2) ≤
      (1+J)*τ*(shellConst d R*A) := by
  unfold ray
  rw [beam_energy hr (by positivity) (by linarith)]
  apply Law.upper
  rintro ⟨i,j⟩
  rw [Q.prod_avg]
  exact off_avg hA hR hr hτ hτ' hτ'' hp hq (y j) (t i)

end Radial

end PMix.Fixed
