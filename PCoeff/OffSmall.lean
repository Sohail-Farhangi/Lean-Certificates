module

public import PCoeff.OffLarge

/-! # A uniform scale constant -/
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


def gapConst (d : ℕ) (R : ℝ) :=
  2 * ((256:ℝ)^d+1) * (unit d)⁻¹ * (∫ x : Space d, cone R x) * (2+R)^d

def shellConst (d : ℕ) (R : ℝ) := max (gapConst d R) (4*(2+R)^d)

theorem shell_pos (d : ℕ) (hR : 0 ≤ R) : 0 < shellConst d R :=
  lt_of_lt_of_le (by positivity : 0 < 4*(2+R)^d) (le_max_right _ _)

theorem off_small (hr : 0 < r) (hR : 0 ≤ R)
    (hp : P.Bound y r A) {a : ℝ} (ha : |a| ≤ r) (x : Space d) :
    |P.avg (fun i ↦ paired r (r/256) R a (y i-x))| ≤ gapConst d R * A := by
  have hs : 0 < r/256 := by positivity
  have hsr : r/256 ≤ r := by linarith
  have hh := cone_total d R
  have hu := unit_pos d
  refine (off_cut hr hs hsr hR hp le_rfl ha (by positivity)
    (paired_crude hr hs hsr R a) x).trans_eq ?_
  unfold gapConst
  rw [div_pow,mul_pow]
  field_simp

end Radial

end PMix.Fixed
