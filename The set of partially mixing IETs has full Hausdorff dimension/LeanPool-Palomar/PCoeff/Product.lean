module

public import PCoeff.Adjacent
public import PCoeff.Separation

/-! # From two-sided volume comparison to minorization -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Rare

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

open Pressure
variable {ι : Type*} {W : Window ι X} {j n : ℕ} {C q δ : ℝ}

variable {G : Gauge ι} {L : ℝ → Window ι X}
namespace Volumes
variable (V : Volumes μ G L) (u : ℝ)


def minor (V : Volumes μ G L) : ℝ := min 1 (V.lo^2/V.hi)
def K (V : Volumes μ G L) : ℝ := max 1 (G.K*V.hi^2/V.lo)

omit [IsProbabilityMeasure μ] in
theorem product {a b c d : ℤ} {U T : Set X}
    (hU : Cylinder (L u).letters a b U) (hT : Cylinder (L u).letters c d T)
    (hg : b < c) :
    V.minor * μ.real U * μ.real T ≤ μ.real (U ∩ T) ∧
    μ.real (U ∩ T) ≤ V.K * μ.real U * μ.real T := by
  let l := min a c
  let m := (c-l).toNat
  have he : l+(m:ℤ) = c := by unfold m l; omega
  obtain ⟨E,hE⟩ := realize (L u) (m := m) hU (show l ≤ a from min_le_left _ _) (by omega)
  obtain ⟨F,hF⟩ := realize (L u) hT le_rfl (right_size c d)
  have h := V.adjacent u E F l
  dsimp only at h
  rw [he,← hE,← hF] at h
  constructor
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _)
      measureReal_nonneg) measureReal_nonneg).trans ?_
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    exact (div_le_iff₀' V.pos').mpr h.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) measureReal_nonneg) measureReal_nonneg)
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact (le_div_iff₀' V.pos).mpr h.2

end Volumes

end Rare
end PMix.Fixed
