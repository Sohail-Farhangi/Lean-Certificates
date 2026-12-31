module

public import PCoeff.PowerDimension
public import PCoeff.ChoiceScale

/-! # Uniform dimension drop for missing any prescribed loop -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Speed
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k N : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {W l : List (Arrow (Fin k))} {x y : Fin k → ℝ} {M D K B m : ℝ}

variable {A J v w : List (Arrow (Fin k))} {ρ : ℝ}

open Radial Radial.Upper Metric
variable {b t : ℝ}

open PMix.SectionMap
open scoped Pointwise


/-- The gap is uniform over all reachable starting vertices. -/
theorem missed_dimension (hk : 2 ≤ k) (H : Arena r N) (hW : Walk r W r) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ambient k ∧ ∀ p, Reach r p →
      dimH (missed p r W) ≤ ENNReal.ofReal (ambient k - δ) := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨D,ρ,hd⟩ := decay_exists H hW
  have hc := stepSize_mem k hd.growth
  have hq : max ρ D⁻¹ ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_max_of_lt_left hd.ratio.1,max_lt hd.ratio.2 (inv_lt_one_of_one_lt₀ hd.growth)⟩
  obtain ⟨δ,hδ,hδ',he⟩ := power_choice hk hc.1 hq.2
  refine ⟨δ,hδ,hδ',fun p hp ↦ power_dimension hk hc hq
    (mul_nonneg (pow_nonneg (stretch_pos k).le k) (cost_pos k).le) hδ' he ?_⟩
  intro n E hE h
  refine (packed_rays (pow_pos hc.1 n) (pow_le_one₀ hc.1.le hc.2.le)
    hE h).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (cost_bound hW hp hd n) (pow_nonneg (stretch_pos _).le _)

end Speed

end PMix.Fixed
