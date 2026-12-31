module

public import PCoeff.SlabBall

/-! # Volume in a unit ball of a relative linear sublevel set -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

namespace Band
open Matrix Finset Metric
open scoped Matrix
variable {x y z : Space d} {i j : Fin d} {m n : ℕ} {t : ℝ}


theorem apart (hy : y i ≠ 0) (ht : 0 < t) : Pairwise (fun m n ↦
    Disjoint (moved y i t m) (moved y i t n)) := by
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with h|h
  · exact next hy ht h
  exact (next hy ht h).symm

theorem strip_volume (hy : y i ≠ 0) (ht : 0 < t) :
    volume (strip y i t) ≤ ENNReal.ofReal (8^d*t) := by
  let F := Finset.range (⌊1/t⌋₊+1)
  have hs : (⋃ n ∈ F, moved y i t n) ⊆ closedBall 0 4 :=
    Set.iUnion₂_subset fun n hn _ hx ↦ within_ball ht (mem_range.mp hn) hx
  have hm (n : ℕ) : MeasurableSet (moved y i t n) :=
    (strip_meas y i t).preimage (measurable_id.add_const _)
  have hb := measure_mono (μ:=volume) hs
  rw [measure_biUnion_finset (fun _ _ _ _ h ↦ apart hy ht h) (fun n _ ↦ hm n),
    Real.volume_pi_closedBall _ (by norm_num : (0:ℝ) ≤ 4),Fintype.card_fin] at hb
  simp only [moved,measure_preimage_add_right,sum_const,nsmul_eq_mul] at hb
  have hc : (1:ℝ)/t ≤ F.card := by
    rw [show F.card = ⌊1/t⌋₊+1 by simp [F],Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have h₁ : (1:ℝ≥0∞) ≤ (F.card:ℝ≥0∞) * ENNReal.ofReal t := by
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.one_le_ofReal.mpr ((div_le_iff₀ ht).mp hc)
  refine (le_mul_of_one_le_left' h₁).trans ?_
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right hb bot_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  norm_num

end Band

end Radial

end PMix.Fixed
