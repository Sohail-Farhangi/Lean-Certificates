module

public import PCoeff.EdgeThin

/-! # Charging narrow winners over a full return path -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}



variable {v u : Fin k → ℝ} {s : ℝ}

def Capped (l : List (Arrow (Fin k))) (y z : Fin k → ℝ) (s : ℝ) (u : Fin k → ℝ) :=
  ∀ w, w <:+ l → ∀ i, (product ℝ w *ᵥ y) i < |s| → |(product ℝ w *ᵥ z) i| ≤ u i

theorem priced_change (h : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (hz : e.matrix ℝ *ᵥ z ∈ cone p) (v : Fin k → ℝ) (s : ℝ)
    (hu : y e.winner < |s| → |z e.winner| ≤ u e.winner) :
    |value p x (e.matrix ℝ *ᵥ z) (e.matrix ℝ *ᵥ v) s - value q y z v s| ≤
      u ⬝ᵥ gap s y - u ⬝ᵥ gap s x := by
  rw [dotProduct,dotProduct,← Finset.sum_sub_distrib,Finset.sum_eq_single e.winner]
  · rw [← mul_sub]
    refine (change_bound h hp hw hz v s).trans ?_
    rcases lt_or_ge (y e.winner) |s| with hh|hh
    · exact mul_le_mul_of_nonneg_right (hu hh) (sub_nonneg.mpr (gap_rise hw s))
    have he := le_antisymm (gap_rise hw s) ((gap_zero hh).le.trans (gap_nn _ _ _))
    rw [he,sub_self,mul_zero,mul_zero]
  · intro i _ hi
    simp [gap,hw.2.2.2 i hi]
  simp

end Edge
end PMix.Fixed
