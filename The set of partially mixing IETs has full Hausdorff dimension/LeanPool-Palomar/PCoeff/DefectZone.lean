module

public import PCoeff.EdgeShare
public import PCoeff.DefectCell

/-! # Areas of cells restricted to a horizontal endpoint test -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}


def zone (G : Set ℝ) (r w a b : ℝ) :=
  ((fun u ↦ u+r) ⁻¹' (G ∩ Ico r (r+w))) ×ˢ Ico a b

theorem zone_mem {G : Set ℝ} {r w : ℝ}
    (hu : u ∈ Ico 0 w) (hy : y ∈ Ico a b) (hg : r+u ∈ G) :
    (u,y) ∈ zone G r w a b := by
  refine ⟨⟨?_,?_,?_⟩,hy⟩
  · change u+r ∈ G
    rwa [add_comm]
  · linarith only [hu.1]
  linarith only [hu.2]

theorem zone_finite (G : Set ℝ) (r w a b : ℝ) : volume (zone G r w a b) ≠ ⊤ := by
  rw [zone,Measure.volume_eq_prod,Measure.prod_prod,measure_preimage_add_right]
  exact ENNReal.mul_ne_top (measure_ne_top_of_subset inter_subset_right (by simp)) (by simp)

theorem zone_vol (G : Set ℝ) (r w : ℝ) (hab : a ≤ b) :
    volume.real (zone G r w a b) = (b-a) * share G (Ico r (r+w)) := by
  rw [zone,Measure.volume_eq_prod,measureReal_prod_prod,share,mul_comm,
    measureReal_def,measureReal_def,measure_preimage_add_right]
  simp only [measureReal_def,Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

end Defect

end PMix.Fixed
