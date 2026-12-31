module

public import PCoeff.DefectCell

/-! # Uniform frame constants from a lower bound on side lengths -/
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

variable {Z : Floor W p x z d P} {hm : Measurable (Function.uncurry P)}
  {T : ℝ} (h : Calibrated Z hm T)


omit [IsFiniteMeasure μ] [MeasurableEq X]

theorem Calibrated.dominated (h : Calibrated Z hm T) (hK : T ≤ K) (i : Fin k) :
    (cell Z hm i).Lower K := by
  intro E he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hK measureReal_nonneg)
  rw [h _ he]
  exact Finset.single_le_sum (f:=fun j ↦ volume.real ((cell Z hm j).pull E)) (fun j _ ↦ measureReal_nonneg) (Finset.mem_univ i)

def Calibrated.frame (h : Calibrated Z hm T) (hd : 0 < d)
    (hx : ∀ i, d ≤ x i) (hr : ∀ i, d ≤ height p z i)
    (hk : 0 ≤ K) (hK : T ≤ K) (hK' : 1 ≤ K*T) (hM : K*k ≤ M)
    (hM' : K/d ≤ M) : Frame W M where
  n := k
  box := cell Z hm
  K := K
  pos := hk
  cap := hM
  width i := (div_le_div_of_nonneg_left hk hd (hx i)).trans hM'
  height i := (div_le_div_of_nonneg_left hk hd (hr i)).trans hM'
  lower := h.dominated hK
  upper := by
    intro E he
    rw [← h E he,← mul_assoc]
    exact le_mul_of_one_le_left measureReal_nonneg hK'

end Defect

end PMix.Fixed
