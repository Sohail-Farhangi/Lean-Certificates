module

public import PCoeff.DefectDomination

/-! # Area of a box under the cut on a suspension chart -/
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


omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem Calibrated.charge (h : Calibrated Z hm T) (hK : T ≤ K)
    (j : Fin k) (hx : d ≤ x j) (hz : d ≤ L p z j)
    (ha : a ∈ Ioc 0 d) (hb : b ∈ Ioc 0 d) (E : Set X) (he : MeasurableSet E)
    (hp : ∀ u ∈ Ico 0 a, ∀ y ∈ Ico (-b) 0, P (L p x j+u) (L p z j+y) ∈ E) :
    a*b ≤ K * μ.real E := by
  let I := Ico 0 a ×ˢ Ico (L p z j-b) (L p z j)
  have hi : I ⊆ (cell Z hm j).pull E := by
    rintro ⟨u,y⟩ ⟨hu,hy⟩
    refine ⟨⟨⟨hu.1,hu.2.trans_le (ha.2.trans hx)⟩,?_,?_⟩,?_⟩
    · exact (sub_nonneg.mpr (hb.2.trans hz)).trans hy.1
    · change y < height p z j
      rw [height_roof,roof]
      linarith only [hy.2,Z.below j]
    have ht := hp u hu (y-L p z j) ⟨by linarith only [hy.1],sub_neg.mpr hy.2⟩
    rwa [show L p z j+(y-L p z j) = y by ring] at ht
  have hi' : volume.real I = a*b := by
    unfold I
    rw [Measure.volume_eq_prod,measureReal_prod_prod]
    simp only [measureReal_def,Real.volume_Ico,sub_zero,sub_sub_cancel,
      ENNReal.toReal_ofReal ha.1.le,ENNReal.toReal_ofReal hb.1.le]
  rw [← hi']
  exact (measureReal_mono hi (measure_ne_top_of_subset inter_subset_left
    (cell Z hm j).finite_pane)).trans (h.dominated hK j E he)

end Defect

end PMix.Fixed
