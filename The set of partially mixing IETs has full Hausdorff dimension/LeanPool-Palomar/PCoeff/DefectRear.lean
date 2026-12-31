module

public import PCoeff.DefectPassages
public import PCoeff.EdgeRetro

/-! # The complementary seam test at the earlier mark -/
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

variable (Z : Floor W p x z d P)

omit [MeasurableEq X] [IsFiniteMeasure μ]
include Z


theorem Floor.separate_back (h : BackBreak p x i j) (hs : Separated p (height p z))
    (hd : 0 < d) (hr : ∀ i, d ≤ height p z i)
    (ha : a ∈ Ioc 0 (x i)) (ha' : a ≤ L p x j) (t : ℝ) :
    P (L p x j-a) (L p z j+t) ≠ P (R p x j-a) (R p z j+t) := by
  intro he
  have h₂ : R p x j-a ∈ base x := by
    apply piece_subset_base Z.valid.2.1 (fun u ↦ (Z.valid.2.2 u).2) Z.widths i
    unfold R
    exact ⟨by linarith only [h.eq,ha.2],by linarith only [h.eq,ha.1]⟩
  have h₁ : L p x j-a ∈ base x := by
    have h' := piece_subset_base Z.valid.1 (fun u ↦ (Z.valid.2.2 u).1) Z.widths j
      (show L p x j ∈ piece p.top x j from ⟨le_rfl,lt_add_of_pos_right _ (Z.widths j)⟩)
    exact ⟨sub_nonneg.mpr ha',(sub_lt_self _ ha.1).trans h'.2⟩
  have ht : P (L p x j-a) (height p z j) = P (R p x j-a) 0 := by
    have he' := congrArg (W.V.move (-(R p z j+t))) he
    rwa [Z.up,Z.up,add_neg_cancel,show L p z j+t + -(R p z j+t) = height p z j by
      rw [height_roof,roof]; ring] at he'
  obtain ⟨N,hN⟩ := exists_nat_gt (height p z j / d)
  obtain ⟨w,hw,hc⟩ := Z.passages h₁ h₂ hr (Z.high j).le ((div_lt_iff₀ hd).mp hN) ht
  exact retro Z.valid Z.widths h hs ha hw hc

end Defect

end PMix.Fixed
