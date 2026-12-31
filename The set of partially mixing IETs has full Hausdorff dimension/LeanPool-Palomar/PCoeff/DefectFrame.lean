module

public import PCoeff.DefectArea

/-! # Uniform estimates across a finite collection of flat rectangles -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Sectors
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X]
  {μ : Measure X} [IsFiniteMeasure μ] {s t x y K u : ℝ} {E F G : Set X}

variable (W : Axes μ)


structure Frame (W : Axes μ) (M : ℝ) where
  n : ℕ
  box : Fin n → Box W
  K : ℝ
  pos : 0 ≤ K
  cap : K * n ≤ M
  width : ∀ i, K / (box i).a ≤ M
  height : ∀ i, K / (box i).b ≤ M
  lower : ∀ i, (box i).Lower K
  upper : ∀ E, MeasurableSet E → μ.real E ≤ K * ∑ i, volume.real ((box i).pull E)

variable {W} {M : ℝ}

omit [IsFiniteMeasure μ] in
theorem Frame.crossing (F : Frame W M) (s t x y : ℝ)
    (hs : |s| ≤ M * error W s t) (hy : |y| ≤ M * error W x y) :
    μ.real (miss W s t ∩ miss W x y) ≤ 9*M^3 * error W s t * error W x y := by
  let R := 3*M*error W s t * (3*M*error W x y)
  have hm := (mul_nonneg F.pos (Nat.cast_nonneg _)).trans F.cap
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg (by positivity) measureReal_nonneg)
    (mul_nonneg (by positivity) measureReal_nonneg)
  have hc (i : Fin F.n) :
      volume.real ((F.box i).pull (miss W s t ∩ miss W x y)) ≤ R := by
    have h := (F.box i).overlap (F.lower i) s t x y
    unfold R
    refine h.trans (mul_le_mul ?_ ?_ ?_ ?_)
    · rw [mul_div_right_comm]
      linarith only [hs,mul_le_mul_of_nonneg_right (F.height i) (show 0 ≤ error W s t from measureReal_nonneg)]
    · rw [mul_div_right_comm]
      linarith only [hy,mul_le_mul_of_nonneg_right (F.width i) (show 0 ≤ error W x y from measureReal_nonneg)]
    · have hK := F.pos
      have ha := (F.box i).ha
      exact add_nonneg (by positivity)
        (div_nonneg (mul_nonneg hK measureReal_nonneg) ha.le)
    · exact mul_nonneg (by positivity) measureReal_nonneg
  refine (F.upper _ ((measurable W _ _).inter (measurable W _ _))).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hc i) F.pos).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right F.cap hR).trans_eq (by unfold R; ring)

end Defect

end PMix.Fixed
