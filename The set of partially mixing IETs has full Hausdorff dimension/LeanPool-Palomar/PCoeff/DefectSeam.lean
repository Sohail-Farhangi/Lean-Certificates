module

public import PCoeff.DefectClash

/-! # A split seam with two distinct continuations -/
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


/-- At a broken seam the left continuations below and above the vertex
are distinct. The height parameter is centered at the vertex. -/
structure Seam (W : Axes μ) (d K : ℝ) where
  put : ℝ → ℝ → X
  left : ℝ → ℝ → X
  right : ℝ → ℝ → X
  sep : ∀ a ∈ Ioc 0 d, ∀ y, left a y ≠ right a y
  along : ∀ u t y, W.V.move t (put u y) = put u (y+t)
  past : ∀ u t y, W.V.move t (left u y) = left u (y+t)
  below : ∀ a ∈ Ioc 0 d, ∀ u ∈ Ico 0 a, ∀ y ∈ Ico (-d) 0,
    W.H.move (-a) (put u y) = left (a-u) y
  above : ∀ a ∈ Ioc 0 d, ∀ u ∈ Ico 0 a, ∀ y ∈ Ico 0 d,
    W.H.move (-a) (put u y) = right (a-u) y
  area : ∀ a ∈ Ioc 0 d, ∀ b ∈ Ioc 0 d, ∀ E : Set X, MeasurableSet E →
    (∀ u ∈ Ico 0 a, ∀ y ∈ Ico (-b) 0, put u y ∈ E) → a * b ≤ K * μ.real E

variable {W} {d a b : ℝ}

omit [IsFiniteMeasure μ] in
theorem Seam.dispute (S : Seam W d K) (ha : a ∈ Ioc 0 d) (hb : b ∈ Ioc 0 d) :
    a * b ≤ K * μ.real (clash W (-a) b) := by
  apply S.area a ha b hb _ (clash_meas W _ _)
  intro u hu y hy
  change W.V.move b (W.H.move (-a) (S.put u y)) ≠ W.H.move (-a) (W.V.move b (S.put u y))
  have h₁ : y ∈ Ico (-d) 0 := ⟨(neg_le_neg hb.2).trans hy.1,hy.2⟩
  have h₂ : y+b ∈ Ico 0 d := ⟨by linarith only [hy.1],by linarith only [hy.2,hb.2]⟩
  rw [S.below a ha u hu y h₁,S.past,S.along,S.above a ha u hu _ h₂]
  exact S.sep _ ⟨sub_pos.mpr hu.2,(sub_le_self _ hu.1).trans ha.2⟩ _

end Defect

end PMix.Fixed
