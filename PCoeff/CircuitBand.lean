module

public import PCoeff.TideRows

/-! # The band meeting an original head on two successive turns -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Circuit
open Prism Tide Harbor Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}


def overlap (q : Rows (Fin k)) (y : Fin k → ℝ) (i : Fin k) (d : ℝ) :=
  Ico (position q.top y i + max 0 (-q.jump y i))
    (position q.top y i + min (y i) d - max 0 (q.jump y i))

theorem volume_overlap (q : Rows (Fin k)) (y : Fin k → ℝ) (i : Fin k) (d : ℝ) :
    min (y i) d - |q.jump y i| ≤ volume.real (overlap q y i d) := by
  rw [overlap,Real.volume_real_Ico]
  apply le_max_of_le_left
  rcases le_total 0 (q.jump y i) with h|h
  · rw [abs_of_nonneg h,max_eq_left (neg_nonpos.mpr h),max_eq_right h]
    linarith
  rw [abs_of_nonpos h,max_eq_right (neg_nonneg.mpr h),max_eq_left h]
  linarith

theorem both (ha : a ∈ overlap q y i d) :
    a ∈ frontPart q.top y i d ∧ a + q.jump y i ∈ frontPart q.top y i d := by
  have hl := ha.1
  have hh := ha.2
  unfold frontPart piece
  simp only [mem_inter_iff,mem_Ico,mem_Iio]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,⟨⟨?_,?_⟩,?_⟩⟩ <;>
    linarith only [hl,hh,le_max_left (0:ℝ) (-q.jump y i),le_max_right (0:ℝ) (-q.jump y i),
      le_max_left (0:ℝ) (q.jump y i),le_max_right (0:ℝ) (q.jump y i),
      min_le_left (y i) d,min_le_right (y i) d]

end Circuit
end RankBand
end PMix.Fixed
