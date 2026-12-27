module
public import Revision.AJTimes
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Bounded measurable cylinder products and their pullbacks to the initial system. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock
open scoped BoundedContinuousFunction ComplexConjugate
namespace Joining

variable {Z : Process}

def read : Word Z → Path Z → ℂ
  | [], _ => 1
  | (p,f) :: w, z => f (z p) * read w z

theorem read_meas (w : Word Z) : Measurable (read w) := by
  induction w with
  | nil => exact measurable_const
  | cons l w ih =>
    obtain ⟨p,f⟩ := l
    exact (f.meas.comp (measurable_pi_apply p)).mul ih

theorem bounded (w : Word Z) : ∃ C : ℝ, 0 < C ∧ ∀ z, ‖read w z‖ ≤ C := by
  induction w with
  | nil => exact ⟨1,zero_lt_one,fun _ => le_of_eq norm_one⟩
  | cons l w ih =>
    obtain ⟨p,f⟩ := l
    obtain ⟨c,hc⟩ := f.bound
    obtain ⟨d,hd,hw⟩ := ih
    have hm : 0 < max 1 c := zero_lt_one.trans_le (le_max_left _ _)
    refine ⟨max 1 c * d,mul_pos hm hd,fun z => ?_⟩
    rw [read,norm_mul]
    exact mul_le_mul ((hc _).trans (le_max_right _ _)) (hw z) (norm_nonneg _) hm.le

theorem read_original (w : Word Z) (n : ℤ) (y : Z.Y) :
    read w (track Z n y) = Word.raw w n y := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨p,f⟩ := l
    rw [read,Word.raw_cons,ih]
    rfl

theorem read_bar (w : Word Z) (z : Path Z) : read (Word.conjW w) z = conj (read w z) := by
  induction w with
  | nil => simp [Word.conjW,read]
  | cons l w ih =>
    obtain ⟨p,f⟩ := l
    change read ((p,f.bar)::(Word.conjW w)) z = _
    rw [read,read,ih,map_mul]; rfl

end Joining

end Katznelson.Lifting.Averaging
end
