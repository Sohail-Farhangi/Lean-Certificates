module

public import PCoeff.DefectFloor

/-! # Every nonnegative passage between base points has a finite return word -/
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


theorem Floor.passages {N : ℕ} (ha : a ∈ base x) (hb : b ∈ base x)
    (hr : ∀ i, u ≤ height p z i)
    (ht : 0 ≤ t) (hl : t < N * u) (he : P a t = P b 0) :
    ∃ w : List (Fin k), follows p x w a b ∧ cost (height p z) w = t := by
  induction N generalizing a t with
  | zero => simp only [Nat.cast_zero,zero_mul] at hl; exact (ht.not_gt hl).elim
  | succ N ih =>
    obtain ⟨i,hi⟩ := Z.valid.top_cover ha
    rcases lt_or_ge t (height p z i) with h|h
    · obtain ⟨j,hj⟩ := Z.valid.top_cover hb
      obtain ⟨rfl,rfl⟩ := Z.inject i j a b t hi hj ⟨ht,h⟩ he
      exact ⟨[],rfl,by simp [cost,vector,visits,dotProduct]⟩
    have hf : P (p.iet x a) (t-height p z i) = P b 0 := by
      rw [← Z.first_return hi,show height p z i + (t-height p z i) = t by ring,he]
    rw [Nat.cast_succ] at hl
    obtain ⟨w,hw,hc⟩ := ih (Z.valid.iet_mem Z.widths hi) (sub_nonneg.mpr h)
      (by linarith only [hl,hr i]) hf
    refine ⟨i::w,⟨hi,hw⟩,?_⟩
    rw [show i::w = [i]++w from rfl,cost_add,hc,cost_one]
    ring

end Defect

end PMix.Fixed
