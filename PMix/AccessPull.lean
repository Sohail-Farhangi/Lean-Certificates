module

public import PMix.AccessHits

/-! # Transporting discrepancy mass and vertical lengths at once -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}


variable {J : Subfield ℝ} {f : J} {T : Board f n} {c : ℝ}

open MeasureTheory
namespace Return
variable (C : B.Rows) (D : T.Rows)



variable (F : Return B T c)
include F

theorem fault_pull (E : Set C.Points) (t : ℝ) :
    unwrap C D c ⁻¹' C.fault E (c⁻¹*t) = D.fault (unwrap C D c ⁻¹' E) t := by
  ext p
  simp only [Board.Rows.fault,mem_preimage,mem_ofPred_eq,F.vertical]

theorem hit_pull (E : Set C.Points) (L : ℝ) (p : D.Points) :
    D.segmentHits p (unwrap C D c ⁻¹' E) L =
      (c⁻¹ * ·) ⁻¹' C.segmentHits (unwrap C D c p) E (c⁻¹ * L) := by
  ext t
  simp only [Board.Rows.segmentHits,mem_preimage,mem_ofPred_eq,F.vertical,mem_Ico,
    mul_nonneg_iff_of_pos_left (inv_pos.mpr F.pos),mul_lt_mul_iff_right₀ (inv_pos.mpr F.pos)]

theorem fault_mass [Countable K] (E : Set C.Points) (hm : MeasurableSet E) (t : ℝ) :
    D.area.real (D.fault (unwrap C D c ⁻¹' E) t) = C.area.real (C.fault E (c⁻¹*t)) := by
  rw [← F.fault_pull]
  exact (F.preserve C D).measureReal_preimage (C.mfault hm _).nullMeasurableSet

theorem hit_mass (E : Set C.Points) (L : ℝ) (p : D.Points) (t : ℝ) :
    volume.real (D.segmentHits p (D.fault (unwrap C D c ⁻¹' E) t) L) =
      c * volume.real (C.segmentHits (unwrap C D c p) (C.fault E (c⁻¹*t)) (c⁻¹*L)) := by
  rw [← F.fault_pull,F.hit_pull,measureReal_def,Real.volume_preimage_mul_left
    (inv_pos.mpr F.pos).ne',inv_inv,abs_of_pos F.pos,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal F.pos.le]
  rfl

end Return
end PMix.Zip
