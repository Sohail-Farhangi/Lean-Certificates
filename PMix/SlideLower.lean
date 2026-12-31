module

public import PMix.SlideOccurrence

/-! # A uniform lower bound in every recoded column -/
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


variable {l : List (Arrow (Fin (n+1)))}
    {i : Fin (n+1)} {k : ℕ}

theorem lower (hc : 0 < c) (hl : Walk (reversal n) l (reversal n))
    (hw : Widths l B.w (c • T.w)) (hr : c⁻¹ • T.r = B.r ᵥ* product ℝ l)
    {j : Fin (n+1)} (h : 0 < product ℝ l i j) (ht : T.r j ≤ 1)
    {E : Set C.Points} (he : C.tile i ⊆ E) :
    c * B.r i ≤ D.fraction (unwrap C D c ⁻¹' E) j := by
  obtain ⟨a,ha⟩ := contains_label C D hc hl hw hr h
  have hs : Ico a (a+c*B.r i) ⊆ D.band (unwrap C D c ⁻¹' E) j :=
    ha.trans fun _ hx ↦ ⟨hx.1,he hx.2⟩
  have hf : volume (D.band (unwrap C D c ⁻¹' E) j) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
      (measure_mono (show D.band (unwrap C D c ⁻¹' E) j ⊆ Ico 0 (T.r j) from inter_subset_left))
  have hp := mul_pos hc (B.band.pos.trans_le (B.large i))
  have hu := measureReal_mono hs hf
  rw [measureReal_def,Real.volume_Ico,add_sub_cancel_left,ENNReal.toReal_ofReal hp.le] at hu
  rw [Board.Rows.fraction,le_div_iff₀ (T.band.pos.trans_le (T.large j))]
  exact (mul_le_of_le_one_right hp.le ht).trans hu

end Return
end PMix.Zip
