module

public import PMix.AccessBase

/-! # Crossing a full earlier rectangle during a single visit -/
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

theorem enter_old (F : Return B T c)
    (hl : Walk (reversal n) l (reversal n)) (hw : Widths l B.w (c • T.w))
    (hr : c⁻¹ • T.r = B.r ᵥ* product ℝ l) (p : D.Points) (hp : D.ht p = 0)
    (h : 0 < product ℝ l i (D.label p)) :
    ∃ b ∈ Ico 0 (T.r (D.label p)), C.label (unwrap C D c (D.V.move b p)) = i ∧
      C.ht (unwrap C D c (D.V.move b p)) = 0 := by
  let j := D.label p
  obtain ⟨k,hk,hi⟩ := List.mem_iff_getElem.mp (occurrence h)
  let b := spanLen ((itinerary l j).take k) B.r
  have ha (u) := B.band.pos.trans_le (B.large u)
  have hb : 0 ≤ b := spanLen_nonneg _ ha
  have he := before_end _ ha hk
  have hb' : b < spanLen (itinerary l j) B.r :=
    lt_of_lt_of_le (lt_add_of_pos_right b (ha _)) he
  rw [word_height,← hr,Pi.smul_apply,smul_eq_mul,lt_inv_mul_iff₀ F.pos] at hb'
  have hm : c*b ∈ Ico 0 (T.r j) := ⟨mul_nonneg F.pos.le hb,hb'⟩
  obtain ⟨hu,hv⟩ := D.rise p (c*b) (by rw [hp,zero_add]; exact hm)
  rw [hp,zero_add] at hv
  have hzero : c⁻¹*D.ht (D.V.move (c*b) p) -
      spanLen ((itinerary l (D.label p)).take k) B.r = 0 := by
    rw [hv,inv_mul_cancel_left₀ F.pos.ne']
    exact sub_self b
  obtain ⟨hs,ht⟩ := floor_read C D F.pos hl hw _ hu hk (by
    rw [hzero]; exact ⟨le_rfl,ha _⟩)
  exact ⟨c*b,hm,hs.trans hi,(congrArg Prod.snd ht).trans hzero⟩

end Return
end PMix.Zip
