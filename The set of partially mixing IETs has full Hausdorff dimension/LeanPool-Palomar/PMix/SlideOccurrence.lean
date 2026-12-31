module

public import PMix.SlideFloor
public import PMix.SlideFraction
public import PMix.Subfloor

/-! # A complete copy of a letter fits inside the rescaled roof -/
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

theorem before_end {α : Type*} (v : List α)
    {r : α → ℝ} (hr : ∀ j, 0 < r j) (hk : k < v.length) :
    spanLen (v.take k) r + r v[k] ≤ spanLen v r := by
  have hh := add_le_add_right (spanLen_nonneg (v.drop (k+1)) hr) (spanLen (v.take (k+1)) r)
  rw [add_zero,← spanLen_append,List.take_append_drop,List.take_succ_eq_append_getElem hk,
    spanLen_append] at hh
  simpa [spanLen] using hh

theorem contains_label (hc : 0 < c) (hl : Walk (reversal n) l (reversal n))
    (hw : Widths l B.w (c • T.w)) (hr : c⁻¹ • T.r = B.r ᵥ* product ℝ l)
    {j : Fin (n+1)} (h : 0 < product ℝ l i j) :
    ∃ a, Ico a (a+c*B.r i) ⊆ D.band (unwrap C D c ⁻¹' C.tile i) j := by
  obtain ⟨k,hk,hi⟩ := List.mem_iff_getElem.mp (occurrence h)
  let b := spanLen ((itinerary l j).take k) B.r
  have hp (u) := B.band.pos.trans_le (B.large u)
  have hb : 0 ≤ b := spanLen_nonneg _ hp
  have he := before_end _ hp hk
  rw [hi,word_height,← hr,Pi.smul_apply,smul_eq_mul,le_inv_mul_iff₀ hc,mul_add] at he
  refine ⟨c*b,fun y hy ↦ ?_⟩
  have ht : y ∈ Ico 0 (T.r j) := ⟨(mul_nonneg hc.le hb).trans hy.1,hy.2.trans_le he⟩
  refine ⟨ht,?_⟩
  have hu := D.leftMark_at ht
  exact (floor_read C D hc hl hw _ hu.1 hk (by
    rw [hu.2,hi,mem_Ico,sub_nonneg,le_inv_mul_iff₀ hc,sub_lt_iff_lt_add,inv_mul_lt_iff₀ hc,
      add_comm (B.r i),mul_add]
    exact hy)).1.trans hi

end Return
end PMix.Zip
