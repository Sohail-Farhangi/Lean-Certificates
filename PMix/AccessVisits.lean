module

public import PMix.AccessFloor

/-! # A positive return gives a uniform bound for visits -/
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

include D in
theorem visits (F : Return B T c)
    (hl : Walk (reversal n) l (reversal n)) (hw : Widths l B.w (c • T.w))
    (hr : c⁻¹ • T.r = B.r ᵥ* product ℝ l) (hh : ∀ i j, 0 < product ℝ l i j)
    (hb : ∀ j, T.r j ≤ 1) {b : ℝ} (hc : c⁻¹ ≤ b) : C.Visits (2*b) := by
  intro p i
  obtain ⟨q,rfl⟩ := F.onto C D p
  obtain ⟨s,hs,hs'⟩ := D.next_base q hb
  obtain ⟨t,ht,ht'⟩ := F.enter_old C D hl hw hr _ hs' (hh i _)
  refine ⟨c⁻¹*(s+t),⟨mul_nonneg (inv_pos.mpr F.pos).le (add_nonneg hs.1 ht.1),?_⟩,?_⟩
  · rw [mul_comm]
    exact mul_le_mul (by linarith [hs.2,ht.2.trans_le (hb _)]) hc
      (inv_pos.mpr F.pos).le (by norm_num)
  rw [← F.vertical,D.V.add]
  exact ht'

end Return
end PMix.Zip
