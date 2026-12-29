module
public import Covers.Upper

/-! Odd extension across the equator; the two boundary endpoints agree by reversal. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Charts
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Eleven

def wrap (f : ℝ → ℝ → Values) (x y : ℝ) : Values :=
  if 0 ≤ y then f x y else -f (-x) (-y)

theorem Safe.neg {v : Values} (h : Safe v) : Safe (-v) := by
  intro s y hy
  obtain ⟨i,j,hi,hj,hi',hj',e⟩ := h (!s) y hy
  exact ⟨j,i,by cases s <;> cases h₁ : side j <;> simp_all,
    by rw [hi]; cases s <;> decide,hj',hi',neg_lt_neg e⟩

theorem fan :
    ∃ h : ℝ → ℝ → Values, Continuous (uncurry h) ∧
    (∀ x y, h (-x) (-y) = -h x y) ∧
    (∀ x y : ℝ, 0 < |x| + |y| → Safe (h x y)) ∧ Segments h := by
  obtain ⟨f,hf,h₀,hs,A,hA,u⟩ := upper_exists
  have he (x : ℝ) : f (-x) 0 = -f x 0 := by
    rw [h₀,h₀]; funext i; simp [lift]
  refine ⟨wrap f,?_,?_,?_,?_⟩
  · have h₂ : Continuous (fun p : ℝ × ℝ => -f (-p.1) (-p.2)) :=
      (hf.comp (continuous_fst.neg.prodMk continuous_snd.neg)).neg
    exact hf.if_le h₂ continuous_const continuous_snd (fun x h => by
      change f x.1 x.2 = -f (-x.1) (-x.2)
      rw [← h,neg_zero,he,neg_neg])

  · intro x y
    rcases lt_trichotomy y 0 with h|h|h
    · rw [wrap,ite_eq_left (neg_pos.mpr h).le,wrap,ite_eq_right h.not_ge,neg_neg]
    · subst y; simp only [neg_zero,wrap,le_refl,ite_true,he]
    rw [wrap,ite_eq_right (neg_neg_of_pos h).not_ge,neg_neg,neg_neg,wrap,ite_eq_left h.le]
  · intro x y h
    unfold wrap
    split
    · next e => rw [abs_of_nonneg e] at h; exact hs x y e h
    · next e =>
      rw [abs_of_nonpos (le_of_not_ge e)] at h
      exact (hs (-x) (-y) (by linarith) (by rw [abs_neg]; exact h)).neg
  refine ⟨A,hA,fun x y i => ?_⟩
  unfold wrap
  split
  · exact u x y i
  obtain ⟨p,hp,e⟩ := u (-x) (-y) i
  exact ⟨p,hp,by rw [Pi.neg_apply,e]; ring⟩

end Katznelson.Eleven.Charts
end
