module
public import IET.ChartAccelerate
public import IET.LocalCompact

/-! # Uniform acceleration of minimal charts, with original-clock roof formula -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Chart
noncomputable section
open scoped Classical
open Compress
variable {T : ℝ → ℝ} {ι : Type} [Fintype ι]
    {L P : Layout ι} {C : Base} {r : ι → ℝ}

theorem uniform_acceleration (ht : IntervalModel 0 1 uniform T)
    {f : Lp ℂ 2 uniform} (hl : Live ht.preserves f) (ι : Type) [Fintype ι]
    (m : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ (L : Layout ι) (r : ι → ℝ), Minimal T L r →
      (∑ i, L.w i * r i) = m → (∀ i, c ≤ r i) → ∀ i,
      ∃ (P : Layout ι) (C : Base) (I : Induction L P C) (n : ℕ),
        Moves I n ∧ n ≤ N ∧ C.u = L.x i ∧ C.a = L.w i := by
  obtain ⟨d,hd,hw⟩ := uniform_width T ι m hc
  obtain ⟨δ,hδ,hδ'⟩ := uniform_width T ι m (mul_pos hd hc)
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(δ*d))
  refine ⟨N,?_⟩
  intro L r hm hv hr i
  have hi := hw L r hm hv hr i
  refine accelerate_aux hm ht hl i hδ ?_ N ?_
  · intro P C I n hI he
    refine hδ' P (I.roof r) (I.minimal hm rfl) ((hI.balanced.volume r).trans hv) ?_
    exact fun j => (mul_le_mul_of_nonneg_right (hi.trans he.size) hc.le).trans (I.lower hc hr j)
  · exact ((div_lt_iff₀ (mul_pos hδ hd)).mp hN).trans_le
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hδ.le) (Nat.cast_nonneg _))

theorem Induction.starts (I : Induction L P C) {i : ι} (hu : C.u = L.x i)
    (ha : C.a = L.w i) (j : ι) : ∃ w, I.word j = i::w := by
  obtain ⟨k,w,he,h₁,h₂⟩ := I.first_letter j
  have hd := P.domain j
  have h₃ := mul_nonneg C.pos.le hd.1
  have h₄ := mul_le_mul_of_nonneg_left hd.2 C.pos.le
  have hp := mul_pos C.pos (P.pos j)
  unfold Base.coord at h₁ h₂
  by_cases h : k = i
  · exact ⟨w,by rwa [← h]⟩
  rcases Layout.separate (L := L) h with h|h <;> exfalso <;> linarith

theorem Induction.target_lower (I : Induction L P C) (hr : ∀ i, 0 < r i)
    {i : ι} (hu : C.u = L.x i) (ha : C.a = L.w i) (j : ι) :
    L.w i * r i ≤ I.roof r j := by
  obtain ⟨w,he⟩ := I.starts hu ha j
  have hw (w : List ι) : 0 ≤ cost r w := by
    induction w with
    | nil => simp
    | cons i w ih => rw [cost_cons]; exact add_nonneg (hr i).le ih
  unfold Induction.roof
  rw [he,cost_cons,← ha]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hw w)) C.pos.le

theorem heavy (L : Layout ι) (r : ι → ℝ) :
    ∃ i, (∑ j, L.w j * r j) / Fintype.card ι ≤ L.w i * r i := by
  have hn : Nonempty ι := by
    by_contra! he
    have hh := L.sum
    simp at hh
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun j => L.w j * r j) Finset.univ_nonempty
  refine ⟨i, (div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card ι)).mpr ?_⟩
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ)
    (f := fun j => L.w j * r j) (g := fun _ => L.w i * r i) hi

end
end IET.Chart
