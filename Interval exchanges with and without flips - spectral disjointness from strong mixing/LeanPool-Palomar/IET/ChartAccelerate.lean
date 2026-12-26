module
public import IET.ChartReach

/-! # Bounded acceleration to the base of a chosen letter -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Chart
noncomputable section
open scoped Classical
open Compress
variable {T : ℝ → ℝ} {ι : Type} [Fintype ι]
    {L P Q : Layout ι} {C D : Base} {r : ι → ℝ}

open Step

inductive Elementary : ∀ {L P : Layout ι} {C : Base}, Induction L P C → Prop
  | top {L : Layout ι} {a b : ι} {left : Bool} (ht : L.w b < L.w a)
      (hx : Ends left (L.x a) (L.w a)) (hy : Ends left (L.y b) (L.w b)) :
      Elementary (top_step ht hx hy)
  | bot {L : Layout ι} {a b : ι} {left : Bool} (ht : L.w b < L.w a)
      (hx : Ends left (L.x b) (L.w b)) (hy : Ends left (L.y a) (L.w a)) :
      Elementary (bot_step ht hx hy)

inductive Moves : ∀ {L P : Layout ι} {C : Base}, Induction L P C → ℕ → Prop
  | nil (L : Layout ι) : Moves (Induction.identity L) 0
  | step {L P Q : Layout ι} {C D : Base} {I : Induction L P C} {J : Induction P Q D}
      {n : ℕ} (prev : Moves I n) (next : Elementary J) : Moves (I.followedBy J) (n+1)

theorem Elementary.balanced {I : Induction L P C} (h : Elementary I) : I.Balanced := by
  cases h with
  | top ht hx hy => exact top_balanced ht hx hy
  | bot ht hx hy => exact bot_balanced ht hx hy

theorem Moves.balanced {I : Induction L P C} {n : ℕ} (h : Moves I n) : I.Balanced := by
  induction h with
  | nil => exact Induction.identity_balanced _
  | step _ he ih => exact ih.followedBy he.balanced

theorem another (I : Induction L P C) (h : Minimal T P r)
    (ht : IntervalModel 0 1 uniform T) {f : Lp ℂ 2 uniform} (hl : Live ht.preserves f)
    (i : ι) (he : Encloses C L i) (hne : C.a ≠ L.w i)
    {δ : ℝ} (hd : ∀ j, δ ≤ P.w j) :
    ∃ (Q : Layout ι) (D : Base) (J : Induction P Q D),
      Elementary J ∧ Encloses (C.sub D) L i ∧ D.a ≤ 1 - δ := by
  obtain ⟨left,ho⟩ := he.outside hne
  obtain ⟨a,b,hx,hy⟩ := ends P left
  have hs := h.realized.narrow h.pos hl
  rcases lt_or_gt_of_ne (h.no_tie (h.two hl) hs hx hy) with hh | hh
  · exact ⟨_,_,bot_step hh hx hy,.bot hh hx hy,
      I.preserve i a he ho hx (P.pos a) (shorter P b a hh) le_rfl,
      sub_le_sub_left (hd a) 1⟩
  exact ⟨_,_,top_step hh hx hy,.top hh hx hy,
    I.preserve i a he ho hx (P.pos b) (shorter P a b hh) hh.le,
    sub_le_sub_left (hd b) 1⟩

theorem accelerate_aux (h : Minimal T L r) (ht : IntervalModel 0 1 uniform T)
    {f : Lp ℂ 2 uniform} (hl : Live ht.preserves f) (i : ι) {δ : ℝ} (hd : 0 < δ)
    (hwidth : ∀ {P : Layout ι} {C : Base} {I : Induction L P C} {n : ℕ},
      Moves I n → Encloses C L i → ∀ j, δ ≤ P.w j)
    (N : ℕ) (hN : 1 < N * (δ * L.w i)) :
    ∃ (P : Layout ι) (C : Base) (I : Induction L P C) (n : ℕ),
      Moves I n ∧ n ≤ N ∧ C.u = L.x i ∧ C.a = L.w i := by
  by_contra! hfail
  have hh (n : ℕ) (hn : n ≤ N) : ∃ (P : Layout ι) (C : Base) (I : Induction L P C),
      Moves I n ∧ Encloses C L i ∧ C.a ≤ 1 - n * (δ * L.w i) := by
    induction n with
    | zero =>
      refine ⟨_,_,Induction.identity L,.nil L,?_,?_⟩
      · exact ⟨(L.domain i).1,by simpa [Induction.whole] using (L.domain i).2⟩
      simp [Induction.whole]
    | succ n ih =>
      obtain ⟨P,C,I,hm,he,hb⟩ := ih (by omega)
      have hne : C.a ≠ L.w i := by
        intro heq
        have hu : C.u = L.x i := by linarith [he.1,he.2]
        exact hfail P C I n hm (by omega) hu heq
      obtain ⟨Q,D,J,hj,hc,hj'⟩ := another I (I.minimal h rfl) ht hl i he hne (hwidth hm he)
      refine ⟨Q,C.sub D,I.followedBy J,hm.step hj,hc,?_⟩
      change C.a*D.a ≤ _
      rw [Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_left hj' C.pos.le,
        mul_le_mul_of_nonneg_right he.size hd.le]
  obtain ⟨_,C,_,_,_,hC⟩ := hh N le_rfl
  linarith [C.pos]

end
end IET.Chart
