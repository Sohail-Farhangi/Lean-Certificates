module

public import PMix.RauzyIntervals

/-!
# Positions of the half-open intervals after one Rauzy move

The only changed left endpoint is the loser in the losing row. The
discarded interval begins simultaneously at the new end of the winner
in the winning row and at the old start of the loser in the losing row.
-/

@[expose] public section
noncomputable section

namespace PMix.Rauzy

variable {α : Type*} [DecidableEq α] [Fintype α]
  {p q : Rows α} {e : Arrow α} {x y : α → ℝ}

def Rows.winning (p : Rows α) : Side → List α
  | .top => p.top
  | .bottom => p.bottom

def Rows.losing (p : Rows α) : Side → List α
  | .top => p.bottom
  | .bottom => p.top

section RowOrder
omit [DecidableEq α] [Fintype α]

theorem winning_orient (s : Side) (a b : List α) :
    (orient s a b).winning s = a := by cases s <;> rfl

theorem losing_orient (s : Side) (a b : List α) :
    (orient s a b).losing s = b := by cases s <;> rfl

theorem Rows.Valid.winning (h : p.Valid) (s : Side) :
    (p.winning s).Nodup ∧ ∀ i, i ∈ p.winning s := by
  cases s with
  | top => exact ⟨h.1,fun i ↦ (h.2.2 i).1⟩
  | bottom => exact ⟨h.2.1,fun i ↦ (h.2.2 i).2⟩

theorem Rows.Valid.losing (h : p.Valid) (s : Side) :
    (p.losing s).Nodup ∧ ∀ i, i ∈ p.losing s := by
  cases s with
  | top => exact ⟨h.2.1,fun i ↦ (h.2.2 i).2⟩
  | bottom => exact ⟨h.1,fun i ↦ (h.2.2 i).1⟩

end RowOrder

structure Cuts (p q : Rows α) (e : Arrow α) (x y : α → ℝ) : Prop where
  win : ∀ i, position (q.winning e.side) y i = position (p.winning e.side) x i
  lose : ∀ i, i ≠ e.loser → position (q.losing e.side) y i = position (p.losing e.side) x i
  win_tail : position (p.winning e.side) x e.winner + y e.winner = ∑ i, y i
  lose_tail : position (p.losing e.side) x e.loser = ∑ i, y i
  moved : position (q.losing e.side) y e.loser =
    position (p.losing e.side) x e.winner + y e.winner
  length : (∑ i, x i) = (∑ i, y i) + x e.loser

omit [DecidableEq α] [Fintype α] in
private theorem Step.span_static (hw : WidthStep e x y)
    {a : List α} (ha : e.winner ∉ a) : spanLen a y = spanLen a x :=
  spanLen_congr fun j hj ↦ hw.2.2.2 j (fun he ↦ ha (he ▸ hj))

omit [Fintype α] in
private theorem Step.position_static (hw : WidthStep e x y)
    {a : List α} (ha : e.winner ∉ a) (i : α) : position a y i = position a x i :=
  position_congr (fun j hj ↦ hw.2.2.2 j (fun he ↦ ha (he ▸ hj))) i

theorem Step.cuts (h : Step p e q) (hp : p.Valid) (hw : WidthStep e x y) : Cuts p q e x y := by
  obtain ⟨s,w,z⟩ := e
  obtain ⟨hwz,a,b,c,hwb,hwc,rfl,rfl⟩ := h
  have ht := hp.winning s
  have hb := hp.losing s
  simp only [winning_orient] at ht
  simp only [losing_orient] at hb
  have hwa : w ∉ a := fun he ↦ ht.1.disjoint he List.mem_cons_self
  have hl : (b ++ w :: c) ++ [z] = b ++ w :: (c ++ [z]) := by simp
  have hn : ((b ++ w :: c) ++ [z]).Nodup := hl.symm ▸ hb.1
  have hz : z ∉ b ++ w :: c := fun he ↦ hn.disjoint he List.mem_cons_self
  have hzb : z ∉ b := fun he ↦ hz (List.mem_append_left _ he)
  have hzt : z ≠ w := hwz.symm
  have h1 : y w = x w - x z := hw.2.2.1
  have h2 : y z = x z := hw.2.2.2 z hzt
  have hax : (∑ i, x i) = spanLen a x + x w := by
    rw [← spanLen_full ht.1 ht.2, spanLen_append]
    simp [spanLen]
  have hay : (∑ i, y i) = spanLen a x + y w := by
    rw [← spanLen_full ht.1 ht.2, spanLen_append, Step.span_static hw hwa]
    simp [spanLen]
  have len : (∑ i, x i) = (∑ i, y i) + x z := by rw [hax,hay,h1]; ring
  constructor <;> simp only [winning_orient,losing_orient]
  · intro i
    by_cases hi : i ∈ a
    · rw [position_in _ _ hi, position_in _ _ hi, Step.position_static hw hwa]
    have he : i = w := List.mem_singleton.mp ((List.mem_append.mp (ht.2 i)).resolve_left hi)
    subst i
    rw [position_at _ _ hwa, position_at _ _ hwa, Step.span_static hw hwa]
  · intro i hiz
    by_cases hi : i ∈ b
    · rw [position_in _ _ hi, position_in _ _ hi, Step.position_static hw hwb]
    rw [position_out _ _ hi, position_out _ _ hi, Step.span_static hw hwb]
    by_cases hiw : i = w
    · simp [position, hiw]
    have hic : i ∈ c := by
      have hm := hb.2 i
      simpa only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, hi, hiw, hiz,
        false_or, or_false] using hm
    rw [position, ite_eq_right hiw, position, ite_eq_right hiz, position,
      ite_eq_right hiw, position_in _ _ hic, Step.position_static hw hwc, h1, h2]
    ring
  · rw [position_at _ _ hwa, hay]
  · have he := spanLen_full hb.1 hb.2 x
    rw [← hl,spanLen_append] at he
    have hxz : spanLen [z] x = x z := by simp [spanLen]
    rw [hxz] at he
    rw [← hl,position_at _ _ hz]
    linarith only [he,len]
  · rw [position_out _ _ hzb, Step.span_static hw hwb, position_at _ _ hwb,
      position, ite_eq_right hzt, position, ite_eq_left rfl, add_zero]
  · exact len

end PMix.Rauzy
