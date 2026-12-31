module

public import PMix.LimitLayout

/-! # The cut update without the positivity restriction

The label bookkeeping from RauzyCuts works for signed vertical
increments as well. This version only uses the subtraction equations.
-/
@[expose] public section
noncomputable section
namespace PMix.Rauzy

variable {α : Type*} [DecidableEq α] [Fintype α]
  {p q : Rows α} {e : Arrow α} {x y : α → ℝ}

def Subtract (e : Arrow α) (x y : α → ℝ) :=
  y e.winner = x e.winner - x e.loser ∧ ∀ i, i ≠ e.winner → y i = x i

omit [DecidableEq α] [Fintype α] in
private theorem Step.signed_span (hw : Subtract e x y)
    {a : List α} (ha : e.winner ∉ a) : spanLen a y = spanLen a x :=
  spanLen_congr fun j hj ↦ hw.2 j (fun he ↦ ha (he ▸ hj))

omit [Fintype α] in
private theorem Step.signed_pos (hw : Subtract e x y)
    {a : List α} (ha : e.winner ∉ a) (i : α) : position a y i = position a x i :=
  position_congr (fun j hj ↦ hw.2 j (fun he ↦ ha (he ▸ hj))) i

theorem Step.signed_cuts (h : Step p e q) (hp : p.Valid) (hw : Subtract e x y) : Cuts p q e x y := by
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
  have h1 : y w = x w - x z := hw.1
  have h2 : y z = x z := hw.2 z hzt
  have hax : (∑ i, x i) = spanLen a x + x w := by
    rw [← spanLen_full ht.1 ht.2, spanLen_append]
    simp [spanLen]
  have hay : (∑ i, y i) = spanLen a x + y w := by
    rw [← spanLen_full ht.1 ht.2, spanLen_append, Step.signed_span hw hwa]
    simp [spanLen]
  have len : (∑ i, x i) = (∑ i, y i) + x z := by rw [hax,hay,h1]; ring
  constructor <;> simp only [winning_orient,losing_orient]
  · intro i
    by_cases hi : i ∈ a
    · rw [position_in _ _ hi, position_in _ _ hi, Step.signed_pos hw hwa]
    have he : i = w := List.mem_singleton.mp ((List.mem_append.mp (ht.2 i)).resolve_left hi)
    subst i
    rw [position_at _ _ hwa, position_at _ _ hwa, Step.signed_span hw hwa]
  · intro i hiz
    by_cases hi : i ∈ b
    · rw [position_in _ _ hi, position_in _ _ hi, Step.signed_pos hw hwb]
    rw [position_out _ _ hi, position_out _ _ hi, Step.signed_span hw hwb]
    by_cases hiw : i = w
    · simp [position, hiw]
    have hic : i ∈ c := by
      have hm := hb.2 i
      simpa only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, hi, hiw, hiz,
        false_or, or_false] using hm
    rw [position, ite_eq_right hiw, position, ite_eq_right hiz, position,
      ite_eq_right hiw, position_in _ _ hic, Step.signed_pos hw hwc, h1, h2]
    ring
  · rw [position_at _ _ hwa, hay]
  · have he := spanLen_full hb.1 hb.2 x
    rw [← hl,spanLen_append] at he
    have hxz : spanLen [z] x = x z := by simp [spanLen]
    rw [hxz] at he
    rw [← hl,position_at _ _ hz]
    linarith only [he,len]
  · rw [position_out _ _ hzb, Step.signed_span hw hwb, position_at _ _ hwb,
      position, ite_eq_right hzt, position, ite_eq_left rfl, add_zero]
  · exact len

end PMix.Rauzy
