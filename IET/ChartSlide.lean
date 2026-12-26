module
public import IET.ChartPlace
public import IET.ChartDynamics
public import IET.ClockLong

/-! # From geometric induction to Laurent word paths -/

@[expose] public section
open Set
namespace IET.Chart
noncomputable section
open scoped Classical
open Step
variable {ι : Type} [Fintype ι] {w x : ι → ℝ} {i j a b : ι} {u v : List ι}

theorem Row.left_order (h : Row unitBase w x) (hw : ∀ i, 0 < w i)
    (ht : w b < w a) (hb : Ends true (x b) (w b)) :
    ∃ u v, ordering x = b :: (u ++ a :: v) := by
  obtain ⟨s,e⟩ := h.first hw hb
  have hi := ordering_all x a
  have hab : a ≠ b := fun he => ht.ne (congrArg w he.symm)
  simp only [e,List.mem_cons,hab,false_or] at hi
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hi
  exact ⟨u,v,e⟩

theorem Row.right_order (h : Row unitBase w x) (hw : ∀ i, 0 < w i)
    (ht : w b < w a) (hb : Ends false (x b) (w b)) :
    ∃ u v, ordering x = u ++ a :: (v ++ [b]) := by
  obtain ⟨s,e⟩ := h.last hw hb
  have hi := ordering_all x a
  have hab : a ≠ b := fun he => ht.ne (congrArg w he.symm)
  simp only [e,List.mem_append,List.mem_singleton,hab,or_false] at hi
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hi
  exact ⟨u,v,by simpa using e⟩

variable [DecidableEq ι] {L P : Layout ι} {C : Base} {left : Bool}

theorem top_slide (ht : L.w b < L.w a)
    (hx : Ends left (L.x a) (L.w a)) (hy : Ends left (L.y b) (L.w b)) :
    Slide.Moves (ordering L.x) (ordering L.y)
      (ordering (topWins ht hx hy).layout.x) (ordering (topWins ht hx hy).layout.y)
      (top_step ht hx hy).word := by
  have hx' := (top L).win L.pos ht (topWins ht hx hy).top
  have he : (top_step ht hx hy).word = Slide.word a b b := by
    funext i
    by_cases hi : i = b <;> simp [top_step,words,Slide.word,hi]
  have hn := ordering_nd L.x
  have hm := ordering_nd L.y
  change ordering (topWins ht hx hy).layout.x = ordering L.x at hx'
  rw [he,hx']
  cases left with
  | false =>
    obtain ⟨t,et⟩ := (top L).last L.pos hx
    obtain ⟨s,l,es⟩ := (bot L).right_order L.pos ht hy
    have hy' := (bot L).lose_right L.pos ht (topWins ht hx hy).bot es
    change ordering (topWins ht hx hy).layout.y = _ at hy'
    rw [et] at hn
    rw [es] at hm
    rw [hy',et,es]
    exact .tr hn hm
  | true =>
    obtain ⟨t,et⟩ := (top L).first L.pos hx
    obtain ⟨s,l,es⟩ := (bot L).left_order L.pos ht hy
    have hy' := (bot L).lose_left L.pos ht (topWins ht hx hy).bot es
    change ordering (topWins ht hx hy).layout.y = _ at hy'
    rw [et] at hn
    rw [es] at hm
    rw [hy',et,es]
    exact .tl hn hm

theorem bot_slide (ht : L.w b < L.w a)
    (hx : Ends left (L.x b) (L.w b)) (hy : Ends left (L.y a) (L.w a)) :
    Slide.Moves (ordering L.x) (ordering L.y)
      (ordering (botWins ht hx hy).layout.x) (ordering (botWins ht hx hy).layout.y)
      (bot_step ht hx hy).word := by
  have hx' := (bot L).win L.pos ht (botWins ht hx hy).bot
  have he : (bot_step ht hx hy).word = Slide.word b a b := by
    funext i
    by_cases hi : i = b <;> simp [bot_step,words,Slide.word,hi]
  have hn := ordering_nd L.x
  have hm := ordering_nd L.y
  change ordering (botWins ht hx hy).layout.y = ordering L.y at hx'
  rw [he,hx']
  cases left with
  | false =>
    obtain ⟨t,et⟩ := (bot L).last L.pos hy
    obtain ⟨s,l,es⟩ := (top L).right_order L.pos ht hx
    have hy' := (top L).lose_right L.pos ht (botWins ht hx hy).top es
    change ordering (botWins ht hx hy).layout.x = _ at hy'
    rw [et] at hm
    rw [es] at hn
    rw [hy',et,es]
    exact .br hn hm
  | true =>
    obtain ⟨t,et⟩ := (bot L).first L.pos hy
    obtain ⟨s,l,es⟩ := (top L).left_order L.pos ht hx
    have hy' := (top L).lose_left L.pos ht (botWins ht hx hy).top es
    change ordering (botWins ht hx hy).layout.x = _ at hy'
    rw [et] at hm
    rw [es] at hn
    rw [hy',et,es]
    exact .bl hn hm

theorem Elementary.slide {I : Induction L P C} (h : Elementary I) :
    Slide.Moves (ordering L.x) (ordering L.y) (ordering P.x) (ordering P.y) I.word := by
  cases h with
  | top ht hx hy => exact top_slide ht hx hy
  | bot ht hx hy => exact bot_slide ht hx hy

theorem Moves.slide {I : Induction L P C} {n : ℕ} (h : Moves I n) :
    Slide.Moves (ordering L.x) (ordering L.y) (ordering P.x) (ordering P.y) I.word := by
  induction h with
  | nil => exact Slide.Moves.identity _ _
  | step _ he ih => exact ih.comp he.slide

end
end IET.Chart
