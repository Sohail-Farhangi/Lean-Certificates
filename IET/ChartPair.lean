module
public import IET.ChartRows

/-! # Both winner types at either end -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Chart
noncomputable section
open scoped Classical

variable {ι : Type} [Fintype ι] {L : Layout ι} {a b : ι} {left : Bool}

namespace Step


theorem top_pair (ht : L.w b < L.w a)
    (hx : Ends left (L.x a) (L.w a)) (hy : Ends left (L.y b) (L.w b)) :
    let Q := topWins ht hx hy
    let C := subbase L left a b ht
    Walk L C (Q.layout.openCell b) 0 [b,a] ∧
      cost L.shift [b,a] = C.a * Q.layout.shift b := by
  let Q := topWins ht hx hy
  let C := subbase L left a b ht
  have hab : b ≠ a := fun e => ht.ne (congrArg L.w e)
  have h₁ (z : ℝ) (hz : z ∈ Q.layout.openCell b) : C.coord z ∈ L.openCell b := by
    have h := Q.mem hz
    simpa [Q,topWins,shrink,cut,hab,C,Layout.openCell] using h
  have h₂ (z : ℝ) (hz : z ∈ Q.layout.openCell b) :
      C.coord z + L.shift b ∈ Ioo (L.y b) (L.y b + L.w b) := by
    have h := h₁ z hz
    unfold Layout.shift
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have h₃ := align hx hy
  refine ⟨Walk.cons ?_ ?_ (Walk.single ?_),?_⟩
  · simpa only [add_zero] using h₁
  · intro z hz
    rw [zero_add]
    exact hy.miss (L.pos b) (shorter L a b ht) (h₂ z hz)
  · intro z hz
    rw [zero_add]
    have hh := h₂ z hz
    rw [h₃] at hh
    exact drop_sub L.pos ht left L.x hh
  rw [Raw.shift]
  simp only [cost_cons,cost_nil,Layout.shift,topWins,splitAt,shrink,ite_true,ite_eq_right hab]
  linarith

theorem bot_pair (ht : L.w b < L.w a)
    (hx : Ends left (L.x b) (L.w b)) (hy : Ends left (L.y a) (L.w a)) :
    let Q := botWins ht hx hy
    let C := subbase L left a b ht
    Walk L C (Q.layout.openCell b) 0 [a,b] ∧
      cost L.shift [a,b] = C.a * Q.layout.shift b := by
  let Q := botWins ht hx hy
  let C := subbase L left a b ht
  have hab : b ≠ a := fun e => ht.ne (congrArg L.w e)
  have h₁ (z : ℝ) (hz : z ∈ Q.layout.openCell b) :
      C.coord z ∈ Ioo (L.x a + offset left (L.w a) (L.w b))
        (L.x a + offset left (L.w a) (L.w b) + L.w b) := by
    have h := Q.mem hz
    simpa [Q,botWins,splitAt,cut,hab,C] using h
  have h₃ := align hy hx
  have h₂ (z : ℝ) (hz : z ∈ Q.layout.openCell b) :
      C.coord z + L.shift a ∈ L.openCell b := by
    have h := h₁ z hz
    unfold Layout.shift
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  refine ⟨Walk.cons ?_ ?_ (Walk.single ?_),?_⟩
  · intro z hz
    rw [add_zero]
    exact drop_sub L.pos ht left L.x (h₁ z hz)
  · intro z hz
    rw [zero_add]
    exact hx.miss (L.pos b) (shorter L a b ht) (h₂ z hz)
  · simpa only [zero_add] using h₂
  rw [Raw.shift]
  simp only [cost_cons,cost_nil,Layout.shift,botWins,splitAt,shrink,ite_true,ite_eq_right hab]
  linarith

end Step
end
end IET.Chart
