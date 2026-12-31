module

public import PCoeff.RankPlace

/-! # Comparison of a test rank with the moving cut -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


def Run (p : Rows (Fin k)) (x f : Fin k → ℝ) (n : ℕ) (d a : ℝ) : Prop :=
  ∃ U, follows p x U a (a-d) ∧ U.length = n ∧ vector U = f

theorem Run.endpt (h : Run p x f n d a) : (p.iet x)^[n] a = a-d := by
  obtain ⟨U,h,rfl,_⟩ := h
  exact ending h

theorem Run.left (h : Run p x f n d a) (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (i : Fin k) :
    rank (p.iet x) n a (position p.top x i) = position p.top f i := by
  obtain ⟨U,h,rfl,rfl⟩ := h
  exact (chart_left hp hx h i).1

theorem Run.ceiling (h : Run p x f n d a) (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hr : r ∈ piece p.top f i) (he : rank (p.iet x) n a y ≤ r) :
    y < position p.top x i + x i := by
  obtain ⟨U,h,rfl,rfl⟩ := h
  by_contra! ht
  have hv := rank_mono (p.iet x) U.length a ht
  rw [(chart_right hp hx h i).1] at hv
  exact hr.2.not_ge (hv.trans he)

theorem Run.floor (h : Run p x f n d a) (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hr : r ∈ piece p.top f i) (he : r+p.jump f i <
      rank (p.iet x) n a (y+p.jump x i) + band a d (y+p.jump x i)) :
    position p.top x i < y := by
  rw [← next_rank h.endpt] at he
  obtain ⟨U,h,rfl,rfl⟩ := h
  by_contra! ht
  have hv := rank_mono (p.iet x) U.length (p.iet x a)
    (show y+p.jump x i ≤ position p.bottom x i by rw [Rows.jump]; linarith)
  rw [(chart_left hp hx h i).2] at hv
  rw [Rows.jump] at he
  linarith only [he,hv,show position p.top (vector U) i ≤ r from hr.1]

theorem Run.jump (h : Run p x f n d a) (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hy : y ∈ piece p.top x i) :
    rank (p.iet x) n a (y+p.jump x i) + band a d (y+p.jump x i) =
      rank (p.iet x) n a y + p.jump f i := by
  rw [← next_rank h.endpt]
  obtain ⟨U,h,rfl,rfl⟩ := h
  exact chart_jump hp hx h hy

end RankBand

end PMix.Fixed
