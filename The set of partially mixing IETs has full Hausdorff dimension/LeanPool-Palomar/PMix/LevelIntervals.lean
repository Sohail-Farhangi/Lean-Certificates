module

public import PMix.RauzyTiling
public import PMix.Alignment

/-! # Each floor is exactly a translate of its tower base -/
@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PMix.Rauzy

variable {α : Type*} [DecidableEq α] [Fintype α] {p q : Rows α}
  {x y : α → ℝ} {l : List (Arrow α)} {i : α} {k : ℕ} {u v : ℝ}

theorem Walk.shift (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hu : u ∈ piece q.top y i) (hv : v ∈ piece q.top y i) (hk : k ≤ (itinerary l i).length) :
    (p.iet x)^[k] v - (p.iet x)^[k] u = v-u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      hp.iet_apply hw.positive ((h.tower hp hw hv).2 k hk),
      hp.iet_apply hw.positive ((h.tower hp hw hu).2 k hk),add_sub_add_right_eq_sub]
    exact ih (by omega)

theorem Walk.interval (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hu : u ∈ piece q.top y i) (hr : u+v ≤ position q.top y i + y i)
    (hk : k ≤ (itinerary l i).length) :
    (p.iet x)^[k] '' Ico u (u+v) = Ico ((p.iet x)^[k] u) ((p.iet x)^[k] u + v) := by
  have hs : Ico u (u+v) ⊆ piece q.top y i := Ico_subset_Ico hu.1 hr
  ext t
  constructor
  · rintro ⟨s,hs',rfl⟩
    rw [mem_Ico]
    have he := h.shift hp hw hu (hs hs') hk
    constructor <;> linarith only [he,hs'.1,hs'.2]
  · intro ht
    let s := u + (t-(p.iet x)^[k] u)
    have hs' : s ∈ Ico u (u+v) := by
      rw [mem_Ico]
      unfold s
      constructor <;> linarith only [ht.1,ht.2]
    refine ⟨s,hs',?_⟩
    have he := h.shift hp hw hu (hs hs') hk
    unfold s at *
    linarith only [he]

end PMix.Rauzy
