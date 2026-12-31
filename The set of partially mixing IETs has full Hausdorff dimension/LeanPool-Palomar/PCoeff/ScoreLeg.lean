module

public import PCoeff.ClockTubes

/-! # A finite itinerary is an explicit half-open interval -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Clock
open PMix.Rauzy Suspend Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {l v : List (Arrow (Fin k))}
  {x y z : Fin k → ℝ} {i j : Fin k} {a b t : ℝ} {u w : List (Fin k)}

namespace Score
variable {D : Finset (List (Fin k))}


def lo (r : Rows (Fin k)) (i : Fin k) : List (Fin k) → (Fin k → ℝ) → ℝ
  | [], x => position r.top x i
  | j::w, x => max (position r.top x j) (lo r i w x - r.jump x j)

def hi (r : Rows (Fin k)) (i : Fin k) : List (Fin k) → (Fin k → ℝ) → ℝ
  | [], x => position r.top x i + x i
  | j::w, x => min (position r.top x j + x j) (hi r i w x - r.jump x j)

def start (r : Rows (Fin k)) (i : Fin k) (w : List (Fin k)) (x : Fin k → ℝ) :=
  max (position r.top x i) (lo r i w x)

def stop (r : Rows (Fin k)) (i : Fin k) (w : List (Fin k)) (x : Fin k → ℝ) :=
  min (position r.top x i + x i) (hi r i w x)

def strip (r : Rows (Fin k)) (i : Fin k) (w : List (Fin k)) (x : Fin k → ℝ) :=
  Set.Ico (start r i w x) (stop r i w x)

theorem leg (hr : r.Valid) (hx : ∀ j, 0 < x j) (w : List (Fin k)) :
    a ∈ Set.Ico (lo r i w x) (hi r i w x) ↔
    ∃ b ∈ piece r.top x i, follows r x w a b := by
  induction w generalizing a with
  | nil => simp [lo,hi,follows,piece]
  | cons j w ih =>
    by_cases h : a ∈ piece r.top x j
    · have he : r.iet x a = a + r.jump x j := hr.iet_apply hx h
      have h₁ := h.1
      have h₂ := h.2
      simp only [lo,hi,Set.mem_Ico,max_le_iff,lt_min_iff,h₁,h₂,true_and,sub_le_iff_le_add,
        lt_sub_iff_add_lt,follows,h,he]
      exact ih
    constructor
    · intro he
      exact (h ⟨(le_max_left _ _).trans he.1, he.2.trans_le (min_le_left _ _)⟩).elim
    rintro ⟨b,hb,hf⟩
    rw [follows] at hf
    exact (h hf.1).elim

theorem mem_strip (hr : r.Valid) (hx : ∀ j, 0 < x j) :
    a ∈ strip r i w x ↔ a ∈ piece r.top x i ∧ ∃ b ∈ piece r.top x i, follows r x w a b := by
  rw [← leg hr hx]
  simp only [strip,start,stop,piece,Set.mem_Ico,max_le_iff,lt_min_iff]
  tauto

end Score

end Clock

end PMix.Fixed
