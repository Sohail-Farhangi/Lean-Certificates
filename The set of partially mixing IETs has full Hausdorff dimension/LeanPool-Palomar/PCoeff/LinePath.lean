module

public import PCoeff.LinePos

/-! # Endpoints of the full path cylinder, including its final base constraint -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Pencil
open PMix.Rauzy Suspend PMix.Fixed.Clock Edge Matrix Finset
open scoped Matrix Classical
variable {k m n N : ℕ} {p : Rows (Fin k)} {i j : Fin k}
  {x y z v : Fin k → ℝ} {s t : ℝ} {L u w : List (Fin k)}
  {a b : Fin k → ℤ} {F G : (Fin k → ℝ) → ℝ}


def lower (p : Rows (Fin k)) : List (Fin k) → (Fin k → ℝ) → ℝ
  | [], _ => 0
  | i::w, x => max (position p.top x i) (lower p w x - p.jump x i)

def upper (p : Rows (Fin k)) : List (Fin k) → (Fin k → ℝ) → ℝ
  | [], x => spanLen p.top x
  | i::w, x => min (position p.top x i + x i) (upper p w x - p.jump x i)

theorem path (hp : p.Valid) (hx : ∀ i, 0 < x i) (w : List (Fin k)) :
    t ∈ Set.Ico (lower p w x) (upper p w x) ↔ ∃ b ∈ base x, follows p x w t b := by
  induction w generalizing t with
  | nil =>
    simp [lower,upper,follows,base,spanLen_full hp.1 (fun i ↦ (hp.2.2 i).1)]
  | cons j w ih =>
    by_cases h : t ∈ piece p.top x j
    · have he : p.iet x t = t + p.jump x j := hp.iet_apply hx h
      have h₁ := h.1
      have h₂ := h.2
      simp only [lower,upper,Set.mem_Ico,max_le_iff,lt_min_iff,h₁,h₂,true_and,sub_le_iff_le_add,
        lt_sub_iff_add_lt,follows,h,he]
      exact ih
    constructor
    · intro he
      exact (h ⟨(le_max_left _ _).trans he.1, he.2.trans_le (min_le_left _ _)⟩).elim
    rintro ⟨b,hb,hf⟩
    rw [follows] at hf
    exact (h hf.1).elim

end Pencil

end PMix.Fixed
