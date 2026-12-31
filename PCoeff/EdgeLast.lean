module

public import PCoeff.EdgeRead

/-! # Reading the last letter of a path using its endpoint -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}

variable {u w : List (Fin k)} {v : Fin k → ℝ}


theorem arrives (hp : p.Valid) (hx : ∀ j, 0 < x j) (ha : a ∈ piece p.top x i) :
    p.iet x a ∈ piece p.bottom x i := by
  rw [hp.iet_apply hx ha,piece,Set.mem_Ico]
  rw [piece,Set.mem_Ico] at ha
  constructor <;> linarith

theorem unique_pre (hp : p.Valid) (hx : ∀ j, 0 < x j)
    (ha : a ∈ piece p.top x i) (hb : b ∈ piece p.top x j) (he : p.iet x a = p.iet x b) :
    i = j ∧ a = b := by
  have hu := arrives hp hx ha
  rw [he] at hu
  have hij := piece_unique hx hu (arrives hp hx hb) (hp.2.2 i).2 (hp.2.2 j).2
  subst j
  rw [hp.iet_apply hx ha,hp.iet_apply hx hb] at he
  exact ⟨rfl,add_right_cancel he⟩

theorem take_last (h : follows p x (w++[i]) a b) :
    ∃ c, follows p x w a c ∧ c ∈ piece p.top x i ∧ p.iet x c = b := by
  induction w generalizing a with
  | nil => exact ⟨a,rfl,(show a ∈ piece p.top x i ∧ _ from h).1,
      (show a ∈ piece p.top x i ∧ follows p x [] (p.iet x a) b from h).2⟩
  | cons j w ih =>
    rw [List.cons_append,follows] at h
    obtain ⟨c,hc,hh⟩ := ih h.2
    exact ⟨c,by rw [follows]; exact ⟨h.1,hc⟩,hh⟩

end Edge

end PMix.Fixed
