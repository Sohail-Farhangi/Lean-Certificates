module

public import PCoeff.MosaicScan
public import PCoeff.MosaicRecognition

/-! # The visit count and marked sum of every path -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}

variable {o : Fin k}

variable {u : List (Fin k)} {f g : ℝ → ℝ} {C : ℝ}


def visits (w : Fin k) : List (Fin k) → ℕ
  | [] => 0
  | i::u => if i = w then visits w u else visits w u + 1

theorem visits_cost (h : Rail p w) (u : List (Fin k)) :
    cost (height p (atom w)) u = -(visits w u : ℝ) := by
  induction u with
  | nil => simp [cost,vector,PMix.Rauzy.visits,visits,dotProduct]
  | cons i u ih =>
    rw [show i::u = [i]++u from rfl,cost_add,cost_one,h.hcount,ih]
    change _ = -(visits w (i::u) : ℝ)
    by_cases hi : i = w <;> simp [visits,hi]

theorem scan_const (h : Rail p w) (hx : ∀ i, 0 < x i) (hd : 0 < period p w x)
    (ht : t ∈ piece p.top x w) (z : Fin k → ℝ) (n : ℕ) :
    scan p w x z n (p.iet x t) = scan p w x z n t := by
  cases n with
  | zero => rfl
  | succ n => simp only [scan,h.phase_iet hx hd ht]

theorem scan_path (h : Rail p w) (hx : ∀ i, 0 < x i)
    (hd : 0 < period p w x) (hz : z w = 0) (hf : follows p x u a b) :
    scan p w x z (visits w u) a = cost z u := by
  induction u generalizing a with
  | nil => simp [scan,cost,vector,PMix.Rauzy.visits,visits,dotProduct]
  | cons i u ih =>
    rw [follows] at hf
    rw [visits,show i::u = [i]++u from rfl,cost_add,cost_one]
    by_cases hi : i = w
    · subst i
      rw [ite_eq_left rfl,hz,zero_add,← scan_const h hx hd hf.1]
      exact ih hf.2
    have ha : a ∈ Ico 0 (period p w x) :=
      ⟨(position_nonneg _ _ hx).trans hf.1.1,hf.1.2.trans_le (h.small_end hx hi)⟩
    rw [ite_eq_right hi,scan,phase_small ha,mark_eq h.ok hx hf.1,ih hf.2]

end Mosaic

end PMix.Fixed
