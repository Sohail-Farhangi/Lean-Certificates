module

public import PCoeff.MosaicBounds
public import PCoeff.EdgePull

/-! # Long-label paths from the displacement alone -/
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


def laps (w : Fin k) (m : ℕ) := (m:ℝ) • atom w

def period (p : Rows (Fin k)) (w : Fin k) (x : Fin k → ℝ) := position p.top x w

theorem lap_vector (w : Fin k) (m : ℕ) :
    vector (List.replicate m w) = laps w m := by
  funext j
  by_cases he : j = w <;> simp [Edge.copies,laps,atom,he]

theorem Rail.stride (h : Rail p w) (hx : ∀ i, 0 < x i)
    (ha : a ∈ base x) (hb : 0 ≤ b) (he : a = b + m * period p w x) :
    follows p x (List.replicate m w) a b := by
  induction m generalizing a with
  | zero => simpa [follows] using he
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at he
    have hm := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (position_nonneg p.top w hx)
    unfold period at he
    have hw : a ∈ piece p.top x w := by
      rw [piece,mem_Ico,h.last_eq]
      exact ⟨by linarith only [hm,he,hb],ha.2⟩
    rw [List.replicate_succ,follows]
    refine ⟨hw,ih (h.ok.iet_mem hx hw) ?_⟩
    rw [h.iet hx hw,period]
    linarith only [he]

theorem Rail.jump (h : Rail p w) (x : Fin k → ℝ) :
    p.jump x w = -period p w x := by rw [Rows.jump,h.start_eq,zero_sub,period]

end Mosaic

end PMix.Fixed
