module

public import PMix.TrailRead

/-! # Return times and integral counts of a finite itinerary -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

def ticks (v : Row (n+2)) (l : List (Fin (n+2))) : ℝ := (l.map v).sum

def tally : List (Fin (n+2)) → Fin (n+2) → ℤ
  | [] => fun _ => 0
  | i::l => fun j => (if j = i then 1 else 0) + tally l j

theorem ticks_tally (v : Row (n+2)) (l : List (Fin (n+2))) :
    ticks v l = ∑ i, tally l i • v i := by
  induction l with
  | nil => simp [ticks,tally]
  | cons i l ih =>
    change v i + ticks v l = _
    rw [ih]
    simp [tally, add_smul, Finset.sum_add_distrib, ite_smul]

theorem Trail.time (a : Trail w r p l q) : q.2 + ticks r l = p.2 := by
  induction a with
  | hit _ => simp [ticks]
  | @cross p l i q _ _ _ ih =>
    change q.2 + (r i + ticks r l) = p.2
    change q.2 + ticks r l = p.2 - r i at ih
    linarith

theorem ticks_unique {K : Subfield ℝ} {e : K} (B : Board e (n+1))
    {l' : List (Fin (n+2))} (h' : ticks B.r l = ticks B.r l') (v : Row (n+2)) :
    ticks v l = ticks v l' := by
  rw [ticks_tally,ticks_tally] at h' ⊢
  rw [B.indep h']

end PMix.Reversal
