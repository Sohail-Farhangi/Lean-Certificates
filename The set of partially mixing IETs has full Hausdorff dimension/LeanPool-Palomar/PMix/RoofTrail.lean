module

public import PMix.TrueReverse
public import PMix.TrueCross

/-! # Finite forward itineraries above a moving section -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

inductive Trail (w r : Row (n+2)) : Plane → List (Fin (n+2)) → Plane → Prop
  | hit {p : Plane} (hp : p ∈ domain w r) : Trail w r p [] p
  | cross {p : Plane} {l : List (Fin (n+2))} {i : Fin (n+2)} {q : Plane} (hi : p.1 ∈ piece (reversal (n+1)).top w i) (hy : r i ≤ p.2)
      (hs : Trail w r ((reversal (n+1)).iet w p.1,p.2-r i) l q) :
      Trail w r p (i::l) q

theorem Trail.ends (a : Trail w r p l q) : q ∈ domain w r := by
  induction a with
  | hit h => exact h
  | cross _ _ _ ih => exact ih

theorem trail_exists (hw : ∀ i, 0 < w i) (hr : ∀ i, δ ≤ r i) (hd : 0 < δ)
    (hp : p.1 ∈ base w) (hy : 0 ≤ p.2) : ∃ l q, Trail w r p l q := by
  obtain ⟨m,hm⟩ := exists_nat_gt (p.2 / δ)
  rw [div_lt_iff₀ hd] at hm
  induction m generalizing p with
  | zero => simp only [Nat.cast_zero,zero_mul] at hm; exact (not_lt.mpr hy hm).elim
  | succ m ih =>
    obtain ⟨i,hi⟩ := (reversal_valid (n+1)).top_cover hp
    by_cases he : p.2 < r i
    · exact ⟨[],p,.hit ⟨i,hi,hy,he⟩⟩
    push Not at he
    rw [Nat.cast_succ,add_mul,one_mul] at hm
    obtain ⟨l,q,hq⟩ := ih (p := ((reversal (n+1)).iet w p.1,p.2-r i))
      ((reversal_valid (n+1)).iet_mem hw hi) (sub_nonneg.mpr he)
      (by change p.2-r i < _; linarith [hr i])
    exact ⟨i::l,q,.cross hi he hq⟩

end PMix.Reversal
