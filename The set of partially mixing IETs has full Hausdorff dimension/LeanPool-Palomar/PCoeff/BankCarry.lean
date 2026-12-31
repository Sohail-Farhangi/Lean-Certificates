module

public import PCoeff.BankHigh
public import PCoeff.EdgeShift
public import PCoeff.TilesMass

/-! # The comparison has constant truth value along a common itinerary -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Bank
open Prism Region
variable {D T K E R : ℝ} {h g : Fin k → ℝ}


theorem carry (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ha : follows p x A (first s t) a) (hb : follows p x A (last s t) b)
    (ht : follows p x A t c) (hn : n ≤ A.length) :
    t ∈ good p x f s ↔ (p.iet x)^[n] t ∈ good p x f s := by
  induction n generalizing A t with
  | zero => rfl
  | succ n ih =>
    cases A with
    | nil => simp at hn
    | cons i A =>
      rw [follows] at ha hb ht
      have h₁ : p.iet x (first s t) = first s (p.iet x t) := by
        rw [hp.iet_apply hx ha.1,hp.iet_apply hx ht.1,first_add]
      have h₂ : p.iet x (last s t) = last s (p.iet x t) := by
        rw [hp.iet_apply hx hb.1,hp.iet_apply hx ht.1,last_add]
      rw [Function.iterate_succ_apply]
      refine (good_top hp hx ha.1 hb.1 rfl).trans ?_
      have he : t + p.jump x i = p.iet x t := (hp.iet_apply hx ht.1).symm
      rw [he]
      exact ih (h₁ ▸ ha.2) (h₂ ▸ hb.2) ht.2 (by simpa using hn)

end Bank

end Traverse
end PMix.Fixed
