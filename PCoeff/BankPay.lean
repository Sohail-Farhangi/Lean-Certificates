module

public import PCoeff.BankCovered
public import PCoeff.BankHigh

/-! # Spending against the single exceptional run -/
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


theorem high.loser (ha : high D T p x h e.winner) (he : Step p e q)
    (hp : p.Valid) (hd : 0 < D) (ht : 0 < T) (hx : ∀ i, 0 < x i) (hs : Safe D T x h) :
    x e.loser ≤ D := by
  obtain ⟨U,_,hf,_⟩ := faces he
  have hh := (ha.traits hp hd ht hs).1
  rw [hf.distance hp hx,hf.tails_eq ha.1] at hh
  exact (thin_last.mp ((tail_below hx _ _).2.mp hh)).2

theorem high.pay (ha : high D T p x h e.winner) (he : Step p e q)
    (hp : p.Valid) (hd : 0 < D) (ht : 0 < T) (hx : WidthStep e x y)
    (hg : g = h ᵥ* e.matrix ℝ) (hs : Safe D T x h) (hw : D < y e.winner)
    (hR : Covered D T q y g R)
    (hE : credit D p x h e.winner ≤ cap k D T + E) :
    Covered D T p x h (R - (purse D T y g - purse D T x h) -
      E + max 0 (E - x e.loser*h e.winner)) := by
  have hl := ha.loser he hp hd ht hx.1 hs
  obtain ⟨j,_,hj⟩ := he.carries
  have hr := hR.2 _ _ hj hw
  have hm := credit_spent he hp hx hg hw hl
  have h₁ : R - (purse D T y g - purse D T x h) - E + max 0 (E - x e.loser*h e.winner)
      ≤ cap k D T := by
    rw [spend he.1 hx hg hw hl]
    rcases le_total 0 (E - x e.loser*h e.winner) with h|h
    · rw [max_eq_right h]; linarith only [hR.1]
    rw [max_eq_left h]
    linarith only [hr,hm,hE]
  exact began he hl h₁ (fun _ ↦ h₁.trans ha.2.le)

end Bank

end Traverse
end PMix.Fixed
