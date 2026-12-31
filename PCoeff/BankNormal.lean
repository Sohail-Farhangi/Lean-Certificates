module

public import PCoeff.BankCovered
public import PCoeff.BankHigh

/-! # All steps with no exceptional reserve -/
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


theorem normal (he : Step p e q) (hp : p.Valid) (hx : WidthStep e x y)
    (hg : g = h ᵥ* e.matrix ℝ) (hd : 0 < D) (ht : 0 < T) (hs : Safe D T x h)
    (hn : ¬ high D T p x h e.winner)
    (hR : Covered D T q y g R) :
    Covered D T p x h (R - (purse D T y g - purse D T x h)) := by
  rcases le_or_gt (x e.winner) D with hw|hw
  · exact pay_narrow he hx hg hw hR
  rcases le_or_gt (y e.winner) D with hw'|hw'
  · exact no_cost p hd ht hx.1 hs (sub_nonpos.mpr (hR.1.trans (crossed he.1 hx hg hd hs hw hw')))
  obtain ⟨j,_,hj⟩ := he.carries
  have hr := hR.2 _ _ hj hw'
  rcases le_or_gt (x e.loser) D with hl|hl
  · have hb : R - (purse D T y g - purse D T x h) ≤ credit D p x h e.winner := by
      rw [spend he.1 hx hg hw' hl,credit_spent he hp hx hg hw' hl,sub_neg_eq_add]
      exact add_le_add hr le_rfl
    have hh : credit D p x h e.winner ≤ cap k D T := le_of_not_gt fun he ↦ hn ⟨hw,he⟩
    exact began he hl (hb.trans hh) (fun _ ↦ hb)
  exact no_cost p hd ht hx.1 hs (sub_nonpos.mpr
    (hr.trans (credit_restored he hp hd hx hg (hs.1 _) hw' hl)))

end Bank

end Traverse
end PMix.Fixed
