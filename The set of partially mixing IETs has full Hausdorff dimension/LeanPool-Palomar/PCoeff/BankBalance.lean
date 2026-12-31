module

public import PCoeff.BankSubtract

/-! # The full path area inequality -/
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


theorem balance (h : Walk p l r) (hw : Widths l x y)
    (hs : Solitary p) (hp : Tracking D T p x z f) (hd : 0 < D) (ht : 0 < T)
    (hE : 0 ≤ E) (hc : Covers D T E p l x z) :
    Covered D T p x (height p z)
      (purse D T x (height p z) - purse D T y (height r (undo l z)) - E) := by
  induction h generalizing x z f E with
  | nil =>
    obtain rfl := hw.2
    apply no_cost _ hd ht hp.live hp.safe
    simpa [undo,product] using hE
  | @cons p q r e l he hl ih =>
    obtain ⟨u,hx,hu⟩ := hw
    have g₀ : Walk p [e] q := .cons he (.nil _)
    have hw' : Widths [e] x u := ⟨u,hx,(he.width_iff.mp hx).1,rfl⟩
    have hg := hp.after g₀ hw'
    have hs' : Solitary q := by
      rintro q' ⟨a,ha⟩
      exact hs _ ⟨_,g₀.append ha⟩
    have hheight : height q (undo [e] z) = height p z ᵥ* e.matrix ℝ := by
      rw [undo_height g₀ hp.valid]
      simp [product]
    rw [show e::l = [e]++l from rfl,undo_append g₀ hl]
    by_cases ha : high D T p x (height p z) e.winner
    · have hpay := subtract hp hd ht (hs _ (reach_self _)) he hx ha hc
      have htail := ih hu hs' hg (le_max_left _ _) hpay
      rcases le_or_gt (u e.winner) D with hn|hn
      · apply no_cost _ hd ht hp.live hp.safe
        have hw := crossed he.1 hx hheight hd hp.safe ha.1 hn
        have hr := max_le hE (sub_le_self E (mul_nonneg (hp.live e.loser).le
          (hp.positive e.winner).le))
        linarith only [htail.1,hw,hr]
      have hh := ha.pay he hp.valid hd ht hx hheight hp.safe hn htail
        (hc.initial hp.live he.ends ha)
      convert hh using 1
      ring
    have htail := ih hu hs' hg hE (hc.next he hx)
    have hh := normal he hp.valid hx hheight hd ht hp.safe ha htail
    convert hh using 1
    ring

end Bank

end Traverse
end PMix.Fixed
