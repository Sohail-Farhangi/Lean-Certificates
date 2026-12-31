module

public import PCoeff.TroveTotal
public import PCoeff.TroveGuard

/-! # The area accounting inequality with one reserve per label -/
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


namespace Trove
variable {F₀ : Fin k → ℝ}


theorem balance (h : Walk p l r) (hp : p.Valid) (hw : Widths l x y)
    (hg : Guard D T p l x z) (hd : 0 < D) (ht : 0 < T)
    (hF : ∀ i, 0 ≤ F₀ i) (hc : Pools D T F₀ p l x z) :
    Covered D T p x (height p z)
      (purse D T x (height p z) - purse D T y (height r (undo l z)) - ∑ m, F₀ m) := by
  induction h generalizing x z F₀ with
  | nil =>
    have hx := hw.1
    obtain rfl := hw.2
    apply no_cost _ hd ht hx (hg.first hx)
    simpa [undo,product] using (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) ↦ hF i))
  | @cons p q r e l he hl ih =>
    obtain ⟨u,hx,hu⟩ := hw
    have g₀ : Walk p [e] q := .cons he (.nil _)
    have hs := hg.first hx.1
    have hheight : height q (undo [e] z) = height p z ᵥ* e.matrix ℝ := by
      rw [undo_height g₀ hp]
      simp [product]
    rw [show e::l = [e]++l from rfl,undo_append g₀ hl]
    by_cases ha : high D T p x (height p z) e.winner
    · have hpay := hc.draw hp hd ht hs he hx ha
      have htail := ih (he.valid hp) hu (hg.next he hx) (nonneg hF _ _) hpay
      rw [total] at htail
      rcases le_or_gt (u e.winner) D with hn|hn
      · apply no_cost _ hd ht hx.1 hs
        have hw := crossed he.1 hx hheight hd hs ha.1 hn
        have hr := max_le (hF e.winner) (sub_le_self _ (mul_nonneg (hx.1 e.loser).le
          (hs.1 e.winner).le))
        linarith only [htail.1,hw,hr]
      have h₀ := hc.initial hx.1 he.ends ha
      rw [← (ha.traits hp hd ht hs).2] at h₀
      have hh := ha.pay he hp hd ht hx hheight hs hn htail h₀
      convert hh using 1
      ring
    have htail := ih (he.valid hp) hu (hg.next he hx) hF (hc.next he hx)
    have hh := normal he hp hx hheight hd ht hs ha htail
    convert hh using 1
    ring

end Trove
end Bank
end Traverse
end PMix.Fixed
