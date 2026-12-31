module

public import PCoeff.CoinForce
public import PCoeff.CoinAvoid

/-! # A uniform contribution at each admissible trial time -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Coin
open PMix.Fixed.Pressure Real
open scoped Classical
variable {ι : Type*} {n m l r N j d : ℕ} {E F U : Set (List ι)} (G : Gauge ι)

variable (v : List ι)

variable {G} {h H : ℝ} (b : Bulk G h H)
include b


theorem Bulk.gain (hv : Forces E v)
    (hE : ∀ m ≥ N, stock G m E ≤ h/4)
    (hn : slot v N (j+1) + N ≤ n)
    (hj : j * ((G.K*H)^2 * stock G v.length {v}) ≤ h/4) :
    h/2 * (stock G v.length {v} * (h/2)) ≤ stock G n (fresh v E N j) := by
  have h₀ := b.pos
  let r := n - slot v N (j+1)
  have hr : N ≤ r := by unfold r; omega
  have he : slot v N (j+1) + r = n := Nat.add_sub_of_le (by omega)
  have hi : N ≤ slot v N j := Nat.le_add_right _ _
  have h₁ := b.leftover v le_rfl (hE _ hi) hj
  have h₂ : h/2 ≤ stock G r Eᶜ := by
    have h' : Set.univ ⊆ E ∪ Eᶜ := by simp
    have := (b.low r).trans ((incl G h').trans (cup G _ _ _))
    linarith only [this,hE r hr,h₀]
  apply le_trans _ (pushed G v hv he)
  exact mul_le_mul h₁ (mul_le_mul_of_nonneg_left h₂ (stock_nn _ _ _))
    (mul_nonneg (stock_nn _ _ _) (by positivity)) (stock_nn _ _ _)

end Coin

end PMix.Fixed
