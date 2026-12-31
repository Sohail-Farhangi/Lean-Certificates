module

public import PCoeff.MosaicBill
public import PCoeff.MosaicPush
public import PCoeff.MosaicTurn

/-! # Transporting an empty tail by cumulative measure -/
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

namespace Sweep
variable (h : Sweep p w i L l)
include h


theorem gate_add (hj : j ∈ L++[w]) (x : Fin k → ℝ) (d : ℝ) :
    gate p j (product ℝ l *ᵥ x) d = gate p j x d + spanLen (L++[w]) x := by
  rw [gate,h.front,ite_eq_left hj,gate]; ring

theorem quiet_tail (hx : ∀ i, 0 < x i) (hd : 0 ≤ d) (hD : d ≤ x w)
    (ha : position p.top x i + d ≤ a) (hb : a ≤ gate p w x d)
    (hq : mass (lost p x v d) a = mass (lost p x v d) (gate p w x d)) :
    mass (lost p (product ℝ l *ᵥ x) (product ℝ l *ᵥ v) d)
      (a + spanLen (L++[w]) x) =
    mass (lost p (product ℝ l *ᵥ x) (product ℝ l *ᵥ v) d)
      (gate p w (product ℝ l *ᵥ x) d) := by
  rw [h.gate_add (by simp : w ∈ L++[w])]
  symm
  apply sub_eq_zero.mp
  rw [drift (meas_lost p x v d) (meas_lost ..)
    ((add_nonneg (position_nonneg _ _ hx) hd).trans ha) (spanLen_nonneg _ hx) hb, hq, sub_self]
  intro t ht
  exact not_congr (h.far hx hd
    ⟨ha.trans ht.1,ht.2.trans_le (by unfold gate; linarith only [h.rail.last_eq x,hD])⟩ v)

end Sweep

end Mosaic

end PMix.Fixed
