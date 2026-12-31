module

public import PCoeff.LooseFlags
public import PCoeff.LengthBounds

/-! # Positive left and right factors in the suspension dynamics -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Suspend
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {A J : List (Arrow (Fin k))}

variable {D L U R c η : ℝ}


theorem taller (h : Walk p l q) (hp : p.Valid)
    (ha : ∀ i j, 0 < product ℝ l i j) (hx : ∀ i, 0 ≤ height p x i) (i : Fin k) :
    total p x ≤ height q (undo l x) i := by
  rw [undo_height h hp,total_eq]
  simp only [vecMul,dotProduct]
  exact Finset.sum_le_sum fun j _ ↦ le_mul_of_one_le_right (hx j) (one_le_product (ha j i))

theorem taller_total (h : Walk p l q) (hp : p.Valid)
    (ha : ∀ i j, 0 < product ℝ l i j) (hx : x ∈ cone p) :
    k * total p x ≤ total q (undo l x) := by
  rw [total_eq q]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) fun i _ ↦ taller h hp ha (height_nn hx) i

theorem gain_after (h : Walk p l p) (hA : Walk p A p) (hp : p.Valid)
    (ha : ∀ i j, 0 < product ℝ A i j) (hx : x ∈ cone p) :
    k * total p x ≤ total p (undo (l++A) x) := by
  rw [undo_append h hA]
  exact (mul_le_mul_of_nonneg_left (total_mono h hp hx) (Nat.cast_nonneg _)).trans
    (taller_total hA hp ha (undo_cone h hp hx))

theorem scale_height (h : Walk p l q) (hp : p.Valid) (hx : x ∈ cone p) (i : Fin k) :
    height q (undo l x) i ≤ Speed.length l * total p x :=
  (height_le (undo_cone h hp hx) i).trans (total_bound h hp hx)

end Suspend

end PMix.Fixed
