module

public import PCoeff.IntegerBox

/-! # Counting integral matrices with polynomially bounded entries -/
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


theorem box_count (k : ℕ) {R : ℝ} (h : 1 ≤ R) :
    ((box k R).card : ℝ) ≤ (5*R)^(k*k) := by
  have hh : (box k R).card ≤
      (Finset.univ : Finset (Fin k → Fin k → ↥(integers R))).card :=
    Finset.card_image_le
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,← pow_mul] at hh
  exact (Nat.cast_le.mpr hh).trans (by
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (integers_count h) _)

end Suspend

end PMix.Fixed
