module

public import PCoeff.CoinForce

/-! # Telescoping disjoint first occurrences -/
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


theorem total (E : Set (List ι)) {x : ℝ}
    (ht : ∀ i < j, x ≤ stock G n (fresh v E N i)) :
    j*x ≤ stock G n E := by
  suffices j*x + stock G n (E ∩ clean v N j) ≤ stock G n E from
    (le_add_of_nonneg_right (stock_nn _ _ _)).trans this
  induction j with
  | zero =>
    rw [Nat.cast_zero,zero_mul,zero_add]
    exact incl G Set.inter_subset_left
  | succ j ih =>
    rw [Nat.cast_succ]
    linarith only [pay v G n N j E,ht j (by omega),ih (fun i hi ↦ ht i (by omega))]

end Coin

end PMix.Fixed
