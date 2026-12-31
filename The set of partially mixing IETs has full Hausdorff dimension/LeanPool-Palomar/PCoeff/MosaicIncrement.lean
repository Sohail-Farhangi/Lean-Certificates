module

public import PCoeff.MosaicCancel

/-! # The charge difference is supported on the promoted label -/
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


theorem bill_increment (hx : ∀ i, 0 < x i) (hd : 0 ≤ d) (hD : d ≤ x w)
    (v z : Fin k → ℝ) :
    bill p w (product ℝ l *ᵥ x) (product ℝ l *ᵥ z) (product ℝ l *ᵥ v) d L =
      bill p w x z v d (i::L) +
      (mass (lost p (product ℝ l *ᵥ x) (product ℝ l *ᵥ v) d)
        (gate p w (product ℝ l *ᵥ x) d) - mass (lost p x v d) (∑ a, x a)) * z i := by
  let D := debt p w (product ℝ l *ᵥ x) (product ℝ l *ᵥ v) d L
  let R := mass (lost p (product ℝ l *ᵥ x) (product ℝ l *ᵥ v) d)
    (gate p w (product ℝ l *ᵥ x) d) - mass (lost p x v d) (∑ a, x a)
  have he : D ᵥ* product ℝ l = debt p w x v d (i::L) + R • atom i := by
    funext j
    rw [← dot_atom (D ᵥ* product ℝ l) j,← Matrix.dotProduct_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hj : j = i
    · subst j
      rw [h.column,ite_eq_right (List.nodup_cons.mp h.suffix).1,zero_smul,add_zero,
        dot_atom,show atom i i = 1 by simp [atom],mul_one]
      unfold D R
      rw [h.winner_debt hx,debt,ite_eq_left List.mem_cons_self,h.rear]
      unfold gate
      linarith only [h.push_mass hx hd hD v]
    rw [show atom i j = 0 by simp [atom,hj],mul_zero,add_zero]
    exact h.cancel hx hd hD hj v
  change D ⬝ᵥ (product ℝ l *ᵥ z) = _ + R * z i
  rw [Matrix.dotProduct_mulVec,he,add_dotProduct,smul_dotProduct,smul_eq_mul,
    dotProduct_comm (atom i),dot_atom]
  rfl

end Sweep

end Mosaic

end PMix.Fixed
