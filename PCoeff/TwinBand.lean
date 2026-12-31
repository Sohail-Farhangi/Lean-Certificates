module

public import PCoeff.TourBand

/-! # Symmetric bounds for both rows of the suspension -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}

open Matrix Finset
open scoped Matrix
variable {j : Fin k} {v : List (Arrow (Fin k))}

open PMix.Fixed.Suspend
variable {s : Side} {y z : Fin k → ℝ}



def TwinBand (p : Rows (Fin k)) (a b : Fin k) (x : Fin k → ℝ) (u : ℝ) :=
  Band p a b x u ∧ ∀ i, i ≠ b → dn p x i ≤ 5*u

theorem TwinBand.scale (h : TwinBand p a b x u) {t : ℝ} (ht : 0 < t) :
    TwinBand p a b (t • x) (t*u) := by
  refine ⟨h.1.scale ht,?_⟩
  intro i hi
  have he := h.2 i hi
  unfold dn at he ⊢
  rw [position_smul]
  linarith only [mul_le_mul_of_nonneg_left he ht.le]

theorem Axis.twin {n : ℕ} (h : Axis p a b A B) (hl : growsAt p b (B++[a]) n l)
    (hv : growsAt p a (A++[b]) 1 v) (hx : x ∈ baseSet p)
    (hn : 8 ≤ n * Suspend.up p x b) :
    TwinBand p a b (undo (l++v) x) (n * Suspend.up p x b / 4) := by
  refine ⟨h.band hl hv hx hn,?_⟩
  intro i hi
  rw [undo_append hl.1 hv.1,(h.inv_bot hv (undo l x)).2 _ hi,(h.inv_top hl x).2 _ hi]
  linarith only [hn,hx.2,(dn_le hx.1 i).trans (height_le hx.1 i)]

end Order

end PMix.Fixed
