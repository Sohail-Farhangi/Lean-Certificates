module

public import PCoeff.ShapeSign

/-! # Retaining the last support label in the opposite row -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Shape
variable {s c : ℝ} {V U : List (Fin k)} {v : Fin k → ℝ}


theorem keep (hp : p.Valid) (ht : p.top = A ++ [w]) (hx : ∀ j, 0 ≤ x j)
    (hc : 0 < c) (he : height p x = c • height p (Pi.single w 1))
    (hi : position p.top x i + x i = ∑ o, x o) :
    position p.bottom x i + x i = ∑ o, x o := by
  have he' := congrFun he i
  rw [height_eq,Suspend.up,dn,Pi.smul_apply,smul_eq_mul] at he'
  have hh := tip_max hp hx i
  rcases sign hp ht i with ho|ho
  · rw [ho,mul_zero] at he'
    linarith
  rw [ho.1,mul_neg_one] at he'
  linarith

theorem tip_last (hp : p.Valid) (ht : p.top = A ++ [w]) (x : Fin k → ℝ) :
    position p.top x w + x w = ∑ o, x o := by
  have hn := hp.1
  rw [ht] at hn
  have hw : w ∉ A := fun hw ↦ hn.disjoint hw (by simp)
  rw [← spanLen_full hp.1 (fun j ↦ (hp.2.2 j).1) x,ht,spanLen_append,position_at _ _ hw]
  simp [spanLen]

theorem end_prefix (hp : p.Valid) (ht : p.top = A ++ [w]) (hx : ∀ j, 0 ≤ x j)
    (hc : 0 < c) (he : height p x = c • height p (Pi.single w 1))
    (hj : position p.bottom (Pi.single w 1) j = 1) :
    position p.bottom x j = ∑ o, x o := by
  have h := keep hp ht hx hc he (tip_last hp ht x)
  rcases rank0 hp.2.1 hx (hp.2.2 w).2 (hp.2.2 j).2 with h'|h'
  · rw [hj] at h'; norm_num at h'
  exact le_antisymm ((le_add_of_nonneg_right (hx j)).trans (tip_max hp hx j))
    (h.symm.le.trans h'.2)

end Shape

end Prism
end PMix.Fixed
