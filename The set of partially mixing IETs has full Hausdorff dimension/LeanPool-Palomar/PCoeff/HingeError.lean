module

public import PCoeff.HingeNarrow
public import PCoeff.HingeSpread
public import PCoeff.HingeDetect

/-! # Cost of the residual coordinates at every width scale -/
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

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

open Radial Sector
variable {u δ : ℝ}


theorem Fan.floor (L : Fan p i j w) (hd : 0 < d) (hx : Spread i j w x a u)
    (hz : Narrow p i j w z s d) :
    d < pairing (row p) x z ∧ pairing (row p) x z ≤ 1 := by
  have hp := interior_subset hz.inside
  change d < height p z ⬝ᵥ x ∧ height p z ⬝ᵥ x ≤ 1
  constructor
  · have hw : d < height p z w := (L.toLoop.height_w z).symm ▸ hz.floor
    exact hw.trans_le ((le_mul_of_one_le_right (hd.trans hw).le hx.main.1.le).trans
      (Finset.single_le_sum (f:=fun m ↦ height p z m * x m)
        (fun m _ ↦ mul_nonneg (height_nn hp m) (hx.pos m).le) (Finset.mem_univ w)))
  have he : height p z ⬝ᵥ x ≤ total p z * 2 := by
    rw [total_eq,Finset.sum_mul]
    exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hx.cap m) (height_nn hp _)
  linarith only [he,hz.cap]

theorem Fan.error (L : Fan p i j w) (hu : 0 < u) (hs : 0 < s) (ha : s*a = u)
    (hx : Spread i j w x a u) (hz : Narrow p i j w z s d) :
    pairing (row p) x z - core i w x z + |z j| * x i ≤ (3*k+2)*u := by
  have hb : |z j| * x i ≤ 2*u := by
    linarith only [mul_le_mul hz.short hx.second.2 (hx.pos i).le hs.le,ha]
  have h (m) : height p z m * x m ≤ (3*u +
      (if m = w then x w * z i else 0)) - (if m = i then x i * z w else 0) := by
    by_cases hw : m = w
    · subst m
      rw [L.toLoop.height_w,ite_eq_left rfl,ite_eq_right L.ne.symm]
      linarith
    rw [ite_eq_right hw,add_zero]
    by_cases hi : m = i
    · subst m
      rw [L.height_i,ite_eq_left rfl]
      linarith only [mul_le_mul_of_nonneg_right (neg_le_abs (z j)) (hx.pos i).le,hb,hu]
    rw [ite_eq_right hi,sub_zero]
    by_cases hj : m = j
    · subst m
      have he := (height_le (interior_subset hz.inside) j).trans hz.cap.le
      linarith only [mul_le_mul he hx.third (hx.pos j).le (by norm_num),hu]
    linarith only [mul_le_mul (hz.rest m hi hj hw) (hx.high m hw) (hx.pos m).le hs.le,ha]
  have ht := Finset.sum_le_sum (s:=Finset.univ) fun m _ ↦ h m
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at ht
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at ht
  change height p z ⬝ᵥ x - _ + _ ≤ _
  unfold dotProduct core
  linarith only [ht,hb]

end Hinge

end Prism
end PMix.Fixed
