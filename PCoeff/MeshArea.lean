module

public import PCoeff.TrailBasin

/-! # The residual linear functional at the slit scale -/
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

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}


def rates (p : Rows (Fin k)) (i j w : Fin k) (s : ℝ) (z : Fin k → ℝ) (m : Fin k) :=
  if m = w then 0 else if m = i then -z j else
    if m = j then height p (pinch i w s z) j else height p z m

def fee (p : Rows (Fin k)) (i j w : Fin k) (s : ℝ) (x z : Fin k → ℝ) :=
  rates p i j w s z ⬝ᵥ x

def basisFee (i w : Fin k) (x z : Fin k → ℝ) := 2 * x w * z i

theorem pinch_quiet (L : Fan p i j w) (hi : m ≠ i) (hj : m ≠ j) (hw : m ≠ w)
    (s : ℝ) (z : Fin k → ℝ) :
    height p (pinch i w s z) m = s * height p z m := by
  change row p _ _ = _
  rw [pinch_eq,map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul]
  change s * height p z m + (1-s) * height p _ m = _
  rw [L.idle hi hj hw,mul_zero,add_zero]

theorem area_term (L : Fan p i j w) (ha : 0 < a) (x z : Fin k → ℝ) (u : ℝ) (m : Fin k) :
    height p (pinch i w (u/a) z) m * stretch j w a u x m =
    ((if m = w then 2*x w*z i else 0) - (if m = i then a*x i*z w else 0)) +
      u*(rates p i j w (u/a) z m * x m) := by
  rw [stretch_at]
  by_cases hw : m = w
  · subst m
    rw [L.toLoop.height_w,pinch_at]
    simp [rates,ratios,L.ne.symm,mul_comm]
  by_cases hi : m = i
  · subst m
    rw [L.height_i,pinch_at,pinch_at]
    simp only [ratios,rates,hw,L.apart.1,L.apart.1.symm,L.apart.2.symm,
      Finset.mem_insert,Finset.mem_singleton,↓reduceIte,or_true,or_self]
    field_simp
    ring
  by_cases hj : m = j
  · subst m
    simp [rates,ratios,hw,hi]
    ring
  rw [pinch_quiet L hi hj hw]
  simp only [rates,ratios,hw,hi,hj,↓reduceIte,sub_zero,zero_add]
  field_simp

theorem area_balance (L : Fan p i j w) (ha : 0 < a) (x z : Fin k → ℝ) (u : ℝ) :
    height p (pinch i w (u/a) z) ⬝ᵥ stretch j w a u x =
      basisFee i w x z - a*x i*z w + u*fee p i j w (u/a) x z := by
  simp only [dotProduct,area_term L ha,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
  rfl

end Strand

end Hinge

end Prism
end PMix.Fixed
