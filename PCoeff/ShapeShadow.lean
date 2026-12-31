module

public import PCoeff.ShapeLast

/-! # Last support of any positive representation of an end label -/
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


theorem shadow (hp : p.Valid) (ht : p.top = A ++ [w]) (hx : ∀ j, 0 ≤ x j)
    (hc : 0 < c) (he : height p x = c • height p (Pi.single w 1))
    (hi : position p.top x i + x i = ∑ o, x o) (hi' : 0 < x i) :
    height p (Pi.single i 1) = height p (Pi.single w 1) := by
  have ht' := spanLen_full hp.1 (fun j ↦ (hp.2.2 j).1) x
  have hb' := spanLen_full hp.2.1 (fun j ↦ (hp.2.2 j).2) x
  have hb := keep hp ht hx hc he hi
  funext j
  have he' := congrFun he j
  rw [height_eq,Suspend.up,dn,Pi.smul_apply,smul_eq_mul] at he'
  rw [height_eq,Suspend.up,dn,end_step hp.1 hx (hp.2.2 i).1 hi' (hi.trans ht'.symm)
    (hp.2.2 j).1,end_step hp.2.1 hx (hp.2.2 i).2 hi' (hb.trans hb'.symm)
    (hp.2.2 j).2,ht',hb']
  rcases sign hp ht j with h|h
  · rw [h,mul_zero] at he'
    rw [h,show position p.top x j = position p.bottom x j by linarith,add_neg_cancel]
  have hu := end_prefix hp ht hx hc he h.2
  rw [h.1] at he'
  have hn : position p.top x j ≠ ∑ o, x o := by linarith
  rw [ite_eq_right hn,ite_eq_left hu,zero_add,h.1]

end Shape

end Prism
end PMix.Fixed
