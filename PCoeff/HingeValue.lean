module

public import PCoeff.HingeMass

/-! # Area of the two basic periods from the endpoint formula -/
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


open Mosaic

def cell (p : Rows (Fin k)) (w : Fin k) (x : Fin k → ℝ) := piece p.top x w

theorem Loop.prefix (L : Loop p i w) (hx : ∀ m, 0 < x m) (hw : x i ≤ x w)
    (j : Fin k) :
    mass (cell p w x) (tip p.bottom x j) - mass (cell p w x) (tip p.top x j) =
      (if j = i then x w else 0) - (if j = w then x i else 0) := by
  have ht := L.top_end x
  have hb := L.bot_end x
  have hl := L.link x
  have hj := L.jump x
  have hu := L.ne
  have ha := position_nonneg p.top w hx
  unfold Rows.jump at hj
  have he : mass (cell p w x) (tip p.top x w) = x w := by
    rw [cell,piece,tip,clip_mass ha (le_add_of_nonneg_right (hx _).le) le_rfl,add_sub_cancel_left]
  have h₀ : mass (cell p w x) (tip p.bottom x i) = x w := by rwa [hb,← ht]
  by_cases h : j = i
  · subst j
    rw [h₀,ite_eq_left rfl,ite_eq_right hu,cell,piece,early (L.others hx hu)]
  by_cases h' : j = w
  · subst j
    rw [he,ite_eq_right h,ite_eq_left rfl,cell,piece,clip_mass ha]
    all_goals unfold tip at *; linarith [hx i]
  rw [ite_eq_right h,ite_eq_right h',cell,piece,early (L.others hx h'),
    early ((L.others' hx h' h).trans (by linarith only [hj,hx i]))]

theorem Loop.weight (L : Loop p i w) (hx : ∀ m, 0 < x m) (hw : x i ≤ x w)
    (z : Fin k → ℝ) :
    Edge.weight p x z (cell p w x) = x w * z i - x i * z w := by
  rw [weight_formula L.valid hx (show MeasurableSet (cell p w x) from measurableSet_Ico) z]
  simp_rw [L.prefix hx hw,mul_sub]
  rw [Finset.sum_sub_distrib]
  simp [mul_ite,mul_comm]

end Hinge

end Prism
end PMix.Fixed
