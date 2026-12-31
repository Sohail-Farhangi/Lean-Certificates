module

public import PCoeff.TraverseWide

/-! # Exact linear transition widths on a split section -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}


def edgeWidth (w : Fin k) (x : Fin k → ℝ) (i j : Fin k) :=
  if i = w then
    if j = w then 2*x w - ∑ o, x o else x j
  else if j = w then x i else 0

theorem Wide.self (h : Wide p w x d) :
    volume.real (piece p.bottom x w ∩ piece p.top x w) = 2*x w - ∑ o, x o := by
  have he : piece p.bottom x w ∩ piece p.top x w = Ico (position p.top x w) (x w) := by
    have ht := position_nonneg p.top w h.pos
    rw [piece,piece,h.rail.start_eq,zero_add]
    exact Ico_inter_Ico.trans (by rw [max_eq_right ht,min_eq_left (le_add_of_nonneg_left ht)])
  rw [he,measureReal_def,Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr h.space),
    ← h.rail.last_eq x]
  ring

theorem Wide.price (h : Wide p w x d) (i j : Fin k) :
    volume.real (cross p x i j) = edgeWidth w x i j := by
  by_cases hi : i = w
  · subst i
    rw [cross_volume h.rail.ok h.pos,edgeWidth,ite_eq_left rfl]
    by_cases hj : j = w
    · subst j; rw [ite_eq_left rfl,h.self]
    rw [ite_eq_right hj,inter_eq_self_of_subset_right (h.out hj),part_length _ h.pos]
  rw [edgeWidth,ite_eq_right hi]
  by_cases hj : j = w
  · subst j
    rw [ite_eq_left rfl,cross_volume h.rail.ok h.pos,inter_eq_self_of_subset_left (h.into hi),
      part_length _ h.pos]
  have he : cross p x i j = ∅ := Set.eq_empty_of_forall_notMem fun _ ha ↦
    (via_rail h.rail h.pos h.space ha).elim hi hj
  rw [ite_eq_right hj,he,measureReal_empty]

end Traverse
end PMix.Fixed
