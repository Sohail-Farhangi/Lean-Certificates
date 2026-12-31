module

public import PCoeff.TraverseCross

/-! # Every allowed transition has a uniformly large domain -/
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


open Mosaic

theorem part_length (A : List (Fin k)) (hx : ∀ i, 0 < x i) (i : Fin k) :
    volume.real (piece A x i) = x i := by
  rw [piece,measureReal_def,Real.volume_Ico,add_sub_cancel_left,ENNReal.toReal_ofReal (hx i).le]

structure Wide (p : Rows (Fin k)) (w : Fin k) (x : Fin k → ℝ) (d : ℝ) : Prop where
  rail : Rail p w
  pos : ∀ i, 0 < x i
  lower : ∀ i, d ≤ x i
  room : position p.top x w + d ≤ x w
  fee : 0 < d

namespace Wide
variable (H : Wide p w x d)
include H

theorem space : position p.top x w ≤ x w :=
  (le_add_of_nonneg_right H.fee.le).trans H.room

theorem out (hj : j ≠ w) : piece p.top x j ⊆ piece p.bottom x w := by
  intro t ht
  have h := H.rail.ok
  have ht' := piece_subset_base h.1 (fun i ↦ (h.2.2 i).1) H.pos j ht
  rw [piece,H.rail.start_eq,zero_add]
  refine ⟨ht'.1,?_⟩
  by_contra! he
  exact hj (piece_unique H.pos ht (on_rail H.rail H.pos ht' (H.space.trans he))
    (h.2.2 j).1 (h.2.2 w).1)

theorem into (hi : i ≠ w) : piece p.bottom x i ⊆ piece p.top x w := by
  intro t ht
  have h := H.rail.ok
  exact on_rail H.rail H.pos (piece_subset_base h.2.1 (fun j ↦ (h.2.2 j).2) H.pos i ht)
    (H.space.trans ((H.rail.bottom_le H.pos hi).trans ht.1))

theorem diagonal : d ≤ volume.real (piece p.bottom x w ∩ piece p.top x w) := by
  let D := position p.top x w
  have hd : 0 ≤ D := position_nonneg _ _ H.pos
  have he : Ico D (D+d) ⊆ piece p.bottom x w ∩ piece p.top x w := by
    intro t ht
    rw [piece,H.rail.start_eq,zero_add]
    exact ⟨⟨hd.trans ht.1,ht.2.trans_le H.room⟩,
      ht.1,ht.2.trans_le (add_le_add le_rfl (H.lower w))⟩
  have hm : volume.real (Ico D (D+d)) = d := by
    rw [measureReal_def,Real.volume_Ico,add_sub_cancel_left,ENNReal.toReal_ofReal H.fee.le]
  exact hm.ge.trans (measureReal_mono he (piece_finite _ _ _ _))

theorem bound (h : i = w ∨ j = w) : d ≤ volume.real (cross p x i j) := by
  rw [cross_volume H.rail.ok H.pos]
  rcases h with rfl|rfl
  · by_cases he : j = i
    · subst j; exact H.diagonal
    rw [inter_eq_self_of_subset_right (H.out he),part_length _ H.pos]
    exact H.lower _
  by_cases he : i = j
  · subst i; exact H.diagonal
  rw [inter_eq_self_of_subset_left (H.into he),part_length _ H.pos]
  exact H.lower _

end Wide

end Traverse
end PMix.Fixed
