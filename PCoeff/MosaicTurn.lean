module

public import PCoeff.MosaicStart

/-! # Marked turns for every still unpromoted label survive a sweep -/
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


theorem turn_next (hx : ∀ i, 0 < x i) (hd : d ≤ x w)
    (hj : j ∈ L) (ha : a ∈ Ico 0 d) :
    turn p (product ℝ l *ᵥ x) (product ℝ l *ᵥ v) d j a ↔ turn p x v d j a := by
  have hj' : j ∈ L++[w] := List.mem_append_left _ hj
  have hw : j ≠ w := fun he ↦
    (List.nodup_cons.mp h.suffix).2.disjoint hj (by simp [he])
  have ht : position p.top x j + a ∈ Ico (tip p.top x i) (∑ j, x j) :=
    ⟨(h.promoted hx hj').trans (le_add_of_nonneg_right ha.1),(h.rail.entry hx hd ha j).2⟩
  unfold turn
  rw [h.front,ite_eq_left hj',h.head,add_right_comm _ (spanLen _ x)]
  apply h.move_start hx ht (h.rail.exit hx hd ha hw)
  rw [mulVec_add,h.column,ite_eq_left hj',one_smul,add_assoc]

theorem loss_turn (hx : ∀ i, 0 < x i) (hd : d ≤ x w)
    (ha : a ∈ Ico (x i) d) :
    position p.top x i + a + spanLen (L++[w]) x ∈
      good p (product ℝ l *ᵥ x) (product ℝ l *ᵥ v) (-d) ↔ turn p x v d i a := by
  have hv : a ∈ Ico 0 d := ⟨(hx i).le.trans ha.1,ha.2⟩
  have hh : 0 ≤ d := hv.1.trans hv.2.le
  have ht : position p.top x i + a ∈ Ico (tip p.top x i) (∑ j, x j) :=
    ⟨add_le_add_right ha.1 _,(h.rail.entry hx hd hv i).2⟩
  have hb := h.rail.exit hx hd hv h.win_ne.symm
  have hw : Widths l (product ℝ l *ᵥ x) x := h.walk.width_iff.mpr ⟨hx,rfl⟩
  have hm := h.rail.ok.iet_mem hw.positive (h.inside hx ht)
  rw [h.advance hx ht] at hm
  have hj := h.shift x
  unfold Rows.jump at hj
  have he : position p.top x i + a + spanLen (L++[w]) x - d =
      position p.bottom x i + a - d := by linarith only [hj]
  simp only [good,Set.mem_ofPred_eq,Edge.first,Edge.last,neg_neg,max_eq_right (neg_nonpos.mpr hh),
    max_eq_left hh,sub_zero,he,hm,h.walk.base_subset h.rail.ok hw hb,true_and]
  unfold turn
  exact h.move_start (v := v + atom i) (z := product ℝ l *ᵥ v) hx ht hb (by
    rw [mulVec_add,h.column,ite_eq_right (List.nodup_cons.mp h.suffix).1,zero_smul,add_zero])

end Sweep

end Mosaic

end PMix.Fixed
