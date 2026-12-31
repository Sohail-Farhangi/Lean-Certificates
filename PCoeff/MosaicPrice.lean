module

public import PCoeff.MosaicWrong
public import PCoeff.MosaicSum

/-! # Measuring one period by summation over small labels -/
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

variable {o : Fin k}


def mismatch (p : Rows (Fin k)) (o w : Fin k) (x : Fin k → ℝ) (i : Fin k) :=
  ∑ j, if j ≠ w ∧ keyRow p o w j ≠ keyRow p o w i then x j else 0

theorem share_label (hp : p.Valid) (hx : ∀ i, 0 < x i) (o w i j : Fin k) :
    share (wrong p o w i x) (piece p.top x j) =
      if j ≠ w ∧ keyRow p o w j ≠ keyRow p o w i then x j else 0 := by
  split
  next h =>
    have hs : piece p.top x j ⊆ wrong p o w i x := fun _ ht ↦ (wrong_iff hp hx ht _ _ _).mpr h
    rw [share,inter_eq_self_of_subset_right hs,piece,measureReal_def,Real.volume_Ico,
      add_sub_cancel_left,ENNReal.toReal_ofReal (hx j).le]
  next h =>
    have hs : wrong p o w i x ∩ piece p.top x j = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun _ ht ↦ h ((wrong_iff hp hx ht.2 _ _ _).mp ht.1)
    rw [share,hs,measureReal_empty]

theorem measure_pattern (h : Rail p w) (hx : ∀ i, 0 < x i) (o i : Fin k) :
    share (wrong p o w i x) (Ico 0 (period p w x)) = mismatch p o w x i := by
  let G := wrong p o w i x
  have ht := telescope p.top h.ok.1 x x (fun a _ ↦ mass G a) 0 0
  have hu : p.top.toFinset = Finset.univ := by ext j; simp [(h.ok.2.2 j).1]
  simp only [zero_add,hu,spanLen_full h.ok.1 (fun j ↦ (h.ok.2.2 j).1),mass_zero,sub_zero] at ht
  have he : share G (Ico 0 (period p w x)) = mass G (∑ j, x j) := by
    have hs : G ⊆ Ico 0 (period p w x) := h.wrong_sub hx _ _
    have hb : G ⊆ Ico 0 (∑ j, x j) :=
      hs.trans (Ico_subset_Ico le_rfl ((le_add_of_nonneg_right (hx w).le).trans_eq (h.last_eq x)))
    rw [mass,share,share,inter_eq_self_of_subset_left hs,inter_eq_self_of_subset_left hb]
  rw [he,← ht,mismatch]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (mass_piece (meas_wrong p o w i x) hx p.top j).symm.trans (share_label h.ok hx o w i j)

end Mosaic

end PMix.Fixed
