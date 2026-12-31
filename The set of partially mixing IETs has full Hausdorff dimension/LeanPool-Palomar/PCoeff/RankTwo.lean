module

public import PCoeff.MistSums
public import PCoeff.MosaicMissed
public import PCoeff.ShapeFlip

/-! # The two rows have the same total head length -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}


theorem split_head (hd : 0 ≤ d) (hg : MeasurableSet G) (A : List (Fin k))
    (x : Fin k → ℝ) (i : Fin k) :
    headMass G A x i d + share G (inset A x i (-d)) = share G (piece A x i) := by
  have hd' : |(-d)| = d := by rw [abs_neg,abs_of_nonneg hd]
  have he : G ∩ frontPart A x i d ∪ G ∩ inset A x i (-d) = G ∩ piece A x i := by
    rw [← inter_union_distrib_left]
    congr 1
    ext y
    simp only [frontPart,piece,inset,hd',mem_union,mem_inter_iff,mem_Ico,mem_Iio]
    rcases lt_or_ge y (position A x i+d) with h|h
    · simp [h,h.not_ge]
    simp [h,h.not_gt,show position A x i ≤ y by linarith]
  have ha : Disjoint (G ∩ frontPart A x i d) (G ∩ inset A x i (-d)) := by
    rw [Set.disjoint_left]
    intro t h h'
    have hh : position A x i + |(-d)| ≤ t := h'.2.1
    rw [hd'] at hh
    exact hh.not_gt h.2.2
  have hf : volume (G ∩ frontPart A x i d ∪ G ∩ inset A x i (-d)) ≠ ∞ := by
    rw [he]; exact piece_finite G i _ _
  rw [headMass,share,share,← measureReal_union ha (hg.inter measurableSet_Ico)
    (measure_ne_top_of_subset subset_union_left hf)
    (measure_ne_top_of_subset subset_union_right hf),he]
  rfl

theorem both_rows (hp : p.Valid) (hx : ∀ i, 0 < x i) (hd : 0 ≤ d)
    (f : Fin k → ℝ) :
    heads (good p x f (-d)) p.top x d = heads (good p x f (-d)) p.bottom x d := by
  let G := good p x f (-d)
  have hs (q : Rows (Fin k)) (hq : q.Valid) :
      heads G q.top x d + ∑ i, share G (inset q.top x i (-d)) = share G (base x) := by
    rw [heads,← Finset.sum_add_distrib,← Mosaic.top_share hq hx (meas_good ..)]
    exact Finset.sum_congr rfl fun i _ ↦ split_head hd (meas_good ..) q.top x i
  apply add_right_cancel
    (b:=∑ i, share G (inset p.top x i (-d)))
  rw [hs p hp,Finset.sum_congr rfl (fun i _ ↦ internal_share (v:=f) (s:=-d) hp hx i)]
  exact (hs _ (Prism.Shape.valid_turn hp)).symm

end RankBand

end PMix.Fixed
