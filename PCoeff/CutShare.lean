module

public import PCoeff.CutReflect

/-! # Full decomposition of the change in success mass -/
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

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


theorem split_share {A B : Set ℝ} (hg : MeasurableSet G) (ha : volume (G ∩ A) ≠ ∞)
    (hb : B ⊆ A) (hm : MeasurableSet B) :
    share G A = share G (A \ B) + share G B := by
  have hh := Set.sdiff_union_of_subset hb
  have he : G ∩ (A \ B) ∪ G ∩ B = G ∩ A := by rw [← inter_union_distrib_left,hh]
  have hd : Disjoint (G ∩ (A \ B)) (G ∩ B) :=
    Set.disjoint_left.mpr (fun _ h h' ↦ h.2.2 h'.2)
  rw [← he] at ha
  rw [share,share,share,← measureReal_union hd (hg.inter hm)
    (measure_ne_top_of_subset subset_union_left ha)
    (measure_ne_top_of_subset subset_union_right ha),he]

theorem cut_share (he : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (f : Fin k → ℝ) (s : ℝ) :
    share (good p x f s) (off e x y) - share (good p x f s) (moved q e y) =
      share (good p x f s) (stump p e x y |s|) -
      share (good p x f s) (reflectedCut q e y |s|) := by
  have h₁ : volume (good p x f s ∩ off e x y) ≠ ∞ :=
    measure_ne_top_of_subset inter_subset_right (by simp [off])
  have h₂ : share (good p x f s) (off e x y \ stump p e x y |s|) =
      share (good p x f s) (moved q e y \ reflectedCut q e y |s|) := by
    rw [share,reflect_eq he hp hw,measureReal_def,measure_preimage_add_right]
    rfl
  have hm : MeasurableSet (reflectedCut q e y |s|) := front_meas ..
  have hl : reflectedCut q e y |s| ⊆ moved q e y := inter_subset_left
  rw [split_share (meas_good ..) h₁ (show stump p e x y |s| ⊆ off e x y from
      inter_subset_left) (stump_meas ..),
    split_share (A:=moved q e y) (meas_good p x f s) (piece_finite _ _ _ _) hl hm,h₂]
  ring

end RankBand

end PMix.Fixed
