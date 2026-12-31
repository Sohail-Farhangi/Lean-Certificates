module

public import PCoeff.SpindleDistinct
public import PCoeff.SpindleBill

/-! # The two lifted strips occupy independent parts of a boundary sweep -/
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


namespace Spindle
open Prism

open Harbor Tide Traverse Traverse.Region
variable {M N : ℕ} {S : Set ℝ}


variable {g : ℝ} {A₀ B₀ F : Set ℝ} {m₁ m₂ : ℕ}


def stage (p q : Rows (Fin k)) (x y : Fin k → ℝ) (d : ℝ)
    (φ : Fin k → ℕ) (i : Fin k) :=
  (p.iet x)^[φ i] '' frontPart q.top y i d

theorem stages (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hr : Report p q l x y z K |s|)
    (hij : i ≠ j) (hh : rim p x f s ≤ |s|) (hg : 0 < g)
    (ht : ∀ w, w = i ∨ w = j → ∀ a ∈ frontPart q.top y w |s|,
      b ≤ a ∧ a < b + g ∧ StringAt q y i g a n) :
    ((n*(itinerary l i).length:ℕ):ℝ) * (min (y i) |s| + min (y j) |s| - |s|) ≤
      volumeLoss p x f s := by
  unfold Report at hr
  choose φ hφ hsz _ using hr
  let S := stage p q x y |s| φ
  have hs (w) : MeasurableSet (S w) ∧ volume.real (S w) = min (y w) |s| := by
    have hh' := raw_portion (S:=frontPart q.top y w |s|) h hp hw (hφ w) inter_subset_left (front_meas q.top y w |s|)
    rw [front_volume ((h.width_iff.mp hw).1 w).le (abs_nonneg _)] at hh'
    exact hh'
  have hd : Disjoint (S i) (S j) :=
    (h.level_disjoint hp hw (hφ i) (hφ j) (fun h ↦ hij (congrArg Prod.fst h))).mono
      (image_mono inter_subset_left) (image_mono inter_subset_left)
  have hl (w) : S w ⊆ near p x |s| := image_subset_iff.mpr (fun _ ha ↦ hsz w _ ha)
  have he : volume.real (S i ∪ S j) = min (y i) |s| + min (y j) |s| := by
    have hf (w) := measure_ne_top_of_subset ((hl w).trans (near_sub hp hw.positive _))
      (finite_base x)
    rw [measureReal_union hd (hs j).1 (hf _) (hf _),(hs i).2,(hs j).2]
  rw [← he]
  refine bill hp hw.positive ((hs i).1.union (hs j).1) (union_subset (hl i) (hl j)) ?_ hh
  have loc (a) (ha : a ∈ S i ∪ S j) :
      ∃ w, (w = i ∨ w = j) ∧ a ∈ S w :=
    ha.elim (fun hx ↦ ⟨_,.inl rfl,hx⟩) (fun hx ↦ ⟨_,.inr rfl,hx⟩)
  intro a ha m hm hm' hu
  obtain ⟨w,hw₀,v,hv,rfl⟩ := loc _ ha
  obtain ⟨o,ho,u,hu',he'⟩ := loc _ hu
  have hv' := ht w hw₀ v hv
  have hu₀ := ht o ho u hu'
  exact distinct h hp hw hv.1 hu'.1 (hφ w) (hφ o) (fun hh ↦ congrArg φ hh)
    hu₀.2.2 hg (hv'.2.1.trans_le (by gcongr; exact hu₀.1)) hm hm'.le he'.symm

end Spindle
end RankBand
end PMix.Fixed
