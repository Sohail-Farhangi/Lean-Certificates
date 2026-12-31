module

public import PCoeff.GleamTip
public import PCoeff.GleamExclude
public import PCoeff.GleamShrink

/-! # Two separated fan signals force a long intervening path -/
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

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}


variable {Q : ℝ}

structure Signal (p : Rows (Fin k)) (w j : Fin k) (u Q : ℝ) (x : Fin k → ℝ) : Prop where
  last : ∃ i, Ends p w i
  quiet : x ∉ Hazard.alarm p (Hazard.rangeAt Q u) (Hazard.thin u)
  base : ∀ m, x j ≤ x m
  narrow : ∀ m, m ≠ j → x j ≤ Hazard.thin u * x m
  fence : Strand.fence j w u x
  cut : x j < 2*u*x w
  wide : ∀ m, m ≠ w → x m < x w

theorem signal_apart (h : Walk p l q) (hw : Widths l x X) (hl : l ≠ [])
    (hu : 0 < u) (hs : Signal p w j u Q x) (ht : Signal q m n u Q X) (hi : Initial l m) :
    Hazard.rangeAt Q u < Speed.length l := by
  obtain ⟨_,he⟩ := hs.last
  obtain ⟨o,ho,hh⟩ := must_shrink h hw he hi hl
  by_contra! hr
  apply hs.quiet
  apply last_victory h hw (sq_nonneg _) hr _ ht.narrow
  have hf := hs.fence o ho
  apply lt_of_lt_of_le _ (hs.base n)
  have hg : 2*u*X m ≤ 2*u*x o := mul_le_mul_of_nonneg_left hh (by positivity)
  exact (ht.cut.trans_le hg).trans (by nlinarith only [hf,mul_pos hu (hw.positive o)])

theorem signal_of (L : Fan p i j w) (hk : 3 ≤ k) (hx : ∀ m, 0 < x m)
    (hz : z ∈ interior (cone p)) (hu : u ∈ Ioo (0:ℝ) 1)
    (hs : (x,z) ∈ spark p i j w δ Q u) : Signal p w j u Q x := by
  refine ⟨?_,hs.2.2.2,spark_min hs,spark_bound L hk hx hz hu hs,hs.2.1.1,
    spark_tip L hk hx hz hu.1 hs,spark_largest L hk hx hz hu.1 hs⟩
  obtain ⟨A,hA⟩ := L.top
  obtain ⟨B,hB⟩ := L.bottom
  exact ⟨i,.top,A,B++[w],by cases p; simp [orient] at hA hB ⊢; simp [hA,hB]⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
