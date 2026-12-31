module

public import PCoeff.GleamLimits

/-! # Finiteness of the whole fan event on the width gauge -/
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


theorem Settle.finite (h : Settle p i j w Y₀) (L : Fan p i j w)
    (hk : 2 ≤ k) (ho : (interior (cone p)).Nonempty) (hu : u ∈ Ioo (0:ℝ) 1) :
    volume (Y₀ u) ≠ ∞ := by
  have hs : Y₀ u ⊆ ⋃ m ∈ Finset.range (steps u + 1), diced i Y₀ (point u m) u := by
    intro y hy
    obtain ⟨m,hn,hm⟩ := point_first hu (h.span _ hu.1 y hy).1 (h.span _ hu.1 y hy).2
    exact mem_iUnion₂.mpr ⟨m,hn,hy,hm⟩
  apply ne_top_of_le_ne_top _ ((measure_mono hs).trans (measure_biUnion_finset_le _ _))
  exact ENNReal.sum_ne_top.mpr fun m _ ↦
    h.finite_diced L hk ho hu.1 (mul_pos hu.1 (by positivity))

theorem globe_finite (L : Fan p i j w) (hk : 3 ≤ k) (ho : (interior (cone p)).Nonempty)
    (hu : u ∈ Ioo (0:ℝ) 1) : volume (globe p i j w u) ≠ ∞ :=
  (fan_sandwich L hk ho zero_lt_one (globe_meas p i j w) (lamp_le p i j w 1)
    (fun _ ↦ Subset.rfl)).finite L (by omega) ho hu

end Strand

end Hinge

end Prism
end PMix.Fixed
