module

public import PCoeff.CircuitFenceLower
public import PCoeff.TorchCouple

/-! # A complete row of elevated labels absorbs the remaining allowance -/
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
open Mosaic PMix.Fixed.Prism.Hinge.Thread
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

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Defect Peak PMix.Window
variable {π : Equiv.Perm (Fin k)} {T : Shining π} {g : ℝ}


open Peak.Channeled.Spot Peak.Channeled

variable {H : Block T.row T.L T.R 1} {f b' : Fin k → ℝ}

open Riding.Sea RankBand Traverse
variable {τ : ℝ}

variable {δ' R' : ℝ}

open Basin.Moor
variable {W : List (Fin k)}


namespace Bay
variable {D₁ : List (Fin k)}

open Harbor Flint
namespace Torch
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier
variable {D F₀' : ℝ}

open Riding.Wake
variable {A₀ J₀ : ℕ} {b₁ c₁ h₁ : ℝ}

open Cape Riding.Rill PMix.SectionMap Radial.Upper

open Gulf
variable {F₁ F₂ : ℝ → Set (Joint k)} {P₁ P₂ : Set (ℝ × Joint k)} {C₁ : ℝ}

open Swell
variable {F₁' : ℝ} {m₁ n₁ : ℕ}

open Riding.Spray
variable {d₁ : ℝ}

open Gate.Deck
variable {d₂ A₁ G₁ T₁ H₁ : ℝ}

open Spark
variable {u₁ u₂ : ℝ} {v₁ v₂ : Space k}

open Ember Glow
variable {κ : ℝ}

open Flare
variable {B' F' : ℝ}

theorem rear (hk : 4 ≤ k) (hr : Solitary T.row) (he : Entrance T x z)
    (hu : 0 ≤ u) (hf : Above T.row x z f (1-u))
    (hs : d = |T.row.jump x ⬝ᵥ f|) (hd : 0 < d)
    (h : Walk T.row M q) (hw : Widths M x y) (hij : i ≠ j) (hy : d ≤ y i)
    (hi : i ∉ W) (hj : j ∉ W) (hn : W.Nodup)
    (hv : ∀ m ∈ W, height q (undo M z) i ≤ wing σ q (undo M z) m)
    (hg : |q.jump y i| = spanLen W y) (hl : spanLen W y ≤ d) :
    min (height q (undo M z) i) (wing σ q (undo M z) j) *
      min (y j) d ≤ wallRate T*u := by
  have hz := source_base T.cut T.standard he.tall
  have hz' : product ℝ M *ᵥ undo M z ∈ cone T.row := by rw [cancel h]; exact hz.1
  have ht : ∀ i, height T.row (product ℝ M *ᵥ undo M z) i ≤ 1 := by
    rw [cancel h]
    exact fun m ↦ (height_le hz.1 m).trans_eq hz.2
  subst d
  have hc := (Coil.funded hk T.standard hr T.standard hw.positive he.ind he.pos
    (abs_pos.mp hd) f).1
  have hm := (le_add_of_nonneg_left hd.le).trans (rate_bound he hu hf rfl)
  have hb : |q.jump y i| ≤ ∑ m ∈ W.toFinset, min (y m) |T.row.jump x ⬝ᵥ f| := by
    rw [hg,spanLen,← List.sum_toFinset _ hn]
    apply le_of_eq
    refine Finset.sum_congr rfl fun m h₁ ↦ (min_eq_left ?_).symm
    rw [spanLen,← List.sum_toFinset _ hn] at hl
    exact (Finset.single_le_sum (fun j _ ↦ ((h.width_iff.mp hw).1 j).le) h₁).trans hl
  cases σ
  · exact (Circuit.fence_lower h T.standard.1 hw hz' ht hc hij hy W.toFinset
      (by simpa using hi) (by simpa using hj)
      (fun m h₁ ↦ hv m (List.mem_toFinset.mp h₁)) hb).trans hm
  exact (Circuit.fenced h T.standard.1 hw hz' ht hc hij hy W.toFinset
    (by simpa using hi) (by simpa using hj)
    (fun m h₁ ↦ hv m (List.mem_toFinset.mp h₁)) hb).trans hm

end Torch

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
