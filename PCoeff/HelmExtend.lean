module

public import PCoeff.HelmAny
public import PCoeff.ShaleInside

/-! # Any wide column extends inside the same return block -/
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
namespace Helm
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}


theorem extend (hx : x ∈ slice T.R) (hz : z ∈ source T.row T.L)
    (hf : Short H f) (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hi : height q (undo M z) i ≤ height T.row z ⬝ᵥ f) :
    ∃ N, Walk q N T.row ∧ Widths N y ((den H x)⁻¹ • x) ∧ M++N = spell H := by
  have hg := T.cut.loop H
  have hv := unscaled T.cut hx H
  have hn : M.length < (spell H).length := by
    by_contra! hle
    obtain ⟨L,he,hm⟩ := hg.rest h hv hw hle
    rw [he,undo_append hg hm] at hi
    exact (hf z hz i).not_ge ((height_mono hm T.standard.1
      (undo_cone hg T.standard.1 (source_base T.cut T.standard hz).1) i).trans hi)
  obtain ⟨N,he,hm⟩ := h.rest hg hw hv hn.le
  refine ⟨N,hm,hm.width_iff.mpr ⟨(hg.width_iff.mp hv).1,?_⟩,he.symm⟩
  have h₁ := (hg.width_iff.mp hv).2
  rw [he,product_append,← mulVec_mulVec] at h₁
  have h₂ := congrArg (undo M) ((h.width_iff.mp hw).2.symm.trans h₁)
  rwa [cancel' h,cancel' h] at h₂

end Helm

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
