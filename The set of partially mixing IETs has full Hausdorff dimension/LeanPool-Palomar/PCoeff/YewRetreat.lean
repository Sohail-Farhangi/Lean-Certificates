module

public import PCoeff.YewGain

/-! # Retreat preserves the original letter -/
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
namespace Yew
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier

open Ash
variable {wn : ℕ → ℝ}

open Elm

theorem retreat (h : Walk q l r) (hw : Widths l y Y) (hq : q.Valid)
    (hv : v ∈ cone q) (hd : 0 ≤ d) (hR : 0 ≤ R)
    (hi : Pier.lit (height q v) i d R) (hy : y i ≤ 4*Y i)
    (hh : Ends r i j) (he : i ≠ j) (hl : d ≤ y j) (ht : Y i < Y j)
    (ha : ¬ rival q i d y) : Gain q y v i d R := by
  obtain ⟨e,p,hs,h₁,h₂⟩ := hh.swap.move (h.valid hq) he.symm
  rw [← h₂,← h₁] at ht
  obtain ⟨X,hX,h₃⟩ := advance hs (h.width_iff.mp hw).1 ht
  have h' : Walk r [e] p := .cons hs (.nil _)
  have hc := h.append h'
  have hx := widen h hw h' hX
  have hm := height_mono hc hq hv
  rw [h₂] at h₃
  refine ⟨p,_,X,i,hc,hx,by simp,?_,by rwa [h₃],brighter hd hR (hm i) hi,Bend.self ..⟩
  have hg := dwindles hx hd hR hm
  rcases hg.eq_or_lt with hg'|hg'
  · have h₄ := keep hx hd hR hm hg'.ge
    apply reserved hg (away_of_free ha hi) ha
    obtain ⟨m,_,h₅⟩ := hs.carries
    rw [h₁] at h₅
    exact ⟨j,m,he.symm,h₅,h₄.broad _ hl⟩
  exact lower_level hg'

end Yew

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
