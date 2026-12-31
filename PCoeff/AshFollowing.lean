module

public import PCoeff.AshFind

/-! # Passing to a third rival -/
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
namespace Ash
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier


namespace Survey
variable (c₀ : Survey T H x z f d R u)
include c₀

theorem expose (hb : 2*R*(wallRate T*u) < 1)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hi : Pier.lit (height q (undo M z)) i d R)
    (hj : Pier.lit (height q (undo M z)) j d R)
    (hl : 6*d ≤ y i) (hj' : d ≤ y j) (hne : i ≠ j)
    (hq : q = orient σ (A++[i]) (B++i::(U++C))) (hU : j ∈ U)
    (ha : 2*d ≤ spanLen C y) :
    ∃ r l Y, Walk q l r ∧ Widths l y Y ∧ y i ≤ Y i + 2*d ∧ y j = Y j ∧
      nearby r Y (height r (undo l (undo M z))) d R := by
  have hp := c₀.pos
  obtain ⟨D,m,V,rfl,hm,hmu,hm',_,hV⟩ := c₀.find h hw hi
    (by linarith only [hp,hl]) hq ha
  have hq' : q = orient σ (A++[i]) (B++i::(((U++D)++[m])++V)) := by
    simpa only [List.append_assoc] using hq
  have h₁ := h.valid T.standard.1
  obtain ⟨_,Y,h',hw',he,hY⟩ := steer h₁ (h.width_iff.mp hw).1 hq'
    (by linarith only [hp,hl,hV])
  refine ⟨_,_,Y,h',hw',by linarith only [he,hV],(hY _ hne.symm).symm,m,i,?_,
    by rwa [hY _ hm.symm],?_⟩
  · exact Ends.swap ⟨σ,A,B++i::(V++(U++D)),by simp [List.append_assoc]⟩
  have hv := undo_cone h T.standard.1 (source_base T.cut T.standard
    c₀.entrance.tall).1
  have hh := height_mono h' h₁ hv
  have hR := c₀.large
  rw [← undo_append h h']
  apply c₀.third hb (h.append h') (widen h hw h' hw') (i:=i) (j:=j) _ _ hne hm.symm
    (by rintro rfl; contradiction) (by linarith only [he,hV,hl,hp])
    (by rwa [hY _ hne.symm]) (by rwa [hY _ hm.symm])
  · rw [undo_append h h']
    exact brighter hp.le hR (hh i) hi
  rw [undo_append h h']
  exact brighter hp.le hR (hh j) hj

theorem following (hb : 2*R*(wallRate T*u) < 1)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hi : Pier.lit (height q (undo M z)) i d R) (hl : 12*d ≤ y i)
    (h' : Walk q l r) (hw' : Widths l y Y) (hn : l ≠ [])
    (hj : Pier.lit (height r (undo l (undo M z))) j d R)
    (he : y i ≤ Y i + Y j + 2*d) (hj' : d ≤ Y j) (hne : i ≠ j)
    (hA : Pier.lit (height q (undo M z)) j d R → ¬ nearby q y (height q (undo M z)) d R)
    (hq : r = orient σ (A++[i]) (B++i::(U++C))) (hU : j ∈ U)
    (ha : Y i ≤ spanLen C Y + 4*d) :
    Saved q y (undo M z) i d R := by
  have hp := c₀.pos
  have hR := c₀.large
  have h₀ := h.valid T.standard.1
  have hv := undo_cone h T.standard.1 (source_base T.cut T.standard
    c₀.entrance.tall).1
  have hi' := brighter hp.le hR (height_mono h' h₀ hv i) hi
  rcases lt_or_ge (Y i) (6*d) with hs|hs
  · refine released h' hw' h₀ hv hp.le hR hn hi' hj
      (by linarith only [hp,hl,he]) ?_
    exact fun hc ↦ hs.not_ge (hc.wide i (by linarith only [hl,hp]))
  have hl' := h.append h'
  have hw'' := widen h hw h' hw'
  rw [← undo_append h h'] at hi' hj
  obtain ⟨p,N,X,hN,hX,h₁,h₂,h₃⟩ := c₀.expose hb hl' hw'' hi' hj hs hj' hne hq hU
    (by linarith only [ha,hs,hp])
  rw [undo_append h h'] at hi' hj h₃
  have hh := height_mono hN (h'.valid h₀) (undo_cone h' h₀ hv)
  rw [← undo_append h' hN] at h₃
  have hj'' : Pier.lit (height p (undo (l++N) (undo M z))) j d R := by
    rw [undo_append h' hN]
    exact brighter hp.le hR (hh j) hj
  refine Pier.split (h'.append hN) (widen h' hw' hN hX) h₀ hv hp.le hR
    (by simp [hn]) ?_ hj'' (by linarith only [he,h₁,h₂,hl,hp])
    (fun hc ↦ ⟨hA (hc.mark _ hj''),h₃⟩)
  rw [undo_append h' hN]
  exact brighter hp.le hR (hh i) hi'

end Survey

end Ash

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
