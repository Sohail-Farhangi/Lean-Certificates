module

public import PCoeff.PierFind
public import PCoeff.PierInherit

/-! # A second short sweep brings a low broad opponent to the end -/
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
namespace Pier
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

namespace Cruise
variable (c₀ : Cruise T H x z f d R R' a K u)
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
  have hp := c₀.main.check.pos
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
    c₀.main.check.entrance.tall).1
  have hh := height_mono h' h₁ hv
  have hR := zero_le_one.trans c₀.large
  rw [← undo_append h h']
  apply c₀.third hb (h.append h') (widen h hw h' hw') (i:=i) (j:=j) _ _ hne hm.symm
    (by rintro rfl; contradiction) (by linarith only [he,hV,hl,hp])
    (by rwa [hY _ hne.symm]) (by rwa [hY _ hm.symm])
  · rw [undo_append h h']
    exact brighter hp.le hR (hh i) hi
  rw [undo_append h h']
  exact brighter hp.le hR (hh j) hj

end Cruise

end Pier

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
