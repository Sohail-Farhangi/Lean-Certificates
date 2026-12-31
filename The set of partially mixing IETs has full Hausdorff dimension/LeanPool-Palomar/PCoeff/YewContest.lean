module

public import PCoeff.YewFollowing
public import PCoeff.YewRetreat

/-! # The broad contest with its origin retained -/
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


variable (c₀ : Survey T H x z f d R u)
include c₀

theorem clears (hb : 2*R*(wallRate T*u) < 1)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hi : Pier.lit (height q (undo M z)) i d R) (hl : 12*d ≤ y i)
    (hq : q = orient σ (A++[i]) (B++i::((C++[j])++V))) (hne : i ≠ j)
    (hj : d ≤ y j) (ht : ∀ m ∈ V, y m < d) (hV : spanLen V y < 2*d)
    (ha : y i < spanLen ((C++[j])++V) y + 4*d)
    (hc : y j + spanLen V y < y i) :
    Gain q y (undo M z) i d R := by
  have hq' : q = orient σ (A++[i]) (B++i::(C++(j::V))) := by
    simpa only [List.append_assoc,List.singleton_append] using hq
  have hp := c₀.pos
  have h₀ := h.valid T.standard.1
  have hy := (h.width_iff.mp hw).1
  have hx : spanLen (j::V) y = y j + spanLen V y := by simp [spanLen]
  obtain ⟨_,Y,h',hw',he,hY⟩ := steer h₀ hy hq' (hx.trans_lt hc)
  have hv := undo_cone h T.standard.1 (source_base T.cut T.standard
    c₀.entrance.tall).1
  have hh := inherit_height h' h₀ hv (show j ∈ j::V by simp)
  have hj' := light hp.le (c₀.large) hh hi
  have hYj := hY _ hne.symm
  rw [hx] at he
  refine Yew.following c₀ hb h hw hi hl h' hw' (by simp [arrows]) (gets List.mem_cons_self) hj'
    (by linarith only [he,hYj,hV]) (hj.trans_eq hYj.symm) hne
    (Pier.initial hq ht hi) (U:=j::V) (C:=C) rfl List.mem_cons_self ?_
  have hn := Cliff.omitted h₀ hq'
  have hh' : spanLen C y = spanLen C Y :=
    spanLen_congr fun m hm ↦ (hY _ (by rintro rfl; exact hn (List.mem_append_left _ hm))).symm
  rw [← hh']
  have hr : spanLen ((C++[j])++V) y = spanLen C y + y j + spanLen V y := by
    simp [spanLen,add_assoc]
  linarith only [ha,he,hr]

theorem beaten
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hi : Pier.lit (height q (undo M z)) i d R) (hl : 12*d ≤ y i)
    (hq : q = orient σ (A++[i]) (B++i::((C++[j])++V))) (hne : i ≠ j)
    (hj : d ≤ y j) (ht : ∀ n ∈ V, y n < d) (hV : spanLen V y < 2*d)
    (he : Ends q i m) (hm : i ≠ m) (hm' : y m < y i)
    (hc : y i ≤ y j + spanLen V y) :
    Gain q y (undo M z) i d R := by
  have h₀ := h.valid T.standard.1
  have hp := c₀.pos
  have hx := c₀.entrance
  have hv := undo_cone h T.standard.1 (source_base T.cut T.standard hx.tall).1
  obtain ⟨_,Y,h',hw',hY,hY'⟩ := steer h₀ (h.width_iff.mp hw).1 hq
    (by linarith only [hp,hl,hV])
  have hh : Ends (orient σ (A++[i]) (B++i::(V++(C++[j])))) i j :=
    ⟨σ,A,B++i::(V++C),by simp [List.append_assoc]⟩
  have hi' := widths_independent (h.append h') (widen h hw h' hw') hx.ind
  have hu := lt_of_le_of_ne (show Y i ≤ Y j by
    rw [hY,hY' _ hne.symm]; linarith only [hc]) (apart hi' hne)
  refine Yew.retreat h' hw' h₀ hv hp.le (c₀.large) hi
    (by linarith only [hp,hV,hY,hl]) hh hne hj hu (no_rival hq ht hm' he hm ?_)
  rwa [hY,hY' _ hne.symm] at hu

end Yew

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
