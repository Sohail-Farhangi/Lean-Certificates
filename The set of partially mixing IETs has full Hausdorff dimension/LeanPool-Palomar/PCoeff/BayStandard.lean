module

public import PCoeff.BayBoard

/-! # Recovery of the standard facing case if both initial lists are empty -/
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

open Basin.Moor.Loch.Point Riding.Sea.Shoal
namespace Bay
variable {D₁ : List (Fin k)}


theorem standard_board (h : Board T (face β p) i j [] B [] D₁ x (direct β z) R s u) :
    ∃ i j, Facing p x z i j |s| R u := by
  have ht := h.rows.top
  have hb := h.rows.bot
  have hc := h.tax
  rw [face_height] at hc
  have hv := h.rows.valid
  cases β
  · change p.top = ([]++(j::B))++[i] at ht
    change p.bottom = ([]++(i::D₁))++[j] at hb
    simp only [List.nil_append,List.cons_append] at ht hb
    exact ⟨i,j,h.rows.different,⟨j::B,ht⟩,⟨i::D₁,hb⟩,h.short,h.other,h.cap,h.cap',
      hc,fun m hm hn ↦ (hn (standard_interior (p:=p) hv ht hb hm)).elim⟩
  change p.bottom = ([]++(j::B))++[i] at ht
  change p.top = ([]++(i::D₁))++[j] at hb
  simp only [List.nil_append,List.cons_append] at ht hb
  rw [pair_outer] at hc
  exact ⟨j,i,h.rows.different.symm,⟨i::D₁,hb⟩,⟨j::B,ht⟩,h.other,h.short,h.cap',h.cap,
    hc,fun m hm hn ↦ (hn (standard_interior (p:=p) (valid_turn hv) hb ht hm)).elim⟩

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
