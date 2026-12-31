module

public import PCoeff.MoorExile
public import PCoeff.MoorWindow

/-! # An actual pinned comparison in the standard region enters the cover -/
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


theorem pin_away (hk : 4 ≤ k) (hr : Solitary T.row)
    (hR : 2 ≤ R) (hR' : 2/a ≤ R) (hu : 0 < u) (hg : Gently T.toChanneled u)
    (hb : 2*R*wallRate T*u < 1)
    (hx : x ∈ slice T.R) (hz : z ∈ inlet T.row T.L)
    (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f) (hs : s = T.row.jump (widthMap H x) ⬝ᵥ f)
    (hd : 0 < |s|)
    (hh : Pin H x z f a) :
    Exile H x z f a R ∨ (widthMap H x,z) ∈ facingHits T (levy T R) u := by
  obtain ⟨q,M,N,y,hl,hN,h,h',hw,hw',ho,h₁,h₂,h₃⟩ := hh
  refine or_iff_not_imp_right.mpr fun hn ↦
    ⟨q,M,N,y,hl,hN,h,h',hw,hw',ho,h₁,h₂,h₃,?_⟩
  rintro ht' i j htall
  subst s
  have h₄ := row_costs hk hr he hu.le hf.2 h hw rfl hd
  have hc := undo_cone h T.standard.1 (source_base T.cut T.standard he.tall).1
  have hA := (area_normal T.cut T.standard he.wide he.tall).2
  have heq : height T.row z ⬝ᵥ widthMap H x = height q (undo M z) ⬝ᵥ y := by
    rw [(h.width_iff.mp hw).2,transport_area h T.standard.1]
  rw [heq] at hA
  let S₀ : Spot T.toChanneled := ⟨_,_,he.wide,he.tall⟩
  have hv := (le_add_of_nonneg_left hd.le).trans (rate_bound he hu.le hf.2 rfl)
  rw [volumeLoss,← missed_eq T.standard.1 (slice_normal T.cut he.wide).1 rfl] at hv
  have hwc := window_of_pin (he.ahead h) hd.le hR hR' measureReal_nonneg hv
    (S₀.time_pos hg hf.2).1.le ht' h₁ h₂
  have hf' := htall.facing (h.valid T.standard.1) hd (zero_le_two.trans hR) hu
    (h.width_iff.mp hw).1 hc hA h₄ hwc hb
  let D : Port T.row T.L T.R q := ⟨M,N,H 0,h,h',hl.trans (spell_one H),hN⟩
  have hD : D.block = H := by
    funext l; rw [Subsingleton.elim l 0]; rfl
  refine hn ⟨he.wide,hz,f,hf.2,abs_pos.mp hd,q,D,(D.tile_eq he.wide).mpr ?_,y,hw,i,j,hf'⟩
  rw [hD]
  exact (width_apply T.cut H hx).2

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
