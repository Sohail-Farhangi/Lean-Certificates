module

public import PCoeff.CairnTime

/-! # A uniform thin-product exclusion at a recorded site -/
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
namespace Cairn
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


open Riding.Ports
theorem outside (hp : Solitary p)
    (h : End p i B C) (hn : C ≠ []) (hx : ∀ j, 0 < x j) (hz : z ∈ cone p)
    (ha : (x,z) ∈ Axis.key p i C u) (hD : 0 ≤ D)
    (hc : (x,z) ∉ Cavity.compacted p i ((1+2*D)*u)) :
    D * (u * (height p z ⬝ᵥ x)) < height p z i * spanLen C x := by
  obtain ⟨ht,hd,hw,_,hl⟩ := ha
  have H : Deal p x z i B C (u*(height p z ⬝ᵥ x)) :=
    ⟨h,hx,hz,by linarith only [hd,hw],hl⟩
  exact lt_of_not_ge fun he ↦ hc (H.small_envelope hp hn ht rfl hD he)

theorem size (hr : Solitary T.row) (he : Entrance T (widthMap H x) z)
    (h : Encounter T H x z |T.row.jump (widthMap H x) ⬝ᵥ f| u)
    (hf : Grid f) (ht : 0 < height T.row z ⬝ᵥ f) (hD : 0 ≤ D)
    (hc : (widthMap H x,z) ∉ Cavity.cloud T.row T.L T.R ((1+2*D)*u)) :
    D*(u*(height T.row z ⬝ᵥ widthMap H x)) <
      |T.row.jump (widthMap H x) ⬝ᵥ f| * (height T.row z ⬝ᵥ f) := by
  obtain ⟨h,P,rfl,ha,hg⟩ := h
  have hw := P.widths T.cut ha.1
  have hh := face_cone h.side (undo_cone P.left T.standard.1 (source_base T.cut T.standard he.tall).1)
  have hn := outside (h.solitary hr) h.layout h.active (P.left.width_iff.mp hw).1 hh ha.2 hD
    (fun hf ↦ hc (mem_iUnion.mpr ⟨(h.chart,h.w,h.side),
      mem_iUnion.mpr ⟨P,ha.1,hf⟩⟩))
  have hs := abs_nonneg (T.row.jump (widthMap P.block x) ⬝ᵥ f)
  have hj : |T.row.jump (widthMap P.block x) ⬝ᵥ pole P.start h.w| =
      |T.row.jump (widthMap P.block x) ⬝ᵥ f| := by
    rw [pole_jump P.left T.standard.1 hw,← face_jump h.side,h.layout.jump,abs_neg,hg,
      abs_of_nonneg hs]
  have hl := read_time T.standard.1 he.ind (Helm.pole_grid _ _) hf hj
    (by rw [vertical P.left T.standard.1]; exact he.ahead P.left h.w) ht
  rw [vertical P.left T.standard.1] at hl
  have hv := transport_area P.left T.standard.1 (undo P.start (widthMap P.block x)) z
  rw [← (P.left.width_iff.mp hw).2] at hv
  rw [face_height,hl,hg,← hv,mul_comm (height T.row z ⬝ᵥ f)] at hn
  exact hn

end Cairn

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
