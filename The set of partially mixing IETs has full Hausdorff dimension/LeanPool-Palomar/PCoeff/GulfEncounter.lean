module

public import PCoeff.RillAbove

/-! # Recording the exact displacement of a gate encounter -/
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
namespace Gulf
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


def Encounter (T : Shining π) (H : Block T.row T.L T.R 1)
    (x z : Space k) (g u : ℝ) :=
  ∃ (h : Site T.row) (D : Port T.row T.L T.R h.chart.val), D.block = H ∧
    (widthMap H x,z) ∈ D.event (h.zone u) ∧
    spanLen h.after (undo D.start (widthMap H x)) = g

theorem report (hx : Entrance T x z) (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (h : Walk T.row l q) (hw : Widths l x X) (hi : Initial l w) (hn : l ≠ [])
    (he : Ends q w i) (hu : Gently T.toChanneled u)
    (hl : 2*|q.jump X w| < X w) (ha : Above T.row x z (pole l w) (1-u))
    (hc : x ⬝ᵥ height T.row z - X w * height q (undo l z) w < (1/2)*(x ⬝ᵥ height T.row z)) :
    ∃ h : Site T.row, h.chart.val = q ∧ (undo l x,undo l z) ∈ h.zone u ∧
      spanLen h.after (undo l x) = |q.jump X w| := by
  obtain ⟨β,B,C,hI,hz⟩ := hx.select_face h hi hn he
  obtain ⟨A,hA⟩ := hI.top
  have hs := Strand.negative hI.valid hA (h.width_iff.mp hw).1 (z:=direct β (undo l z))
    (by rw [face_height]; exact hx.ahead h)
  rw [hI.jump,neg_lt_zero] at hs
  have hC : C ≠ [] := by intro he; simp [he,spanLen] at hs
  have hd := (drift T.cut T.standard T.bent T.swept hu.1 hx.wide hx.tall ha).trans hu.2.2.2.1.le
  rw [pole_jump h T.standard.1 hw] at hd
  rw [← face_jump β,hI.jump,abs_neg,abs_of_pos hs] at hl hd
  have hv := (hx.above_iff hk ht hr h hw hI hz hs hl hd).mp ha
  let g : Site T.row := ⟨⟨q,_,h⟩,w,β,B,C,hI,hC⟩
  have he : undo l x = X := by rw [(h.width_iff.mp hw).2,cancel' h]
  have hm : x ⬝ᵥ height T.row z = height q (undo l z) ⬝ᵥ X := by
    rw [dotProduct_comm,(h.width_iff.mp hw).2,transport_area h T.standard.1]
  rw [hm] at hc
  refine ⟨g,rfl,?_,?_⟩
  · rw [he]
    change (X,direct β (undo l z)) ∈ Axis.key (face β q) w C u
    refine ⟨hz,hs,hl,?_,?_⟩ <;> simp only [face_height]
    · linarith only [hc]
    exact hv
  change spanLen C (undo l x) = _
  rw [he,← face_jump β,hI.jump,abs_neg,abs_of_pos hs]

theorem encounter (hx : x ∈ slice T.R) (hl : Walk T.row l q) (hv : l <+: spell H)
    (hv' : l ≠ spell H) (he : ∃ h : Site T.row, h.chart.val = q ∧
      (undo l (widthMap H x),undo l z) ∈ h.zone u ∧
      spanLen h.after (undo l (widthMap H x)) = g) :
    Encounter T H x z g u := by
  obtain ⟨h,rfl,hh,hg⟩ := he
  obtain ⟨D,hD,he'⟩ := port T.cut hl hv hv'
  refine ⟨h,D,he',⟨(D.tile_eq (width_apply T.cut H hx).1).mpr ?_,?_⟩,?_⟩
  · rw [he']; exact (width_apply T.cut H hx).2
  · rw [Dock.shift,hD]; exact hh
  rwa [hD]

end Gulf

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
