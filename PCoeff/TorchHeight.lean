module

public import PCoeff.TorchWidth
public import PCoeff.CairnTime

/-! # A lower height bound valid for every representative of the same gap -/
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


theorem height_bound (h : Site T.row) (P : Port T.row T.L T.R h.chart.val)
    (he : Entrance T X z) (ha : (X,z) ∈ P.event (h.zone u₁))
    (hb : undo P.start X h.w < b)
    (hg : spanLen h.after (undo P.start X) = |T.row.jump X ⬝ᵥ v|)
    (hv : Grid v) (ht : 0 < height T.row z ⬝ᵥ v) :
    (Speed.length T.L)⁻¹ < 2*(height T.row z ⬝ᵥ v)*b := by
  let y := undo P.start X
  have hw := P.widths T.cut ha.1
  have hz : (y,direct h.side (undo P.start z)) ∈
      Axis.key (face h.side h.chart.val) h.w h.after u₁ := ha.2
  have h₁ := hz.2.2.2.1
  rw [face_height,conserved P.left T.standard.1 hw] at h₁
  have hg' : 0 < spanLen h.after y := hz.2.1
  have he' : |T.row.jump X ⬝ᵥ pole P.start h.w| = |T.row.jump X ⬝ᵥ v| := by
    rw [pole_jump P.left T.standard.1 hw,← face_jump h.side,h.layout.jump,abs_neg,
      abs_of_pos hg']
    exact hg
  have hh := Cairn.read_time T.standard.1 he.ind (pole_grid _ _) hv he'
    (by rw [vertical P.left T.standard.1]; exact he.ahead P.left _) ht
  rw [vertical P.left T.standard.1] at hh
  rw [hh] at h₁
  have h₂ := (area_normal T.cut T.standard he.wide he.tall).1.trans_lt h₁
  rw [mul_assoc]
  exact h₂.trans (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hb ht) zero_lt_two)

end Torch

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
