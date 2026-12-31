module

public import PCoeff.MapleScreen

/-! # Transport of a height estimate to the next boundary -/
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
namespace Maple
open Gate.Deck
variable {D F K L H₀ A₀ G₀ : ℝ} {h₀ h₁ : Space k} {ρ : Side} {e' : Arrow (Fin k)}

open Willow Wren

theorem cross_run (h : Walk p (e::l) q) (hp : p.Valid) (hw : Widths (e::l) x y)
    (hz : z ∈ cone p) (hs : Wren.fixed e.side (e::l))
    (ht : Walk q J r) (hn : Next e J) (ha : 0 ≤ A₀) (hu : 0 ≤ t)
    (hb : ∀ m, D < x m → wing (Mirror.side σ) p z m ≤ t)
    (hb' : ∀ m, D < y m → wing (Mirror.side σ) q (undo (e::l) z) m ≤ t)
    (hc : e.side = σ → ∀ m, D < y m →
      height p z m < height q (undo (e::l) z) m →
      height q (undo (e::l) z) m - height p z m ≤ 2*height p z e.winner + A₀*t)
    (hv : ∀ m, 0 < height q (undo (e::l) z) m)
    (hi : Metered σ D t A₀ x (wing σ p z) (height p z) ((e::l)++J)) :
    Metered σ D t A₀ y (wing σ q (undo (e::l) z)) (height q (undo (e::l) z)) J := by
  refine Willow.carry hi ha hu hv (width_mono hw) (height_mono h hp hz) ?_
    (Maple.preserve h hp hw hz hs ht hn hb') ?_
    (fun hh hr _ ↦ Maple.charge h hp hw hz hs ht hn hh hr)
  · intro m hm
    rw [Cliff.parts σ p]
    exact add_le_add le_rfl (hb _ hm)
  intro m hm hh
  obtain ⟨he,h₁⟩ := paid_side h hp hs hz hh
  have h₂ := sub_pos.mp ((sub_pos.mpr hh).trans_le h₁)
  exact ⟨e.winner,hm.trans_le (Wren.wider h hp hw hs h₂),h₁.trans (hc he m hm h₂)⟩

end Maple

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
