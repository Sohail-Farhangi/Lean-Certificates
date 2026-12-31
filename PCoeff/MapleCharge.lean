module

public import PCoeff.MapleChop
public import PCoeff.MapleSide

/-! # Payment for a run when the finite stage is unchanged -/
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

theorem charge (h : Walk p (e::l) q) (hp : p.Valid) (hw : Widths (e::l) x y)
    (hz : z ∈ cone p) (hs : Wren.fixed e.side (e::l))
    (ht : Walk q J r) (hn : Next e J)
    (hc : Holds D t x y (height p z) (height q (undo (e::l) z)))
    (hr : ready σ D t y (height q (undo (e::l) z)) J →
      ready σ D t x (height p z) ((e::l)++J))
    (hm : D < y m) (hh : wing σ p z m < wing σ q (undo (e::l) z) m) :
    wing σ q (undo (e::l) z) m - wing σ p z m ≤
      pool t (height q (undo (e::l) z)) - pool t (height p z) := by
  obtain ⟨he,h₁⟩ := paid_side h hp hs hz hh
  have h₂ := sub_pos.mp ((sub_pos.mpr hh).trans_le h₁)
  have h₃ := hm.trans_le (Wren.wider h hp hw hs h₂)
  have h₄ := hr (ready_after h hs ht hn (hc.width _ h₃) (fun h ↦ (h he).elim))
  have h₅ := (h₄ e (l++J) rfl).2 he
  obtain ⟨W,h₆⟩ := Wren.data h hp hw hz hs
  have h₇ : m ∈ W := by
    by_contra hn'
    exact h₂.ne (h₆.rest _ hn').symm
  exact (h₁.trans (h₆.payments _ h₇).1).trans
    (pool_gain (height_mono h hp hz) (hc.short _ h₅))

end Maple

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
