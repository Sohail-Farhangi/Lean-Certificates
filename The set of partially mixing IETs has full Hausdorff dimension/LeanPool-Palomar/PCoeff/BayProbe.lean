module

public import PCoeff.BayPosted
public import PCoeff.SeaFace
public import PCoeff.PointStandard

/-! # Costs and detection regardless of the sign of the suspension sum -/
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


theorem costs_face (β : Bool) (hc : RowCosts q y v d b) :
    RowCosts (face β q) y (direct β v) d b := by
  cases β
  · exact hc
  intro i j hij
  simpa only [PairCost,face,direct,↓reduceIte,Mirror.upper,Mirror.lower] using (hc i j hij).symm

theorem window_face (β : Bool) (hc : WindowCost q y v d t R b) :
    WindowCost (face β q) y (direct β v) d t R b := by
  exact ⟨hc.time,hc.cap,by rw [face_height]; exact hc.after,
    by rw [face_height]; exact hc.before⟩

theorem unsplit (β : Bool) (hs : ¬ Order.split q) : ¬ Order.split (face β q) := by
  cases β
  · exact hs
  rintro ⟨A,B,V,W,h₁,h₂,ha,hv,hw,he⟩
  exact hs ⟨B,A,W,V,h₂,h₁,by
    intro h
    apply ha
    rw [← List.length_eq_zero_iff,he.length_eq,h]
    rfl,hw,hv,he.symm⟩

theorem probe (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hx : Entrance T x z) (hu : Gently T.toChanneled u)
    (hf : Above T.row x z f (1-u)) (h : Walk T.row l q) (hw : Widths l x y)
    (β : Bool) :
    Gully.Check (face β q) y (direct β (undo l z)) (T.row.jump x ⬝ᵥ f) u := by
  have he : Gully.Check q y (undo l z) (T.row.jump x ⬝ᵥ f) u := by
    rcases le_total 0 (∑ i, undo l z i) with hn|hn
    · exact .inl (passages_of_face (β:=false) hk ht hr hx.wide hu hx.tall hf hx.ind h hw hn)
    exact .inr (passages_of_face (β:=true) hk ht hr hx.wide hu hx.tall hf hx.ind h hw
      (by simpa [direct] using hn))
  cases β
  · exact he
  exact he.swap

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
