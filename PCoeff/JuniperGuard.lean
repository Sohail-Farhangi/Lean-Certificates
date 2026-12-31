module

public import PCoeff.JuniperOutside

/-! # Guarding every earlier cut down to an inverse height scale -/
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
namespace Juniper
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

open Riding.Ports
variable {ε : ℝ}

open Cairn Traverse.Bank.Trove
variable {b₂ b₃ : ℝ}

variable {B₀ Q₀ U₀ A₂ E₂ : ℝ}

open Riding.Glen
variable {r₁ : Rows (Fin k)}

open Riding.Alto

open Birch

open Beech Riding.Ria

open Poplar Riding.Dike

open Elm Ash
variable {wn : ℕ → ℝ}

open Yew Rowan
variable {L₀ L₁ L₂ : ℝ}

open Pine
variable {p₁ : Rows (Fin k)} {v₁ : Space k} {H₀ : ℝ}



theorem Double.guard (P₀ : Double r Y (undo N z) i j d t)
    (hc : Survey T H x z f d R u)
    (hN : Walk T.row N r) (hw' : Widths N (widthMap H x) Y)
    (ht : 0 < t) (hD : D ≤ d) (hb : 2*(wallRate T*u) < t*D) :
    Bank.Trove.Guard D (2*t) T.row N (widthMap H x) z := by
  intro q M y hp h hw
  refine ⟨hc.entrance.ahead h,?_⟩
  intro m hm
  obtain ⟨l,rfl,hl⟩ := h.rest hN hw hw' hp.length_le
  have hY := Cape.later h hw hl hw'
  have hr (o : Fin k) (hh : m ∈ PMix.Rauzy.itinerary l o) :
      height q (undo M z) m ≤ height r (undo (M++l) z) o := by
    rw [undo_append h hl]
    exact Rowan.rise hl (h.valid T.standard.1) (hc.entrance.ahead h) hh
  by_cases hi : m ∈ PMix.Rauzy.itinerary l i
  · exact (hr _ hi).trans P₀.hi
  by_cases hj : m ∈ PMix.Rauzy.itinerary l j
  · exact (hr _ hj).trans P₀.hi'
  have h₁ := hb.trans_le (mul_le_mul_of_nonneg_left (le_min hm.le hD) ht.le)
  have h₂ := P₀.outside hc h hw hl hY hi hj h₁
  have h₃ := lt_of_mul_lt_mul_right (h₂.trans_lt h₁)
    (le_min ((h.width_iff.mp hw).1 m).le hc.pos.le)
  linarith only [h₃,ht]

end Juniper

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
