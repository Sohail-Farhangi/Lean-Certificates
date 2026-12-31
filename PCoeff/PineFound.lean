module

public import PCoeff.PineChoices
public import PCoeff.ElmSelect

/-! # Locating the forced competitor on a long return -/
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
namespace Pine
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


def locate (T : Shining π) (δ a b Q L D u : ℝ) (X z : Space k) :=
  ∀ {H : Block T.row T.L T.R 1} {x f : Space k}, X = widthMap H x →
    x ∈ slice T.R → z ∈ inlet T.row T.L → Wins H u x z f → Pin H x z f δ →
    ∀ {d}, d = |T.row.jump X ⬝ᵥ f| → δ ≤ d*(height T.row z ⬝ᵥ f) →
    ∃ q M y i, Pivot T H x z f d (Q*u)⁻¹ u (Rowan.steps (bar T δ a b L)) q M y i ∧
      L*d ≤ y i ∧ (danger T q y (undo M z) i d (capW T δ a b L) D u ∨
      breach T M q y z i d (Q*u)⁻¹ (capW T δ a b L) D u)

theorem found (hg : Gauge T a K) (hδ : 0 < δ)
    (hb : Riding.Ria.uniform (product ℝ T.R) b)
    (hQ : 16*wallRate T < Q) (hQ' : Riding.Fennel.rate b < Q)
    (h₀ : 32 ≤ D) (h₁ : 16*Q ≤ D)
    (hD : capW T δ a b L*(2*wallRate T) ≤ D) :
    ∀ᶠ r in usual T, locate T δ a b Q L D r.1 r.2.1 r.2.2 := by
  have he : 12 ≤ capW T δ a b L := (Rowan.ladder _).base _
  have hh : 2*wallRate T < Q := by linarith only [wallRate_large T,hQ]
  filter_upwards [Ash.opens hg hδ hh he,choices hg hδ hb hQ hQ' h₀ h₁ hD]
  rintro ⟨u,X,z⟩ ho hc H x f rfl hx hz hf hp d hs ht
  obtain ⟨h,h'⟩ := ho rfl hx hz hf hp hs ht
  obtain ⟨q,M,y,i,P₀⟩ := Elm.start h (Rowan.ladder (bar T δ a b L)) h'
  have hL := (bar_bounds T δ a b L
    (level q y (height q (undo M z)) i d (Q*u)⁻¹)).1
  exact ⟨q,M,y,i,P₀,(mul_le_mul_of_nonneg_right hL h.pos.le).trans P₀.active.2,
    hc rfl hz hp ht P₀⟩

end Pine

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
