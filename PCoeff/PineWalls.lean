module

public import PCoeff.PineBranch
public import PCoeff.PineExtra

/-! # Imposing the finitely many restrictions on short gaps -/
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


def capW (T : Shining π) (δ a b L : ℝ) :=
  Rowan.steps (bar T δ a b L) (12*k+3)

theorem large (T : Shining π) (δ a b L : ℝ) : 1 ≤ capW T δ a b L :=
  (show (1:ℝ) ≤ 16 by norm_num).trans (step_low _ _)

def walls (T : Shining π) (δ a b L R' u : ℝ) (X z : Space k) :=
  ∀ n ≤ 12*k+3, Bell.Wall T a δ R' u 16
    (turns T δ (Elm.prior (Rowan.steps (bar T δ a b L)) n)) X z

theorem many (hg : Gauge T a K) (hδ : 0 < δ) (b L : ℝ) (hR : 1 ≤ R') :
    ∀ᶠ r in usual T, walls T δ a b L R' r.1 r.2.1 r.2.2 := by
  have ht : ∀ᶠ r in usual T, ∀ n ∈ Finset.range (12*k+4),
      Bell.Wall T a δ R' r.1 16
        (turns T δ (Elm.prior (Rowan.steps (bar T δ a b L)) n)) r.2.1 r.2.2 := by
    apply (Filter.eventually_all_finset _).mpr
    intro n _
    obtain ⟨_,hn,hN⟩ := turn_bounds T δ (Elm.prior (Rowan.steps (bar T δ a b L)) n)
    exact Bell.wall hg hδ hR (by decide) hn hN
  filter_upwards [ht] with r hr n hn using hr n (Finset.mem_range.mpr (by omega))

end Pine

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
