module

public import PCoeff.CairnSize

/-! # An encounter and a lower bound on its area product -/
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


structure Guard (T : Shining π) (X z : Space k) (a D u : ℝ) : Prop where
  safe : Safe T a 1 u X z
  outside : (X,z) ∉ Cavity.cloud T.row T.L T.R ((1+2*D)*u)

theorem guarding (hg : Gauge T a K) (hC : 0 < C₁) (hD : 0 ≤ D) :
    ∀ᶠ r in usual T, Guard T r.2.1 r.2.2 a D (C₁*r.1) := by
  have hh : Small T (fun u ↦ Cavity.cloud T.row T.L T.R ((1+2*D)*u)) :=
    Cavity.vanished T.cut T.standard T.clean (by positivity)
  filter_upwards [hg.safe hC zero_le_one,Swell.exclude hh hC] with r hs ht using ⟨hs,ht⟩

theorem Guard.period (hc : Guard T (widthMap H x) z a D u)
    (hg : Gauge T a K) (hx : x ∈ slice T.R) (he : Entrance T (widthMap H x) z)
    (hf : Wins H u x z f) (hs : Helm.Solid T.row f) (hgrid : Grid f)
    (ht : 0 < height T.row z ⬝ᵥ f) (hD : 0 ≤ D)
    (hl : |T.row.jump (widthMap H x) ⬝ᵥ f| * (height T.row z ⬝ᵥ f) < a) :
    Encounter T H x z |T.row.jump (widthMap H x) ⬝ᵥ f| u ∧
    D*(u*(height T.row z ⬝ᵥ widthMap H x)) <
      |T.row.jump (widthMap H x) ⬝ᵥ f| * (height T.row z ⬝ᵥ f) := by
  have hh := hc.safe.single hg hx he hf hs rfl hl
  exact ⟨hh,Cairn.size hg.solitary he hh hgrid ht hD hc.outside⟩

end Cairn

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
