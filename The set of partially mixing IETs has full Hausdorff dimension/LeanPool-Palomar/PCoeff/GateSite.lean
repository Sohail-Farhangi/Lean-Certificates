module

public import PCoeff.GateEnding
public import PCoeff.AxisEvent

/-! # Finitely many positions of terminal gates -/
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
open Mosaic Thread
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


structure Site (p : Rows (Fin k)) where
  chart : Charts p
  w : Fin k
  side : Bool
  before : List (Fin k)
  after : List (Fin k)
  layout : End (face side chart.val) w before after
  active : after ≠ []

theorem Site.ext (h g : Site p) (hc : h.chart.val = g.chart.val) (hw : h.w = g.w) :
    h = g := by
  obtain ⟨a,w,b,B,C,h,hn⟩ := h
  obtain ⟨a',w',c,U,V,g,gn⟩ := g
  change a.val = a'.val at hc
  change w = w' at hw
  obtain rfl := Subtype.ext hc
  subst w'
  have he : b = c := by
    cases b <;> cases c
    · rfl
    · exact (incompatible h g hn).elim
    · exact (incompatible g h gn).elim
    · rfl
  subst c
  obtain ⟨rfl,rfl⟩ := ending h g
  rfl

instance (p : Rows (Fin k)) : Finite (Site p) :=
  Finite.of_injective (fun D : Site p ↦ (D.chart,D.w)) fun a b h ↦
    Site.ext a b (congrArg Subtype.val (Prod.mk.inj h).1) (Prod.mk.inj h).2

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
