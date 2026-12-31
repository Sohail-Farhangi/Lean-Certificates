module

public import PCoeff.RayFace
public import PCoeff.StrandCover

/-! # A finite set of anchors, with one orientation per possible winner -/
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


structure Anchor (p : Rows (Fin k)) where
  chart : Charts p
  w : Fin k
  i : Fin k
  j : Fin k
  side : Bool
  fan : Fan (face side chart.val) i j w

theorem same_opening (L : Fan p i j w) (H : Fan p m n w) : i = m ∧ j = n := by
  obtain ⟨A,h⟩ := L.tail
  obtain ⟨B,g⟩ := H.tail
  have he := congrArg List.reverse (h.symm.trans g)
  simp at he
  grind

theorem distinct_faces (L : Fan p i j w) (H : Fan (Shape.turn p) m n w) : False := by
  obtain ⟨A,ht⟩ := H.top
  obtain ⟨B,hb⟩ := L.bottom
  change p.bottom = _ at ht
  have hh : A ++ [w] = (B ++ [w]) ++ [i] := by simpa using ht.symm.trans hb
  exact L.ne (last_eq hh).symm

theorem Anchor.ext (h g : Anchor p) (hc : h.chart.val = g.chart.val) (hw : h.w = g.w) :
    h = g := by
  obtain ⟨a,w,i,j,b,h⟩ := h
  obtain ⟨a',w',m,n,c,g⟩ := g
  change a.val = a'.val at hc
  change w = w' at hw
  obtain rfl := Subtype.ext hc
  subst w'
  have he : b = c := by
    cases b <;> cases c
    · rfl
    · exact (distinct_faces h g).elim
    · exact (distinct_faces g h).elim
    · rfl
  subst c
  obtain ⟨rfl,rfl⟩ := same_opening h g
  rfl

instance (p : Rows (Fin k)) : Finite (Anchor p) :=
  Finite.of_injective (fun D : Anchor p ↦ (D.chart,D.w)) fun a b h ↦
    Anchor.ext a b (congrArg Subtype.val (Prod.mk.inj h).1) (Prod.mk.inj h).2

end Strand

end Hinge

end Prism
end PMix.Fixed
