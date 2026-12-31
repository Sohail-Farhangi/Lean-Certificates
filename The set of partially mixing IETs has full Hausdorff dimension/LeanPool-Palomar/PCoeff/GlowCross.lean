module

public import PCoeff.GlowCushion

/-! # Locating the first threshold crossing -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q : Rows (Fin k)} {i j o w : Fin k}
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

open Dusk
variable {D b₁ : ℝ}

open Plume
variable {P : Plan k} {η K : ℝ} {F : ℝ → Set (Joint k)}


namespace Glow
variable {N₀ : ℕ}


theorem Cushion.tail (hc : Cushion p (e::l) x R K) (h : Step p e q)
    (hw : WidthStep e x y) : Cushion q l y R K := by
  intro M N he r h' Y hw'
  exact hc (e::M) N (congrArg (e :: ·) he) r (.cons h h') Y ⟨y,hw,hw'⟩

theorem Cushion.cross (h : Walk p l q) (hc : Cushion p l x R K)
    (hw : Widths l x X) (hb : 0 ≤ b) (hB : b*K ≤ R)
    (hx : ∀ j, b < x j) (hi : X i ≤ b) :
    ∃ M N r y, l = M++N ∧ Walk p M r ∧ Widths M x y ∧ Walk r N q ∧ Widths N y X ∧
      Cushion r N y R K ∧ (∀ j, b < y j) ∧ ∀ j, y j ≤ 2*(b*K) := by
  induction h generalizing x with
  | nil =>
    obtain ⟨_,rfl⟩ := hw
    exact ((hx i).not_ge hi).elim
  | @cons p r q e l he h ih =>
    obtain ⟨y,hs,hw⟩ := hw
    by_cases hy : ∀ j, b < y j
    · obtain ⟨M,N,t,Y,rfl,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := ih (hc.tail he hs) hw hy
      exact ⟨e::M,N,t,Y,rfl,.cons he h₁,⟨y,hs,h₂⟩,h₃,h₄,h₅,h₆,h₇⟩
    push Not at hy
    obtain ⟨j,hj⟩ := hy
    have ht := hc [e] l rfl r (.cons he (.nil _)) y ⟨y,hs,hw.positive,rfl⟩ b hb hB j hj
    refine ⟨[],e::l,p,x,rfl,.nil _,⟨hs.1,rfl⟩,.cons he h,⟨y,hs,hw⟩,hc,hx,?_⟩
    intro m
    rcases eq_or_ne m e.winner with rfl|hm
    · linarith only [ht e.winner,ht e.loser,hs.2.2.1,hs.2.2.2 _ he.1.symm]
    linarith only [ht m,hs.2.2.2 _ hm,hs.1 m]

end Glow
end Gate
end Strand
end Hinge
end Prism
end PMix.Fixed
