module

public import PCoeff.GateRanges
public import PCoeff.GatePinch

/-! # Ordinary coordinates and pinching together give the full width signal -/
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


namespace Ray
variable (r : Ray K η)
include r


theorem base (P : Plan k) (hu : 0 < u) (h : ∀ i, 0 < edgeX P K η x u i) :
    ∀ i, 0 < x i := by
  intro i
  have hh := h i
  rw [edgeX,P.expand_at] at hh
  apply pos_of_mul_pos_right hh
  have ha := Axis.width_pos η hu
  have ht := Axis.tilt_pos η r.pos hu
  unfold Plan.horizontal
  split_ifs <;> positivity

theorem clean (P : Plan k) (p : Rows (Fin k)) :
    ∀ᵐ x ∂volume, ∀ᶠ u in 𝓝[>] (0:ℝ), (∀ i, 0 < edgeX P K η x u i) →
      CleanWidths p P.win (speedAt u) (Hazard.thin u) (edgeX P K η x u) := by
  filter_upwards [r.gap P p] with x hg
  by_cases hx : ∀ m, 0 < x m
  · have hh : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ o, o ≠ P.win →
        edgeX P K η x u o < edgeX P K η x u P.win ∧
          ∀ i, speedAt u * edgeX P K η x u o < edgeX P K η x u i := by
      refine eventually_all.mpr fun o ↦ ?_
      by_cases ho : o = P.win
      · exact Eventually.of_forall fun _ h ↦ (h ho).elim
      exact (r.ranges hx ho).mono fun _ h _ ↦ h
    filter_upwards [hh,hg,r.pinches P hx] with u hh hg hp _
    exact ⟨fun o ho ↦ (hh o ho).1,fun o ho ↦ (hh o ho).2,hg,P.rare,hp⟩
  exact unit_small.mono fun _ hu hi ↦ (hx (r.base P hu.1 hi)).elim

end Ray

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
