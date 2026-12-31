module

public import PCoeff.RayFace

/-! # The alarm and previous-win condition ignore orientation -/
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

theorem flip_alarm (h : x ∈ Hazard.alarm p R d) :
    x ∈ Hazard.alarm (Shape.turn p) R d := by
  obtain ⟨l,e,⟨q,hl⟩,ht,hx,hn⟩ := h
  have hg := Mirror.walk hl
  rw [List.map_append,List.map_singleton] at hg
  have he : product ℝ (l.map Mirror.change ++ [Mirror.change e]) = product ℝ (l++[e]) := by
    simpa using Mirror.mat (l++[e])
  refine ⟨l.map Mirror.change,Mirror.change e,⟨_,hg⟩,?_,?_,?_⟩
  · simpa only [Speed.length,Speed.final,he] using ht
  · simpa only [raw,he] using hx
  rw [undo,he]
  exact hn

theorem signal_turn (hs : Signal (Shape.turn p) w j u Q x) : Signal p w j u Q x := by
  refine ⟨?_,fun h ↦ hs.quiet (flip_alarm h),hs.base,hs.narrow,hs.fence,hs.cut,hs.wide⟩
  obtain ⟨i,σ,A,B,h⟩ := hs.last
  exact ⟨i,Mirror.side σ,A,B,by
    have hh := congrArg Shape.turn h
    cases σ <;> exact hh⟩

theorem initial_back (hi : Initial (trace β l) w) : Initial l w := by
  rintro M e rfl
  cases β
  · exact hi M e rfl
  exact hi (M.map Mirror.change) (Mirror.change e) (by simp [trace])

theorem face_rear (β : Bool) (hz : product ℝ l *ᵥ z ∈ cone p) :
    product ℝ (trace β l) *ᵥ direct β z ∈ cone (face β p) := by
  rw [trace_matrix]
  cases β
  · exact hz
  rw [show direct true z = -z from rfl,mulVec_neg]
  exact face_cone true hz

end Strand

end Hinge

end Prism
end PMix.Fixed
