module

public import PCoeff.RayLimits
public import PCoeff.AxisTerminal

/-! # Uniqueness of a terminal orientation and its suffix -/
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


theorem length_read (C : List (Fin k)) : spanLen C (1:Fin k → ℝ) = C.length := by
  induction C with
  | nil => simp [spanLen]
  | cons a b ih =>
    simp [spanLen] at ih ⊢
    linarith

theorem ending (h : End p w B C) (h' : End p w U V) : B = U ∧ C = V := by
  have hh := (h.height 1).symm.trans (h'.height 1)
  rw [length_read,length_read] at hh
  have he : C.length = V.length := by exact_mod_cast hh
  exact (List.append_inj' (h.bottom.symm.trans h'.bottom) (by simp only [List.length_cons,he])).imp
    id (fun h ↦ (List.cons.inj h).2)

theorem incompatible (h : End p w B C) (h' : End (Shape.turn p) w U V) (hn : C ≠ []) :
    False := by
  obtain ⟨A,ha⟩ := h'.top
  have g : End p w A [] := ⟨h.valid,h.top,ha⟩
  exact hn (ending h g).2

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
