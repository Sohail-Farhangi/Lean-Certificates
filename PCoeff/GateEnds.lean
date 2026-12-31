module

public import PCoeff.GateExclude
public import PCoeff.DuskSignal

/-! # End and beginning conditions for sites on either side -/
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

namespace Site
variable (h : Site p)


theorem initial (hl : Walk q l h.chart.val) (hp : q.Valid) (hz : product ℝ l *ᵥ z ∈ cone q)
    (hs : 0 < ∑ j, direct h.side z j) : Initial l h.w :=
  initial_back (first_win h.layout h.active (face_walk _ hl) (face_valid _ hp)
    (face_rear _ hz) hs)

theorem terminal (L : End q w B C) (hn : C ≠ []) : ∃ i, Ends q w i := by
  obtain ⟨A,hA⟩ := L.top
  have ht : ∃ D i, C = D ++ [i] := by
    clear L
    induction C using List.reverseRecOn with
    | nil => contradiction
    | append_singleton D i _ => exact ⟨D,i,rfl⟩
  obtain ⟨D,i,rfl⟩ := ht
  have hb : q.bottom = (B ++ w::D) ++ [i] := by rw [L.bottom,List.append_assoc]; rfl
  exact ⟨i,.top,A,B ++ w::D,by cases q; simp [orient] at hA hb ⊢; simp [hA,hb]⟩

theorem last : ∃ i, Ends h.chart.val h.w i := by
  have ht := terminal h.layout h.active
  cases he : h.side
  · rw [he] at ht
    exact ht
  rw [he] at ht
  obtain ⟨i,σ,A,B,h₀⟩ := ht
  exact ⟨i,Mirror.side σ,A,B,by
    have hh := congrArg Shape.turn h₀
    cases σ <;> exact hh⟩

end Site

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
