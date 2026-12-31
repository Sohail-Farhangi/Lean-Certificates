module

public import PCoeff.GleamLast
public import PCoeff.StrandRear

/-! # Strict sign excludes a preceding victory of the anchor -/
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


theorem excludes_top (L : Loop q i w) (h : Step p e q)
    (hp : p.Valid) (hz : e.matrix ℝ *ᵥ z ∈ cone p) (hs : 0 < ∑ m, z m) :
    e.winner ≠ w := by
  have ht := (signed h hp z).lose_tail
  obtain ⟨σ,v,m⟩ := e
  obtain ⟨_,U,B,C,_,_,_,hq⟩ := h
  subst q
  change v ≠ w
  cases σ
  · rw [← ht] at hs
    exact (hs.not_ge (neg_nonneg.mp (hz.2 m))).elim
  obtain ⟨A,ha⟩ := L.bottom
  have he : U ++ [v] = (A ++ [w]) ++ [i] := by simpa [orient] using ha
  rw [last_eq he]
  exact L.ne

theorem excludes_walk (L : Loop q i w) (h : Walk p l q)
    (hp : p.Valid) (hz : product ℝ l *ᵥ z ∈ cone p) (hs : 0 < ∑ m, z m) :
    Initial l w := by
  rintro M e rfl
  obtain ⟨r,hr,h'⟩ := reverse_split h
  cases h' with
  | cons he h₀ =>
    cases h₀
    apply excludes_top L he (hr.valid hp) _ hs
    have ht := undo_cone hr hp hz
    rwa [product_append,← mulVec_mulVec,cancel' hr,
      show product ℝ [e] = e.matrix ℝ by simp [product]] at ht

end Strand

end Hinge

end Prism
end PMix.Fixed
