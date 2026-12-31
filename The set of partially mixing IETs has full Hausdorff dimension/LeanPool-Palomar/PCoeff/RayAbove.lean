module

public import PCoeff.RayCost
public import PCoeff.RayAlarm

/-! # Transport of the exact core inequality without a change of threshold -/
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


theorem face_start (β : Bool) (h : Start p) : Start (face β p) := by
  cases β
  · exact h
  exact Mirror.start h

theorem direct_mul (β : Bool) (l : List (Arrow (Fin k))) (z : Fin k → ℝ) :
    product ℝ (trace β l) *ᵥ direct β z = direct β (product ℝ l *ᵥ z) := by
  rw [trace_matrix]
  cases β
  · rfl
  exact mulVec_neg _ _

theorem face_jump (β : Bool) (q : Rows (Fin k)) (X : Fin k → ℝ) (w : Fin k) :
    |(face β q).jump X w| = |q.jump X w| := by
  cases β
  · rfl
  exact abs_sub_comm _ _

theorem ray_above (L : Fan (face β q) i j w) (h : Walk p l q) (hp : p.Valid) (hf : Start p)
    (hw : Widths l x X) (h₀ : ∀ m, 0 < height q z m) (hz : product ℝ l *ᵥ z ∈ cone p)
    (ha : (X,direct β z) ∈ flash (face β q) i j w u) (he : ∀ m, X i ≤ x m) :
    Above p x (product ℝ l *ᵥ z) (pole l w) (1-u) := by
  have ht := flash_cost L (face_walk β h) (face_valid β hp) (face_start β hf)
    (trace_widths β h hw) (by rw [face_height]; exact h₀) (face_rear β hz) ha
  have hh : pole (trace β l) w = pole l w := by rw [pole,pole,trace_matrix]
  have hh' := transport_area h hp X (product ℝ l *ᵥ z)
  rw [cancel' h,← (h.width_iff.mp hw).2] at hh'
  rw [direct_mul,hh,face_cost β hp hw.positive,face_height,← hh'] at ht
  rw [Above,pole_jump h hp hw,← face_jump β,L.toLoop.jump,abs_neg,
    abs_of_pos ((h.width_iff.mp hw).1 i)]
  exact ⟨he,ht⟩

end Strand

end Hinge

end Prism
end PMix.Fixed
