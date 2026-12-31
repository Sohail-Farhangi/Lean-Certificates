module

public import PCoeff.RayWindow
public import PCoeff.WardFan
public import PCoeff.HingeAbove

/-! # Exact test cost for a facing fan -/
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


theorem flash_cost (L : Fan q i j w) (h : Walk p l q) (hp : p.Valid) (hf : Start p)
    (hw : Widths l x X) (h₀ : ∀ m, 0 < height q z m) (hz : product ℝ l *ᵥ z ∈ cone p)
    (ha : (X,z) ∈ flash q i j w u) :
    (1-u) * (height q z ⬝ᵥ X) ≤
      value p x (product ℝ l *ᵥ z) (pole l w) (q.jump X w) := by
  have hx := (h.width_iff.mp hw).1
  have ht : 2*|q.jump X w| < X w := ha.1.2.2.1
  rw [L.toLoop.jump,abs_neg,abs_of_pos (hx i)] at ht
  have hg : ∑ m, burden q w X z m ≤ u * (height q z ⬝ᵥ X) := ha.1.2.2.2
  rw [burden_sum hx,L.toLoop.weight hx (by linarith [hx i])] at hg
  rw [L.toLoop.jump,exact_fan L h hp hf hw ht h₀ hz,core]
  linarith only [hg]

theorem face_cost (β : Bool) (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (z v : Fin k → ℝ) (q : Rows (Fin k)) (X : Fin k → ℝ) (w : Fin k) :
    value (face β p) x (direct β z) v ((face β q).jump X w) =
      value p x z v (q.jump X w) := by
  cases β
  · rfl
  have he : (face true q).jump X w = -q.jump X w := (neg_sub _ _).symm
  rw [he]
  exact Mirror.cost hp hx _ _ _

end Strand

end Hinge

end Prism
end PMix.Fixed
