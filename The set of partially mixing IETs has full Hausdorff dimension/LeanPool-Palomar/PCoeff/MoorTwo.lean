module

public import PCoeff.MoorReady

/-! # Two narrow windows at the distinguished positions -/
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

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}



namespace Basin
open Cavity Plume
variable {D : ProbeSpace k} {P : Module.End ℝ (Space k)} {Q : Space k}

namespace Moor
variable {G : Set (Joint k)} {Y V₀ : Space k} {S : Finset (Fin k)} {K : ℝ}


theorem Billed.two (h : Billed p w G X (depth R Q) ∅ b)
    (hij : i ≠ j) (hi : Q i = 1) (hj : Q j = 1) (hR : 0 < R)
    (ha : 0 < a) (hc : 0 < c) (ht : Ready p w G i ∅ (R*a)) (hv : Ready p w G j {i} (R*c)) :
    Billed p w G X (depth R Q) {i,j} (b*a*c) := by
  have h₁ := h.take (by simp) ht hR ha
  have h₂ := h₁.take (by simpa using hij.symm) hv hR hc
  rw [show ({i,j} : Finset (Fin k)) = insert j (insert i ∅) by ext l; simp [or_comm]]
  simpa only [hi,hj,div_one] using h₂

theorem ready_sum (h : restricts p w G (gather (outer i j)) R)
    (hi : m ≠ i) (hj : m ≠ j) :
    Ready p w G m {i,j} (R*1) := by
  rw [mul_one]
  refine ⟨gather (outer i j),by simp [gather_single,outer,hi,hj],?_,h⟩
  intro v z he
  rw [gather_at,gather_at]
  apply Finset.sum_congr rfl
  intro n hn
  exact he n (by simp [outer] at hn; simp [hn.1,hn.2])

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
