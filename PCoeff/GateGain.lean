module

public import PCoeff.GateEnds
public import PCoeff.ColumnLength

/-! # An upper bound on the earlier column contribution after shrinking all widths -/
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


open Speed

theorem gain (h : Walk p l q) (hw : Widths l x X)
    (M : List (Arrow (Fin k))) (ht : ∀ j, X j ≤ a) (w : Fin k) :
    tick M w * x w ≤ Speed.length (M++l) * a := by
  have h₁ (j) : 0 ≤ final M 1 j := zero_le_one.trans (final_tall (tall_one _) M j)
  have h₂ (j) : 0 ≤ final (M++l) 1 j := zero_le_one.trans (final_tall (tall_one _) _ j)
  calc
    _ ≤ final M 1 ⬝ᵥ x := Finset.single_le_sum (f:=fun j ↦ final M 1 j * x j)
      (fun j _ ↦ mul_nonneg (h₁ j) (hw.positive j).le) (Finset.mem_univ w)
    _ = final (M++l) 1 ⬝ᵥ X := by
      rw [(h.width_iff.mp hw).2,dotProduct_mulVec,final_append]
      rfl
    _ ≤ _ := by
      rw [Speed.length,Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ht j) (h₂ j)

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
