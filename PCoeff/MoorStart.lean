module

public import PCoeff.MoorReady

/-! # The height and width scales cancel in the initial volume -/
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


def widths (i j : Fin k) (R u : ℝ) (Q : Space k) : Space k :=
  fun m ↦ size (outer i j) R u m / Q m

def start (k : ℕ) (R u : ℝ) := (8*R^2)^k*u^(k-2)

theorem start_cost (hij : i ≠ j) (hQ : ∀ m, 0 < Q m) (R u : ℝ) :
    expense (widths i j R u Q) (depth R Q) = start k R u := by
  have he (m) : 4*(2*widths i j R u Q m*depth R Q m) =
      4*(2*size (outer i j) R u m * size ∅ R u m) := by
    have hm := (hQ m).ne'
    simp only [widths,depth,size,Finset.notMem_empty,ite_false,mul_one]
    field_simp
  have hc := count hij i
  rw [Finset.card_singleton] at hc
  unfold expense
  simp_rw [he]
  rw [sizes,Finset.card_empty,add_zero,show (outer i j).card = k-2 by omega]
  rfl

theorem start_nn (k : ℕ) (R : ℝ) (hu : 0 ≤ u) : 0 ≤ start k R u := by
  unfold start; positivity

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
