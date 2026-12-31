module

public import PCoeff.BasinBrief
public import PCoeff.CavitySeries

/-! # Triangular changes of coordinates for homogeneous constraints -/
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


def restricts (p : Rows (Fin k)) (w : Fin k) (G : Set (Joint k)) (D : ProbeSpace k) (a : ℝ) :=
  ∀ x z, (x,z) ∈ G → |D z| * x w ≤ a * (height p z ⬝ᵥ x)

def Fits (p : Rows (Fin k)) (w : Fin k) (G : Set (Joint k)) (Y : Space k)
    (S : Finset (Fin k)) :=
  ∃ P : Module.End ℝ (Space k), |LinearMap.det P| = 1 ∧
    (∀ m, m ∉ S → ∀ z, P z m = z m) ∧
    ∀ x z, (x,z) ∈ G → ∀ m, |P z m| * x w ≤ Y m * (height p z ⬝ᵥ x)

theorem fits_id (h : ∀ x z, (x,z) ∈ G → ∀ m, |z m| * x w ≤ Y m * (height p z ⬝ᵥ x)) :
    Fits p w G Y ∅ := ⟨LinearMap.id,by simp,fun _ _ _ ↦ rfl,h⟩

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
