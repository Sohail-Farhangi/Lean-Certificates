module

public import PCoeff.MoorPay

/-! # Paying with a normalized linear coordinate -/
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


def Ready (p : Rows (Fin k)) (w : Fin k) (G : Set (Joint k)) (i : Fin k)
    (S : Finset (Fin k)) (a : ℝ) :=
  ∃ D : ProbeSpace k, D (Pi.single i 1) = 1 ∧ Free D S ∧ restricts p w G D a

def depth (R : ℝ) (Q : Space k) : Space k := fun m ↦ R*Q m

theorem Billed.take (h : Billed p w G X (depth R Q) S b) (hi : i ∉ S)
    (hr : Ready p w G i S (R*a)) (hR : 0 < R) (ha : 0 < a) :
    Billed p w G X (depth R Q) (insert i S) (b * (a / Q i)) := by
  obtain ⟨D,hd,hf,hm⟩ := hr
  simpa only [depth,mul_div_mul_left _ _ hR.ne'] using h.pay hi hd hf hm (mul_pos hR ha)

theorem Ready.empty (h : Ready p w G i S a) : Ready p w G i ∅ a := by
  obtain ⟨D,hd,_,he⟩ := h
  exact ⟨D,hd,free_empty _,he⟩

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
