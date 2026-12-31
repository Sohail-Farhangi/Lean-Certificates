module

public import PCoeff.BasinEvent

/-! # On a section of unit width, control the pullback by an ordinary rectangle -/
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


theorem slab_sub (p : Rows (Fin k)) (w : Fin k) (P : Module.End ℝ (Space k))
    (hx : ∀ m, 0 ≤ X m) (hy : ∀ m, 0 ≤ Y m) :
    region p (slab p w P X Y) (readWidth w) ⊆
      chest (fun m ↦ 2*X m) ×ˢ (P ⁻¹' chest Y) := by
  rintro ⟨x,z⟩ ⟨_,⟨⟨h,ha⟩,hh⟩⟩
  have hw : x w ∈ Ioc (1:ℝ) 2 := hh
  have ht : height p z ⬝ᵥ x ≤ 1 := ha.2
  constructor
  · apply chest_in.mpr
    intro m
    refine (h m).1.trans ((mul_le_mul_of_nonneg_left hw.2 (hx m)).trans_eq (mul_comm ..))
  apply chest_in.mpr
  intro m
  exact (le_mul_of_one_le_right (abs_nonneg _) hw.1.le).trans
    ((h m).2.trans (mul_le_of_le_one_right (hy m) ht))

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
