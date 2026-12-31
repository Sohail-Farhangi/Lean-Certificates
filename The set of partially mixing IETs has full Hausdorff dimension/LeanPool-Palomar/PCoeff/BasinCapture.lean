module

public import PCoeff.BasinBrief

/-! # Inclusion in the finite cover using one observed short sum -/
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


theorem brief_capture (d : Port p E J q) (h : x ∈ raw (marked E J d.gap.val))
    (hw : Widths d.start x y) (hij : i ≠ j)
    (hW : U ≠ []) (hl : U.length ≤ 2*k)
    (h₁ : ∀ m, y m ≤ size (outer i j) R u m * y i)
    (h₂ : ∀ m, |undo d.start z m| * y i ≤ R * (height q (undo d.start z) ⬝ᵥ y))
    (h₃ : |spanLen U (undo d.start z)| * y i ≤ R*u * (height q (undo d.start z) ⬝ᵥ y)) :
    (x,z) ∈ briefHits p E J R u := by
  cases U with
  | nil => contradiction
  | cons a U =>
    let I : Index p := (⟨q,d.start,d.left⟩,⟨(i,j),hij⟩,a,⟨U,by simp at hl; omega⟩)
    refine mem_iUnion.mpr ⟨I,mem_iUnion.mpr ⟨d,h,?_⟩⟩
    have he : undo d.start x = y := by rw [(d.left.width_iff.mp hw).2,cancel' d.left]
    rw [Dock.shift,he]
    change (y,undo d.start z) ∈ slab q i (reflect a (probe U a)) (size (outer i j) R u)
      (size {a} R u)
    have hy := (d.left.width_iff.mp hw).1
    intro m
    simp only [reflect_at,abs_of_pos (hy _)]
    refine ⟨h₁ m,?_⟩
    by_cases hm : m = a
    · subst m
      simp only [ite_true,abs_neg,size,Finset.mem_singleton]
      exact (mul_le_mul_of_nonneg_right (probe_le U a _) (hy i).le).trans h₃
    simpa [hm,size] using h₂ m

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
