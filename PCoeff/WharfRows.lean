module

public import PCoeff.WharfLetters

/-! # Reading both row decompositions -/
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

namespace Loch
variable {I F Z H₀ : Finset (Fin k)} {b₀ B₀ : ℝ}

namespace Point
variable {B₁ B₂ : List (Fin k)}

open Defect.Riding.Sea.Shoal
variable {D₁ : List (Fin k)}

namespace Wharf
variable (hwf : Wharf p i j A B C D₁)
include hwf


theorem left :
    A.toFinset ⊆ outer i j ∧ B.toFinset = outer i j \ A.toFinset ∧
    B.Nodup ∧ i ∉ A ∧ j ∉ A :=
  letters (by rw [← hwf.top]; exact hwf.valid.1) (fun m ↦ by rw [← hwf.top]; exact (hwf.valid.2.2 m).1)

theorem right :
    C.toFinset ⊆ outer i j ∧ D₁.toFinset = outer i j \ C.toFinset ∧
    D₁.Nodup ∧ j ∉ C ∧ i ∉ C := by
  rw [pair_outer i j]
  exact letters (by rw [← hwf.bot]; exact hwf.valid.2.1)
    (fun m ↦ by rw [← hwf.bot]; exact (hwf.valid.2.2 m).2)

theorem gap (hm : m ∈ B) : m ∈ outer i j ∧ m ∉ A.toFinset :=
  Finset.mem_sdiff.mp (hwf.left.2.1 ▸ List.mem_toFinset.mpr hm)

theorem within (hm : m ∈ C.toFinset \ A.toFinset) : m ∈ B :=
  List.mem_toFinset.mp (by
    rw [hwf.left.2.1]
    exact Finset.mem_sdiff.mpr ⟨hwf.right.1 (Finset.mem_sdiff.mp hm).1,(Finset.mem_sdiff.mp hm).2⟩)

theorem home : Prior p.top j A.toFinset :=
  ⟨A,B++[i],by simp [hwf.top],rfl⟩

theorem away : Prior p.bottom i C.toFinset :=
  ⟨C,D₁++[j],by simp [hwf.bot],rfl⟩

end Wharf
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
