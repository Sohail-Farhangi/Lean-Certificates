module

public import PCoeff.WharfData

/-! # Dividing the exterior letters into a prefix and a gap -/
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


theorem letters (hn : (A++(j::B)++[i]).Nodup) (hh : ∀ m, m ∈ A++(j::B)++[i]) :
    A.toFinset ⊆ outer i j ∧ B.toFinset = outer i j \ A.toFinset ∧
    B.Nodup ∧ i ∉ A ∧ j ∉ A := by
  have hi : i ∉ A++(j::B) := fun h ↦ hn.disjoint h List.mem_cons_self
  have hn' := (List.nodup_append'.mp hn).1
  have hj : j ∉ A := fun h ↦ hn'.disjoint h List.mem_cons_self
  have hb := List.nodup_cons.mp (List.nodup_append'.mp hn').2.1
  have hi' : i ∉ A := fun h ↦ hi (List.mem_append_left _ h)
  refine ⟨?_,?_,hb.2,hi',hj⟩
  · intro m hm
    rw [List.mem_toFinset] at hm
    simp [outer,show m ≠ i by rintro rfl; contradiction,show m ≠ j by rintro rfl; contradiction]
  ext m
  simp only [List.mem_toFinset,outer,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_univ,and_true]
  specialize hh m
  simp only [List.mem_append,List.mem_cons] at hh
  constructor
  · intro hm
    exact ⟨⟨fun he ↦ hb.1 (he ▸ hm),fun he ↦ hi (by simp [← he,hm])⟩,
      fun ht ↦ hn'.disjoint ht (List.mem_cons_of_mem _ hm)⟩
  tauto
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
