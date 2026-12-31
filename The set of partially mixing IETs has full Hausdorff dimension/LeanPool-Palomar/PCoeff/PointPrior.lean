module

public import PCoeff.PointFront
public import PCoeff.CavityWinning

/-! # Finite subsets read off all prefix flags -/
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


theorem Prior.sum (hh : Prior A m F) (hn : A.Nodup) (z : Space k) :
    gather F z = position A z m := by
  obtain ⟨B,C,rfl,rfl⟩ := hh
  have he := (List.nodup_append'.mp hn).1
  have hm : m ∉ B := fun h ↦ hn.disjoint h List.mem_cons_self
  rw [position_at _ _ hm,gather_at,List.sum_toFinset _ he]
  rfl

theorem Prior.later (hh : Prior A j F) (hm : m ∈ A) (hn : m ∉ F) (hj : m ≠ j) :
    ∃ S, Prior A m S ∧ j ∈ S := by
  obtain ⟨B,C,rfl,rfl⟩ := hh
  have he : m ∉ B := by simpa using hn
  obtain ⟨U,V,rfl⟩ := List.append_of_mem
    ((List.mem_cons.mp ((List.mem_append.mp hm).resolve_left he)).resolve_left hj)
  exact ⟨(B++j::U).toFinset,⟨B++j::U,V,by simp,rfl⟩,by simp⟩

theorem flag (hp : p.Valid) (hc : z ∈ cone p)
    (h : Prior p.top m F ∨ Prior p.bottom m F) : |gather F z| ≤ height p z m := by
  rcases h with h|h
  · rw [h.sum hp.1]
    exact (prefix_le hc m).1
  rw [h.sum hp.2.1]
  exact (prefix_le hc m).2
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
