module

public import PCoeff.WharfRows

/-! # Moving a prefix sum back across the comparison -/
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


theorem witness (hm : m ∈ B++[i]) :
    ∃ S, Prior p.top m S ∧ j ∈ S ∧ i ∉ S := by
  obtain ⟨U,V,he⟩ := List.append_of_mem hm
  have hn := hwf.valid.1
  rw [hwf.top] at hn
  have hU : i ∉ U := by
    have hs : (B++[i]).Nodup := by
      rw [List.append_assoc,List.cons_append] at hn
      exact (List.nodup_cons.mp (List.nodup_append'.mp hn).2.1).2
    have hl : i ∈ m::V := by
      have hh : Terminal (B++[i]) i := ⟨B,rfl⟩
      cases V using List.reverseRecOn with
      | nil =>
        have h' : Terminal (B++[i]) m := ⟨U,he⟩
        simp [PMix.Fixed.Defect.Riding.Ports.last_unique hh h']
      | append_singleton L n =>
        have h' : Terminal (B++[i]) n := ⟨U++m::L,by simpa using he⟩
        simp [PMix.Fixed.Defect.Riding.Ports.last_unique hh h']
    rw [he] at hs
    exact fun h ↦ hs.disjoint h hl
  have h₀ := hwf.left.2.2.2.1
  exact ⟨(A++j::U).toFinset,⟨A++j::U,V,by rw [hwf.top,List.append_assoc,List.cons_append,he]; simp,rfl⟩,by simp,by simp [h₀,hwf.different,hU]⟩

end Wharf
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
