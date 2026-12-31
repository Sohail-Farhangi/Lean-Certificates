module

public import PCoeff.MoorPaid

/-! # Every occurrence in the short word can be the pivot -/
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


theorem beam_word (hx : ∀ x z, (x,z) ∈ G → 0 < x w)
    (hr : restricts p w G (read A) a) : Beam p w G A a := by
  intro m hm S hS
  obtain ⟨U,V,rfl⟩ := List.append_of_mem hm
  have he (z : Space k) : read (m::(U++V)) z = read (U++m::V) z := by
    simp only [read_apply,spanLen,List.map_cons,List.map_append,List.sum_append,List.sum_cons]
    ring
  refine ⟨probe (U++V) m,probe_one ..,?_,?_⟩
  · intro v z hv
    have hm' : (U++m::V).map v = (U++m::V).map z := by
      exact List.map_congr_left fun n hn ↦ hv _ (hS n hn)
    simp only [probe,LinearMap.smul_apply,he,read_apply,spanLen,hm']
  intro x z hg
  have hh := probe_le (U++V) m z
  rw [← read_apply,he] at hh
  exact (mul_le_mul_of_nonneg_right hh (hx _ _ hg).le).trans (hr x z hg)

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
