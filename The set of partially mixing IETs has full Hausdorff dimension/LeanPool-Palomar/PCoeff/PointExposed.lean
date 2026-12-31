module

public import PCoeff.PointPattern
public import PCoeff.PointChain

/-! # The exposed-prefix case is qualified -/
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

namespace Pattern
variable (h : Pattern p i j x z Q R u F I)
include h


theorem start_chain (hr : Readout p i x z Q R u G K) : Reachable p i G K I Q :=
  chain h.valid h.unsplit (fun hm ↦ (show i ∉ outer i j by simp [outer]) (h.exterior hm))
    h.cone h.pivot.le h.cover hr

theorem exposed (hf : ¬ F ⊆ I) : Qualified p i x z Q R u := by
  intro G K X b a hr ha
  obtain ⟨n,hn,hni⟩ := Finset.not_subset.mp hf
  have h₁ := hr.short F h.left
  refine ⟨ha.strict (ha.single h₁ hn (h.location n hni)),?_⟩
  refine ha.separate (hr.short I h.right) h₁ (hr.unit _ (h.residual F (.inl rfl))) hn hni
    (by simp [hn]) ?_ h.location (h.start_chain hr)
  intro m
  by_cases hm : m ∈ F
  · exact .inl hm
  by_cases he : m ∈ outer i j
  · exact .inr (.inl (Finset.mem_sdiff.mpr ⟨he,hm⟩))
  by_cases hi : m = i
  · exact .inr (.inr (by rw [hi,h.first]))
  have hj : m = j := by simpa [outer,hi] using he
  exact .inr (.inr (by rw [hj,h.last]))

end Pattern
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
