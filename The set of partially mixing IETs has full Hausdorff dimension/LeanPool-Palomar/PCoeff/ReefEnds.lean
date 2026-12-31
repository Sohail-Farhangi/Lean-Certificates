module

public import PCoeff.ReefRidge

/-! # The first factor of the defect and bounds on both ends of the profile -/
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

namespace Ridge
variable (h : Ridge p w G X Q R b K u i j F I)
include h


theorem selfF : i ∉ F ∧ j ∉ F :=
  ⟨fun hh ↦ (show i ∉ outer i j by simp [outer]) (h.left hh),
   fun hh ↦ (show j ∉ outer i j by simp [outer]) (h.left hh)⟩

theorem selfI : i ∉ I ∧ j ∉ I :=
  ⟨fun hh ↦ (show i ∉ outer i j by simp [outer]) (h.right hh),
   fun hh ↦ (show j ∉ outer i j by simp [outer]) (h.right hh)⟩

theorem reserve (hn : n ∈ I \ F) : Anchor p w G X Q R b u {n,j} :=
  h.toPrice.double h.last (h.pos n) le_rfl (h.jfree hn) h.startI
    (Finset.mem_sdiff.mp hn).1 h.selfI.2

theorem ends :
    1 < K ∧ (∀ m, u ≤ K^k * Q m) ∧ (∀ m, Q m ≤ K) := by
  obtain ⟨n,hn⟩ := h.differs
  have ha := h.reserve hn
  refine ⟨h.toPrice.strict ha,h.toPrice.floor ha (fun _ hm ↦ (h.axis hm).ge) h.links,?_⟩
  intro m
  by_cases hm : m ∈ I
  · exact (h.toPrice.limit h.startI hm).le
  by_cases he : m ∈ outer i j
  · have hn' := (Finset.mem_sdiff.mp hn).1
    exact (h.toPrice.capped ha.core h.funds (Finset.mem_sdiff.mpr ⟨he,hm⟩)
      (by simp [hn',outer])).le
  exact (h.axis he).trans_le h.cut

end Ridge

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
