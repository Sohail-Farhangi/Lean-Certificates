module

public import PCoeff.ReefEnds

/-! # The three profile regions outside the nested difference -/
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


theorem front (hm : m ∈ F) : Q m ≤ K*u := by
  obtain ⟨n,hn⟩ := h.differs
  have h₁ := (Finset.mem_sdiff.mp hn).2
  exact (h.toPrice.bound (h.reserve hn).core h.small h.startF hm (by simp [h₁,h.selfF.2])).le

theorem outside (hm : m ∉ I) : 1 ≤ K*Q m := by
  by_cases he : m ∈ outer i j
  · obtain ⟨n,hn⟩ := h.differs
    exact h.toPrice.both h.first h.last h.neq (h.pos m)
      (h.iprobe _ (Finset.mem_sdiff.mpr ⟨he,hm⟩))
      (h.jsecond hn) h.startI (Finset.mem_sdiff.mp hn).1 h.selfI.1 h.selfI.2
  exact above_one h.cut (h.axis he).ge

theorem crossing (hf : ¬ F ⊆ I) (hm : m ∈ I) : Q m ≤ K*u := by
  obtain ⟨n,hn,hn'⟩ := Finset.not_subset.mp hf
  have hh := h.toPrice.double h.first (h.pos n) le_rfl
    (h.iprobe _ (Finset.mem_sdiff.mpr ⟨h.left hn,hn'⟩)) h.startF hn h.selfF.1
  exact (h.toPrice.bound hh.core h.small h.startI hm (by simp [hn',h.selfI.1])).le

theorem below (hn : n ∈ I \ F) (hm : m ∈ I \ F) (hz : Looks p w G R Z (Q n))
    (ht : Z ⊆ outer i j \ I) (he : Z.Nonempty) : 1 ≤ K*Q m := by
  obtain ⟨l,hl⟩ := he
  have hn' := (Finset.mem_sdiff.mp hn).1
  exact h.toPrice.offset h.first h.last h.neq (h.pos m) (h.iprobe l (ht hl))
    (h.jsecond hm) h.startI hn' h.selfI.1 h.selfI.2 hz hl
    (fun hh ↦ (show i ∉ outer i j \ I by simp [outer]) (ht hh))
    (fun hh ↦ (show j ∉ outer i j \ I by simp [outer]) (ht hh))
    (fun hh ↦ (Finset.mem_sdiff.mp (ht hh)).2 hn')

end Ridge

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
