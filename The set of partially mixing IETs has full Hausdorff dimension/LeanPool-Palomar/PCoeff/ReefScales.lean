module

public import PCoeff.ReefCross

/-! # Dichotomy of scales without width truncation -/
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


theorem scales (hx : F ⊆ I → ∀ n ∈ I \ F, (∀ m ∈ I \ F, Q m ≤ Q n) →
    1 ≤ Q n ∨ Ready p w G j ∅ (R*u) ∨
    ∃ Z ⊆ outer i j \ I, Z.Nonempty ∧ Looks p w G R Z (Q n)) :
    1 < K ∧ Range Q K u := by
  obtain ⟨hs,hl,hh⟩ := h.ends
  refine ⟨hs,hl,hh,?_⟩
  intro m
  by_cases he : m ∈ I
  · by_cases hf : m ∈ F
    · exact .inl (h.front hf)
    by_cases ht : F ⊆ I
    · obtain ⟨n,hn,hmax⟩ := Finset.exists_max_image _ Q h.differs
      have hm := Finset.mem_sdiff.mpr ⟨he,hf⟩
      have hh' := (Finset.mem_sdiff.mp hn).1
      rcases hx ht n hn hmax with h₁|h₁|⟨Z,hz,hr,h₁⟩
      · exact .inr (h₁.trans (h.toPrice.ratio h.last (h.pos m)
          (h.jfree hm) h.startI hh' h.selfI.2).le)
      · exact .inl ((hmax m hm).trans
          (h.toPrice.ratio h.last h.small h₁ h.startI hh' h.selfI.2).le)
      exact .inr (h.below hn hm h₁ hz hr)
    exact .inl (h.crossing ht he)
  exact .inr (h.outside he)

end Ridge

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
