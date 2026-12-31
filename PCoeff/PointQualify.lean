module

public import PCoeff.PointProbe
public import PCoeff.PointExposed

/-! # A terminal pattern with the extra test is qualified -/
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


theorem qualified (hx : Extra p i j x z Q R u F I)
    (hw : F ⊆ I → small p i x z R u (I \ F)) : Qualified p i x z Q R u := by
  intro G K X b a hr ha
  by_cases hf : F ⊆ I
  · have he : (I \ F).Nonempty := by
      obtain ⟨n,hn,hn'⟩ := Finset.not_subset.mp (fun hh ↦ h.apart (Finset.Subset.antisymm hf hh))
      exact ⟨n,Finset.mem_sdiff.mpr ⟨hn,hn'⟩⟩
    have hj : j ∉ I := fun hh ↦ (show j ∉ outer i j by simp [outer]) (h.exterior hh)
    have h₁ : j ∉ I \ F := by simp [hj]
    have h₂ : j ∉ F := fun hh ↦ hj (hf hh)
    have hu : F ∪ (I \ F) = I := by
      ext m
      by_cases hm : m ∈ F
      · simp [hm,hf hm]
      simp [hm]
    have hI := hr.short _ (hw hf)
    obtain ⟨o,ho⟩ := he
    refine ⟨ha.strict (ha.double h.last (ha.pos o) le_rfl (h.probe hr ho) hI ho h₁),?_⟩
    refine ha.nested h.last hI (hr.short _ h.left) (hr.unit _ (h.residual I (.inr rfl)))
      h₁ h₂ (by simp [outer]) ⟨o,ho⟩ ?_ ?_ ?_ (by rw [hu]; exact h.location)
      (by rw [hu]; exact h.start_chain hr) (fun _ hm ↦ h.probe hr hm) ?_
    · exact Finset.disjoint_left.mpr (fun _ hm ht ↦ (Finset.mem_sdiff.mp ht).2 hm)
    · exact Finset.disjoint_left.mpr (fun _ hm ht ↦
        (Finset.mem_sdiff.mp hm).2 (Finset.mem_sdiff.mp ht).1)
    · intro m
      rw [← or_assoc]
      by_cases hm : m ∈ I
      · exact .inl (Finset.mem_union.mp (by rwa [hu]))
      by_cases hm' : m ∈ outer i j
      · exact .inr (.inl (Finset.mem_sdiff.mpr ⟨hm',hm⟩))
      by_cases hi : m = i
      · exact .inr (.inr (by rw [hi,h.first]))
      have hj' : m = j := by simpa [outer,hi] using hm'
      exact .inr (.inr (by rw [hj',h.last]))
    intro n hn hm
    rcases hx hf n hn hm with hh|⟨S,hs,ht⟩|⟨S,hs,⟨m,hS⟩,ht⟩
    · exact .inl hh
    · exact .inr (.inl ((hr.short _ ht).ready hs (by simp)))
    exact .inr (.inr ⟨S,hr.localize _ _ ht,
      fun hh ↦ (show j ∉ outer i j \ I by simp [outer]) (hs hh),
      fun hh ↦ (Finset.mem_sdiff.mp (hs hh)).2 (Finset.mem_sdiff.mp hn).1,
      m,hS,h.location _ (Finset.mem_sdiff.mp (hs hS)).2⟩)
  exact h.exposed hf hr ha

end Pattern
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
