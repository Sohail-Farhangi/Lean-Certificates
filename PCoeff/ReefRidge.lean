module

public import PCoeff.ReefOffset

/-! # Probes contributed by the two rows at a pair of broad terminals -/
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


structure Ridge (p : Rows (Fin k)) (w : Fin k) (G : Set (Joint k)) (X Q : Space k)
    (R b K u : ℝ) (i j : Fin k) (F I : Finset (Fin k)) : Prop extends Price p w G X Q R b K u where
  neq : j ≠ i
  first : Q i = 1
  last : Q j = 1
  left : F ⊆ outer i j
  right : I ⊆ outer i j
  differs : (I \ F).Nonempty
  startF : Looks p w G R F u
  startI : Looks p w G R I u
  funds : Looks p w G R (outer i j \ I) 1
  links : Reachable p w G R (outer i j) Q
  jprobe : ∀ m ∈ outer i j \ F, ∃ S, j ∈ S ∧ i ∉ S ∧ Looks p w G R S (Q m)
  iprobe : ∀ m ∈ outer i j \ I, Ready p w G i ∅ (R*Q m)

namespace Ridge
variable (h : Ridge p w G X Q R b K u i j F I)
include h

theorem jfree (hn : n ∈ I \ F) : Ready p w G j ∅ (R*Q n) := by
  obtain ⟨hn₁,hn₂⟩ := Finset.mem_sdiff.mp hn
  obtain ⟨S,hS,_,he⟩ := h.jprobe n (Finset.mem_sdiff.mpr ⟨h.right hn₁,hn₂⟩)
  exact he.ready hS (by simp)

theorem jsecond (hn : n ∈ I \ F) : Ready p w G j {i} (R*Q n) := by
  obtain ⟨hn₁,hn₂⟩ := Finset.mem_sdiff.mp hn
  obtain ⟨S,hS,ht,he⟩ := h.jprobe n (Finset.mem_sdiff.mpr ⟨h.right hn₁,hn₂⟩)
  exact he.ready hS (by simpa using ht)

theorem axis (hm : m ∉ outer i j) : Q m = 1 := by
  by_cases h₁ : m = i
  · rw [h₁,h.first]
  rw [show m = j by simpa [outer,h₁] using hm,h.last]

end Ridge

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
