module

public import PCoeff.MoorAway

/-! # Saving the ratio of the smallest to the largest scale -/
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


theorem Billed.couple (h : Billed p w G X (depth R Q) ∅ b) (hb : 0 ≤ b)
    (hR : 0 < R) (hu : 0 < u) (ha : 0 < a) (hl : ∀ n, a ≤ Q n)
    (hij : i ≠ j) (h₁ : Q i = 1) (h₂ : Q j = 1)
    (hi : Ready p w G i {j} (R*a)) (hj : Ready p w G j {i} (R*a))
    (hh : restricts p w G (gather (outer i j)) R) (ht : Beam p w G A (R*u))
    (hn : o ∈ A) (m : Fin k) :
    Paid p w G X (depth R Q) (b*u*a*(1/Q m)) := by
  by_cases h' : i ∈ A
  · exact (h.two hij h₁ h₂ hR hu ha (ht.base h') hj).extra hR h₁ h₂ hh m
  by_cases h'' : j ∈ A
  · rw [pair_outer i j] at hh
    exact (h.two hij.symm h₂ h₁ hR hu ha (ht.base h'') hi).extra hR h₂ h₁ hh m
  have hv := h.two hij h₁ h₂ hR ha ha hi.empty hj
  have he : 0 ≤ b*a*a := by positivity
  by_cases hm : m ∈ A
  · have hg (n) (hn : n ∈ A) : n ∉ ({i,j} : Finset (Fin k)) := by
      simp [show n ≠ i by rintro rfl; contradiction,show n ≠ j by rintro rfl; contradiction]
    refine (hv.take (hg _ hm) (ht m hm _ hg) hR hu).paid ?_
    have hs : 0 < Q m := ha.trans_le (hl m)
    calc
      _ = b*u*a*(1/Q m)*a := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ((hl i).trans_eq h₁)
  have hs := hv.away he hR hu ha hl ht hn h' h'' hh hm h₁ h₂
  rwa [show b*a*a*(1/Q m)*(u/a) = b*u*a*(1/Q m) by have h₀ : 0 < Q m := ha.trans_le (hl m); field_simp] at hs

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
