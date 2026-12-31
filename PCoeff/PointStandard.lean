module

public import PCoeff.LochWhole
public import PCoeff.FrameMinimal

/-! # Every standard chart and all its descendants are irreducible -/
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


theorem first_in (ha : A ≠ []) (he : i::V = A++B) : i ∈ A := by
  cases A with
  | nil => contradiction
  | cons j A =>
    exact List.mem_cons.mpr (.inl (List.cons.inj he).1)

theorem standard (hp : Standard p) (hq : Reach p q) : ¬ Order.split q := by
  refine no_split_reach hp.1 ?_ hq
  obtain ⟨hv,i,j,C,D,_,ht,hb⟩ := hp
  rintro ⟨A,B,V,W,h₁,h₂,hA,_,hW,he⟩
  have hi := he.mem_iff.mp (first_in hA (ht.symm.trans h₁))
  have hn := hv.2.1
  rw [h₂] at hn
  have hi' : i ∈ W := by
    have h := congrArg List.reverse (hb.symm.trans h₂)
    rw [← List.mem_reverse]
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append] at h
    exact first_in (by simpa using hW) h
  exact hn.disjoint hi hi'
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
