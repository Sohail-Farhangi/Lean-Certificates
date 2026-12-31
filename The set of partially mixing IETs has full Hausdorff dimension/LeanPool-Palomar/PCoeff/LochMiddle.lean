module

public import PCoeff.LochCompensate
public import PCoeff.LochLimit

/-! # No unsupported block of middle scales -/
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

namespace Price
variable (h : Price p w G X Q R b K u)
include h


theorem middle (hj : Q j = 1) (hi : Looks p w G R I u) (hj' : j ∉ I)
    (h₁ : ∀ m ∈ I, Ready p w G j ∅ (R*Q m))
    (hn : n ∈ I) (hmax : ∀ m ∈ I, Q m ≤ Q n)
    (ht : 1 ≤ Q n ∨ Ready p w G j ∅ (R*u) ∨
       ∃ H₀, Looks p w G R H₀ (Q n) ∧ j ∉ H₀ ∧ n ∉ H₀ ∧ ∃ m ∈ H₀, 1 ≤ Q m)
    (hm : m ∈ I) : Q m ≤ K*u ∨ 1 ≤ K*Q m := by
  rcases ht with hh|hh|⟨Z,hz,hz',hz'',l,hl,hl'⟩
  · exact .inr (hh.trans (h.ratio hj (h.pos m) (h₁ m hm) hi hn hj').le)
  · exact .inl ((hmax m hm).trans (h.ratio hj h.small hh hi hn hj').le)
  exact .inr (h.compensate hj (h.pos m) (h₁ m hm) hi hn hj' hz hl hl' hz' hz'')
end Price

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
