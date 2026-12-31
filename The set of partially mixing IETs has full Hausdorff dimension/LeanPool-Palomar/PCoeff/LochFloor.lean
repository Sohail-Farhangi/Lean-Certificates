module

public import PCoeff.LochPrice
public import PCoeff.LochCascade

/-! # Obtaining the lower tail from a reserved pivot -/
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


theorem floor (hr : Anchor p w G X Q R b u H₀)
    (hi : ∀ n ∉ I, 1 ≤ Q n)
    (hs : ∀ S ⊆ I, S.Nonempty → ∃ m ∈ S, ∃ F : Finset (Fin k),
      Looks p w G R F (Q m) ∧ ∃ n ∈ F, n ∉ S)
    (m : Fin k) : u ≤ K^k * Q m := by
  have hc : Cascade I Q K u := by
    intro S hS hn
    obtain ⟨o,ho,F,hf,n,hF,hn'⟩ := hs S hS hn
    refine ⟨o,ho,?_⟩
    by_cases he : Disjoint F H₀
    · exact .inr ⟨n,hn',(h.bound hr.core (h.pos o) hf hF he).le⟩
    exact .inl (h.high (hr.cross (h.pos o) hf he)).le
  have hb := hc.fill h.cut h.pos (Finset.Subset.refl I)
    (a:=1) (fun n hn ↦ by rw [one_mul]; exact h.unit.trans (hi n hn)) le_rfl m
  rw [mul_one] at hb
  have hI : I.card ≤ k := by simpa using Finset.card_le_univ I
  exact hb.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.cut hI) (h.pos m).le)
end Price

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
