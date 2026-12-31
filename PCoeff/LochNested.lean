module

public import PCoeff.LochRange
public import PCoeff.LochMiddle

/-! # The nested-prefix alternative -/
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


theorem nested (hj : Q j = 1)
    (hi : Looks p w G R I u) (hf : Looks p w G R F u) (hz : Looks p w G R Z 1)
    (hj₁ : j ∉ I) (hj₂ : j ∉ F) (hj₃ : j ∉ Z)
    (he : I.Nonempty) (hi₁ : Disjoint F I) (hi₂ : Disjoint Z I)
    (hc : ∀ m, m ∈ F ∨ m ∈ I ∨ m ∈ Z ∨ Q m = 1)
    (hl : ∀ m ∉ F ∪ I, 1 ≤ Q m) (hs : Reachable p w G R (F ∪ I) Q)
    (h₁ : ∀ m ∈ I, Ready p w G j ∅ (R*Q m))
    (ht : ∀ n ∈ I, (∀ m ∈ I, Q m ≤ Q n) →
      1 ≤ Q n ∨ Ready p w G j ∅ (R*u) ∨
        ∃ H₀, Looks p w G R H₀ (Q n) ∧ j ∉ H₀ ∧ n ∉ H₀ ∧ ∃ m ∈ H₀, 1 ≤ Q m) :
    Range Q K u := by
  obtain ⟨n,hn,hmax⟩ := Finset.exists_max_image I Q he
  have ha := h.double hj (h.pos n) le_rfl (h₁ _ hn) hi hn hj₁
  have hd : Disjoint F {n,j} := by simp [Finset.disjoint_left.mp hi₁.symm hn,hj₂]
  have hd' : Disjoint Z {n,j} := by simp [Finset.disjoint_left.mp hi₂.symm hn,hj₃]
  refine ⟨h.floor ha hl hs,?_,?_⟩
  · intro m
    rcases hc m with hm|hm|hm|hm
    · exact (h.limit hf hm).le
    · exact (h.limit hi hm).le
    · exact (h.capped ha.core hz hm hd').le
    exact hm.trans_le h.cut
  intro m
  by_cases hm : m ∈ F ∪ I
  · rcases Finset.mem_union.mp hm with hm|hm
    · exact .inl (h.bound ha.core h.small hf hm hd).le
    exact h.middle hj hi hj₁ h₁ hn hmax (ht n hn hmax) hm
  exact .inr (above_one h.cut (hl m hm))
end Price

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
