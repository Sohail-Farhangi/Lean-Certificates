module

public import PCoeff.LochAnchor
public import PCoeff.LochFloor
public import PCoeff.LochLimit

/-! # Two possible scales for every exterior coordinate -/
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


def Reachable (p : Rows (Fin k)) (w : Fin k) (G : Set (Joint k))
    (R : ℝ) (I : Finset (Fin k)) (Q : Space k) :=
  ∀ S ⊆ I, S.Nonempty → ∃ m ∈ S, ∃ F : Finset (Fin k),
    Looks p w G R F (Q m) ∧ ∃ n ∈ F, n ∉ S

structure Range (Q : Space k) (K u : ℝ) : Prop where
  low : ∀ m, u ≤ K^k * Q m
  high : ∀ m, Q m ≤ K
  either : ∀ m, Q m ≤ K*u ∨ 1 ≤ K*Q m

theorem above_one (hK : 1 ≤ K) (hq : 1 ≤ a) : 1 ≤ K*a :=
  one_le_mul_of_one_le_of_one_le hK hq

theorem Price.separate (h : Price p w G X Q R b K u)
    (hi : Looks p w G R I u) (hf : Looks p w G R F u) (hz : Looks p w G R Z 1)
    (hn : n ∈ F) (hn' : n ∉ I) (hn'' : n ∉ Z)
    (hc : ∀ m, m ∈ F ∨ m ∈ Z ∨ Q m = 1)
    (hl : ∀ m ∉ I, 1 ≤ Q m) (hs : Reachable p w G R I Q) : Range Q K u := by
  have ha := h.single hf hn (hl n hn')
  refine ⟨h.floor ha hl hs,?_,?_⟩
  · intro m
    rcases hc m with hm|hm|hm
    · exact (h.limit hf hm).le
    · exact (h.capped ha.core hz hm (by simpa using hn'')).le
    exact hm.trans_le h.cut
  intro m
  by_cases hm : m ∈ I
  · exact .inl (h.bound ha.core h.small hi hm (by simpa using hn')).le
  exact .inr (above_one h.cut (hl m hm))

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
