module

public import PCoeff.FogRow

/-! # Only the final two labels can be mutually invisible -/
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


theorem Only.adjacent (h : Only A B w x) (hi : Terminal A i) (hn : A.Nodup)
    (hf : ∀ m, m ∈ A) (hj : Terminal B j) (hb : B.Nodup)
    (hg : ∀ m, m ∈ B) (hne : i ≠ j) (hx : x ≠ 0) : After B i j := by
  have hm := h.pure hi hn hf hx
  have hh := hi.total hn hf x
  rw [h.1 _,zero_add] at hh
  have hh' := hj.total hb hg x
  rw [h.at_end hi hn hf hne.symm,add_zero,← hh] at hh'
  have hw : j = w := by
    by_contra hj'
    exact hm (hh'.symm.trans (h.2 j hj'))
  subst w
  obtain ⟨m,ht⟩ := hj.next hb hg hne
  have he := ht x
  rw [h.2 i hne,zero_add] at he
  by_cases hm' : m = j
  · rwa [hm'] at ht
  exact (hm (he.symm.trans (h.2 m hm'))).elim

end Strand

end Hinge

end Prism
end PMix.Fixed
