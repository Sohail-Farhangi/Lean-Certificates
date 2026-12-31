module

public import PCoeff.FogTip

/-! # Testing the final coordinate using a second row -/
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


def Only (A B : List (Fin k)) (w : Fin k) (x : Fin k → ℝ) :=
  (∀ j, position A x j = 0) ∧ (∀ j, j ≠ w → position B x j = 0)

theorem Only.at_end (h : Only A B w x) (hi : Terminal A i) (hn : A.Nodup)
    (hf : ∀ m, m ∈ A) (hj : j ≠ i) : x j = 0 := by
  obtain ⟨m,hm⟩ := hi.next hn hf hj
  have he := hm x
  rwa [h.1 _,h.1 _,zero_add,eq_comm] at he

theorem Only.pure (h : Only A B w x) (hi : Terminal A i) (hn : A.Nodup)
    (hf : ∀ m, m ∈ A) (hx : x ≠ 0) : x i ≠ 0 := by
  intro he
  apply hx
  ext j
  by_cases hj : j = i
  · exact hj.symm ▸ he
  exact h.at_end hi hn hf hj

end Strand

end Hinge

end Prism
end PMix.Fixed
