module

public import PCoeff.FilSplit

/-! # Single narrow coordinate along a suffix without its wins -/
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

variable {R : ℝ}


theorem inert (h : Walk p l q) (hi : ∀ e ∈ l, e.winner ≠ j) (z : Fin k → ℝ) :
    (product ℝ l *ᵥ z) j = z j := by
  induction h with
  | nil => simp [product]
  | @cons p r q e l he h ih =>
    rw [show product ℝ (e::l) = e.matrix ℝ * product ℝ l by rfl,← mulVec_mulVec,
      Arrow.mul_other _ _ (hi e List.mem_cons_self).symm]
    exact ih fun f hf ↦ hi f (List.mem_cons_of_mem _ hf)

theorem gained (h : Walk p l q) (hw : Widths l x X)
    (hb : ∀ i, i ≠ j → d ≤ X i) (hj : ∃ e ∈ l, e.winner = j) :
    d ≤ x j := by
  induction h generalizing x with
  | nil => simp at hj
  | @cons p r q e l he h ih =>
    obtain ⟨y,hs,hw⟩ := hw
    obtain ⟨f,hf,hf'⟩ := hj
    rcases List.mem_cons.mp hf with rfl|hf
    · subst j
      have hm := (hb _ he.1.symm).trans (width_mono hw _)
      rw [hs.2.2.2 _ he.1.symm] at hm
      exact hm.trans hs.2.1.le
    exact (ih hw ⟨f,hf,hf'⟩).trans (width_mono
      (show Widths [e] x y from ⟨y,hs,(he.width_iff.mp hs).1,rfl⟩) j)

end Strand

end Hinge

end Prism
end PMix.Fixed
