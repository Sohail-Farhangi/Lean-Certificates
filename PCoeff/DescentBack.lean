module

public import PCoeff.DescentApproach

/-! # Passing a narrow-width profile to an earlier configuration -/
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
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

namespace Descent
variable {S : Finset (Fin k)} {R : Rows (Fin k) → (Fin k → ℝ) → Prop}

variable {D E : ℕ → ℝ} {W Z : ℕ → Fin k → ℝ}


theorem Approach.back (h : Approach S q z D E W Z)
    (hb : ∀ᶠ n in atTop, Before p q e (W n) (Z n) (D n) (E n))
    (he : e.winner ∈ S → e.loser ∈ S) :
    Approach S p (e.matrix ℝ *ᵥ z) D E (fun n ↦ e.matrix ℝ *ᵥ W n)
      (fun n ↦ e.matrix ℝ *ᵥ Z n) := by
  have hge : ∀ᶠ n in atTop, ∀ i, W n i ≤ (e.matrix ℝ *ᵥ W n) i := by
    filter_upwards [h.widths] with n hn i
    by_cases hi : i = e.winner
    · rw [hi,Arrow.mul_winner]
      exact le_add_of_nonneg_right (hn _)
    rw [Arrow.mul_other _ _ hi]
  refine ⟨h.pos,?_,h.small,?_,?_,?_,hb.mono (fun _ hn ↦ hn.2.1)⟩
  · filter_upwards [h.widths,hge] with n hn ha i
    exact (hn i).trans (ha i)
  · intro j hj ε hε
    by_cases hj' : j = e.winner
    · subst j
      filter_upwards [h.tight _ hj (ε/2) (by positivity),
        h.tight _ (he hj) (ε/2) (by positivity)] with n ha hc
      rw [Arrow.mul_winner]
      linarith
    filter_upwards [h.tight _ hj ε hε] with n hn
    rwa [Arrow.mul_other _ _ hj']
  · intro j hj
    obtain ⟨c,hc,ht⟩ := h.big j hj
    refine ⟨c,hc,?_⟩
    filter_upwards [ht,hge] with n hn hg
    exact hn.trans (hg _)
  exact (Matrix.toLin' (e.matrix ℝ)).continuous_of_finiteDimensional.continuousAt.tendsto.comp h.lim

end Descent

end Strand

end Hinge

end Prism
end PMix.Fixed
