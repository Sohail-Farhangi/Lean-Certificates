module

public import PCoeff.DuskClear
public import PCoeff.EdgeConserve

/-! # A near cancellation is necessary when a whole set becomes narrow -/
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

namespace Dusk
variable {S : Finset (Fin k)} {δ D : ℝ}

theorem necessary (h : Walk p l q) (hp : p.Valid) (hw : Widths l x X)
    (hc : Clear p l x δ) (hb : 0 ≤ b) (hd : 0 ≤ δ)
    (hh : ∀ m ∈ S, X m ≤ b) (hg : ∀ m ∉ S, k*b ≤ δ * X m) :
    Close p x S b ∧ (∀ i j, Ends p i j → i ∉ S → ∀ m ∈ S, x m ≤ b) := by
  induction h generalizing x with
  | nil =>
    rw [hw.2.symm] at hh
    exact ⟨close_of_small hp hw.1 hb hh,fun _ _ _ _ ↦ hh⟩
  | @cons p r q e l he h ih =>
    obtain ⟨y,hy,hw'⟩ := hw
    obtain ⟨h₁,h₂⟩ := ih (he.valid hp) hw' (hc.tail he hy)
    by_cases hi : e.winner ∈ S
    · have hj : e.loser ∈ S := by
        by_contra hn
        exact hc.block he hp hy hi hn h₁ ((hg _ hn).trans
          (mul_le_mul_of_nonneg_left (Edge.width_mono hw' _) hd))
      refine ⟨h₁.keep he hp hy hi hj,?_⟩
      intro i j ht hu
      rcases he.ends.eq_or_swap ht with h'|h'
      · exact (hu (h'.1 ▸ hi)).elim
      exact (hu (h'.2 ▸ hj)).elim
    obtain ⟨j,_,ht⟩ := he.carries
    have hs : ∀ m ∈ S, x m ≤ b := by
      intro m hm
      rw [← hy.2.2.2 _ (show m ≠ e.winner from fun h ↦ hi (h ▸ hm))]
      exact h₂ _ j ht hi m hm
    exact ⟨close_of_small hp hy.1 hb hs,fun _ _ _ _ ↦ hs⟩

theorem alarm_or_close (h : Walk p l q) (hp : p.Valid) (hw : Widths l x X)
    (hD : Speed.length l ≤ D) (hb : 0 ≤ b) (hd : 0 ≤ δ)
    (hh : ∀ m ∈ S, X m ≤ b) (hg : ∀ m ∉ S, k*b ≤ δ * X m) :
    Close p x S b ∨ ∃ r, Reach p r ∧ ∃ σ i j,
      x ∈ Hazard.Span.alarm (diff r σ i j) p D δ := by
  by_cases hc : Close p x S b
  · exact Or.inl hc
  right
  by_contra! hn
  exact hc (necessary h hp hw (clear_of hD hn) hb hd hh hg).1

end Dusk

end Strand

end Hinge

end Prism
end PMix.Fixed
