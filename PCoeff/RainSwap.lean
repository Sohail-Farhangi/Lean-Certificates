module

public import PCoeff.RankSample

/-! # The strict two-point improvement in an ordered matching -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

namespace Rain
variable {F G : Set ℝ}

open Prism.Hinge.Rank
variable {P Q : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}


def work (P Q : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :=
  ∑ i, (Q (σ i) - P i)^2

theorem best {σ : Equiv.Perm (Fin n)} (h : ∀ τ, work P Q σ ≤ work P Q τ) :
    Aligned P (Q ∘ σ) := by
  intro i j hij
  by_contra! h'
  simp only [Function.comp_apply] at h'
  have he : i ≠ j := ne_of_apply_ne _ hij.ne
  let τ := (Equiv.swap i j).trans σ
  have hj : j ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨he.symm,Finset.mem_univ _⟩
  have hc : ∑ l ∈ (Finset.univ.erase i).erase j, (Q (τ l) - P l)^2 =
      ∑ l ∈ (Finset.univ.erase i).erase j, (Q (σ l) - P l)^2 := by
    apply Finset.sum_congr rfl
    intro l hl
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp hl
    have hi := (Finset.mem_erase.mp h₂).1
    simp [τ,Equiv.swap_apply_of_ne_of_ne hi h₁]
  have hb := h τ
  unfold work at hb
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),← Finset.add_sum_erase _ _ hj,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),← Finset.add_sum_erase _ _ hj,hc] at hb
  rw [show τ i = σ j by simp [τ],show τ j = σ i by simp [τ]] at hb
  nlinarith only [hb,mul_pos (sub_pos.mpr hij) (sub_pos.mpr h')]

end Rain
end Harbor
end RankBand
end PMix.Fixed
