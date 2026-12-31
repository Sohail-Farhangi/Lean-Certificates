module

public import PCoeff.RankObstruction
public import PCoeff.RankEvolve
public import PCoeff.RankDeck

/-! # Reading ranks through sorted permutations -/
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

open Prism.Hinge.Rank
variable {P Q : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}


theorem strict_aligned (h : Aligned P Q) (hp : Function.Injective P)
    (hq : Function.Injective Q) (i j : Fin n) : P i < P j ↔ Q i < Q j := by
  refine ⟨fun he ↦ lt_of_le_of_ne (h _ _ he) (hq.ne (ne_of_apply_ne _ he.ne)),fun he ↦ ?_⟩
  by_contra! hh
  rcases hh.eq_or_lt with hl|hl
  · exact he.ne (congrArg Q (hp hl).symm)
  exact he.not_ge (h _ _ hl)

def sample (T : ℝ → ℝ) (n : ℕ) (a : ℝ) (i : Fin n) := T^[i.val] a

theorem sample_inj (ha : Function.Injective (fun l : ℕ ↦ T^[l] a)) (n : ℕ) :
    Function.Injective (sample T n a) :=
  fun _ _ he ↦ Fin.ext (ha he)

theorem rank_sample (T : ℝ → ℝ) (n : ℕ) (a t : ℝ) :
    rank T n a t = ∑ i, probe t (sample T n a i) := by
  exact (Fin.sum_univ_eq_sum_range (fun i ↦ probe t (T^[i] a)) n).symm

theorem rank_equiv (h : Aligned (sample T n a) (sample T n b ∘ σ))
    (hp : Function.Injective (sample T n a)) (hq : Function.Injective (sample T n b)) (i : Fin n) :
    rank T n a (sample T n a i) = rank T n b (sample T n b (σ i)) := by
  rw [rank_sample,rank_sample,← Equiv.sum_comp σ (fun j ↦ probe (sample T n b (σ i)) (sample T n b j))]
  apply Finset.sum_congr rfl
  intro j _
  have he := strict_aligned h hp (hq.comp σ.injective) j i
  simp only [Function.comp_apply] at he
  simp only [probe,he]

end RankBand

end PMix.Fixed
