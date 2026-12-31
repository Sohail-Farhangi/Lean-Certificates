module

public import PCoeff.RankRun
public import PCoeff.MosaicPreserves

/-! # Strict rank comparisons form sets closed from the left -/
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


def ahead (T : ℝ → ℝ) (n : ℕ) (a b : ℝ) : Set ℝ :=
  {t | rank T n b t < rank T n a t}

theorem ahead_meas (T : ℝ → ℝ) (n : ℕ) (a b : ℝ) : MeasurableSet (ahead T n a b) := by
  have he (x : ℝ) : Measurable (rank T n x) := by
    apply Finset.measurable_fun_sum
    intro j _
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const
  exact measurableSet_lt (he b) (he a)

theorem left_rank (T : ℝ → ℝ) (n : ℕ) (a t : ℝ) :
    ∃ c < t, ∀ u ∈ Ioc c t, rank T n a u = rank T n a t := by
  induction n with
  | zero => exact ⟨t-1,by linarith,fun u _ ↦ by simp [rank]⟩
  | succ n ih =>
    obtain ⟨c,hc,he⟩ := ih
    have h (y) : ∃ r < t, ∀ u ∈ Ioc r t, probe u y = probe t y := by
      by_cases hy : y < t
      · exact ⟨y,hy,fun _ hu ↦ by simp [probe,hu.1,hy]⟩
      exact ⟨c,hc,fun _ hu ↦ by simp [probe,hy,not_lt.mpr (hu.2.trans (not_lt.mp hy))]⟩
    obtain ⟨r,hr,hg⟩ := h (T^[n] a)
    refine ⟨max c r,max_lt hc hr,?_⟩
    rintro u ⟨hu,ht⟩
    obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hu
    simp only [rank,Finset.sum_range_succ,hg u ⟨h₂,ht⟩]
    exact congrArg (· + probe t (T^[n] a)) (he u ⟨h₁,ht⟩)

end Rain
end Harbor
end RankBand
end PMix.Fixed
