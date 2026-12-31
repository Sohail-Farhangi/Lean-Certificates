module

public import PCoeff.RankInside
public import PCoeff.RankSample

/-! # Every rank in a second itinerary is represented on the sorted orbit -/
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


theorem find_start (h₁ : Function.Injective (fun l : ℕ ↦ T^[l] a))
    (h₂ : Function.Injective (fun l : ℕ ↦ T^[l] b)) (hn : 0 < n) :
    ∃ i, rank T n a a = rank T n b (sample T n b i) := by
  obtain ⟨σ,hσ⟩ := sorted (sample T n a) (sample T n b)
  exact ⟨σ ⟨0,hn⟩,rank_equiv hσ (sample_inj h₁ n) (sample_inj h₂ n) ⟨0,hn⟩⟩

theorem next_inj (hi : Function.Injective (fun l : ℕ ↦ T^[l] a)) :
    Function.Injective (fun l : ℕ ↦ T^[l] (T a)) := by
  intro i j he
  exact Nat.succ.inj (hi (show T^[i+1] a = T^[j+1] a by
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]; exact he))

end RankBand

end PMix.Fixed
