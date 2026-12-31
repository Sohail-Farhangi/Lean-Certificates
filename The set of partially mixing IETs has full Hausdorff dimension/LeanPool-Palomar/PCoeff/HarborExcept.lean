module

public import PCoeff.HarborSelect
public import Mathlib.Combinatorics.Hall.Finite

/-! # Matching all but one source in a deficient family -/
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

open Prism.Hinge.Strand
variable {A G B : Set ℝ}


open scoped Classical

theorem match_except (D : Fin k → Finset (Fin k))
    (h : ∀ I : Finset (Fin k), I.card ≤ (I.biUnion D).card+1) :
    ∃ v : Fin k → Option (Fin k), Function.Injective v ∧
      ∀ i j, v i = some j → j ∈ D i := by
  let E (i) := insert (none : Option (Fin k)) ((D i).image some)
  have hh : ∀ I : Finset (Fin k), I.card ≤ (I.biUnion E).card := by
    intro I
    rcases I.eq_empty_or_nonempty with he|⟨i,hi⟩
    · simp [he]
    let J := (I.biUnion D).image some
    have hs : insert (none : Option (Fin k)) J ⊆ I.biUnion E := by
      intro z hz
      apply Finset.mem_biUnion.mpr
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact ⟨i,hi,Finset.mem_insert_self ..⟩
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨l,hl,hm⟩ := Finset.mem_biUnion.mp hj
      exact ⟨l,hl,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hm)⟩
    apply le_trans _ (Finset.card_le_card hs)
    rw [Finset.card_insert_of_notMem (by simp [J]),
      show J.card = (I.biUnion D).card from Finset.card_image_of_injective _ (Option.some_injective _)]
    exact h I
  obtain ⟨v,hv,he⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' E).mp hh
  refine ⟨v,hv,fun i j hj ↦ ?_⟩
  have h₁ := he i
  simpa [E,hj] using h₁

end Harbor
end RankBand
end PMix.Fixed
