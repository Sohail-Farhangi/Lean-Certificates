module
public import Katznelson.Jury

/-! A monotone set of independent switches in a finite linear statistic. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset
variable {Λ ι α : Type} [Fintype α]

def coins (key : α → Λ) (cost : α → ℝ) (z : Λ → Bool) :=
  ∑ a, if z (key a) then cost a else 0

theorem coins_rise (key : α → Λ) (cost : α → ℝ) (e : ι ↪ Λ)
    (hit : ∀ i, ∃ a, key a = e i)
    (pos : ∀ a i, key a = e i → 1/2 ≤ cost a) (z : Λ → Bool) :
    Rises (fun S => coins key cost (put e z S)) := by
  classical
  intro S T h
  obtain ⟨j,hj,hj'⟩ := exists_of_ssubset h
  obtain ⟨b,hb⟩ := hit j
  change coins _ _ _ + _ ≤ coins _ _ _
  rw [← le_sub_iff_add_le',coins,coins,← sum_sub_distrib]
  apply le_trans _ (single_le_sum _ (mem_univ b))
  · simp only [hb,put_in,hj,hj',↓reduceIte,sub_zero]
    exact pos _ _ hb
  intro a _
  by_cases he : key a ∈ Set.range e
  · obtain ⟨i,hi⟩ := he
    have hc := pos a i hi.symm
    rw [← hi]
    by_cases hs : i ∈ S
    · simp [put_in,hs,h.subset hs]
    by_cases ht : i ∈ T
    · simp [put_in,ht,hs]; linarith
    simp [put_in,ht,hs]
  rw [put_out _ _ _ _ he,put_out _ _ _ _ he,sub_self]

end Katznelson.FiniteRotation
end
