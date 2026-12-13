module
public import Szemeredi.ArrayPrior
public import Szemeredi.ArrayDirections
public import Szemeredi.GraphSplit

/-! # Simultaneous label and residual splitting on the full subset lattice -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds.Array

variable {d : ℕ} {B : Set ℕ} {x : Cell d} {Ω : Type} {A F : Bits d Ω}

theorem strict_eq_lower (A : Bits d Ω) (B : Set ℕ) (x : Cell d) (I : Finset (Fin d)) :
    strict A B x I = Graph.lower (scope A B x) I := by
  apply le_antisymm
  · exact iSup_le fun i => le_localField _ (show I.erase i.val ∈ Iio I from
      Finset.erase_ssubset i.prop)
  refine iSup_le fun J => iSup_le fun hj => ?_
  have ht : J < I := hj
  obtain ⟨t,ht',hne⟩ := Finset.not_subset.mp ht.not_ge
  refine le_iSup_of_le (⟨t,ht'⟩ : I) (scope_mono ?_)
  exact fun i hi => Finset.mem_erase.mpr ⟨fun he => hne ((show i = t from he) ▸ hi),ht.le hi⟩

theorem previous_scope (hx : ∀ i, x i ∉ B) (I : Finset (Fin d)) :
    Graph.previous (scope A B x) I ≤ field A (misses x I) := by
  refine iSup_le fun J => iSup_le fun hj => scope_outside hx ?_
  obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hj
  exact ⟨i,hi,Or.inl hi'⟩

variable [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem separate_scope (hB : B.Infinite) (hx : ∀ i, x i ∉ B)
    (hA : ∀ a, MeasurableSet (A a)) (he : Exchangeable μ A) (I : Finset (Fin d)) :
    RelativeTo μ (scope A B x I) (Graph.previous (scope A B x) I)
      (Graph.lower (scope A B x) I) := by
  have h := subgrid_scope hB hx hA he I
  rw [strict_eq_lower] at h
  exact h.shrink (field_le hA _) (field_le hA _) (previous_scope hx I) (Graph.Split.past _ _)

/-- The label hierarchy and residual hierarchy conditions hold at every
subset, including the empty and full subsets. -/
theorem split_all (hB : B.Infinite) (hB' : Bᶜ.Infinite) (hx : ∀ i, x i ∉ B)
    (hA : ∀ a, MeasurableSet (A a)) (hF : ∀ a, MeasurableSet (F a))
    (hj : Joint μ A F) (hsub : ∀ I, scope A B x I ≤ scope F B x I) :
    Graph.Split μ (scope F B x) (scope A B x) := by
  refine ⟨fun _ => field_le hF _,hsub,fun _ _ h => scope_mono h,fun _ _ h => scope_mono h,
    separate_scope hB hx hF hj.right,?_⟩
  intro I
  rw [← strict_eq_lower,← strict_eq_lower]
  exact split_scope hB hB' hx hA hF hj (iSup_mono fun _ => hsub _)

end Szemeredi.Seeds.Array
