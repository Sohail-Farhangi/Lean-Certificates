module

public import Szemeredi.AppendixWitness
public import Szemeredi.SeedModel

/-! # Applying affine bounds to tests of finitely many colours -/
@[expose] public section
noncomputable section
open Set MeasureTheory MeasurableSpace ProbabilityTheory Szemeredi.Seeds
namespace Szemeredi.Simplex

variable {Ω J T : Type*} [m₀ : MeasurableSpace Ω]

/-- Finite summation over a measurable table, with no choice of conditional laws. -/
theorem table_mass (μ : Measure Ω) [IsProbabilityMeasure μ] [Fintype T]
    (g : Ω → T) (hg : ∀ t, MeasurableSet {x | g x = t}) (P : T → Prop) :
    μ.real {x | P (g x)} = ∑ t, μ.real {x | g x = t} * flag (P t) := by
  classical
  let E t := {x | g x = t ∧ P t}
  have he : {x | P (g x)} = ⋃ t, E t := by ext x; simp [E]
  have hd : Pairwise (Function.onFun Disjoint E) := fun _ _ h =>
    Set.disjoint_left.mpr fun _ ha hb => h (ha.1.symm.trans hb.1)
  have hm (t) : MeasurableSet (E t) := by
    by_cases h : P t
    · simpa [E,h] using hg t
    simp [E,h]
  rw [he,measureReal_iUnion_fintype hd hm]
  exact Finset.sum_congr rfl fun t _ => by by_cases h : P t <;> simp [E,h,flag]

theorem column_total (μ : Measure Ω) [IsProbabilityMeasure μ] [Fintype T]
    (g : Ω → T) (hg : ∀ t, MeasurableSet {x | g x = t}) :
    ∑ t, μ.real {x | g x = t} = 1 := by
  simpa [flag] using (table_mass μ g hg (fun _ => True)).symm

variable [Fintype J] {m : J → MeasurableSpace Ω} {C : J → Type*}
  {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {k : ℕ}

theorem table_line {a b : ℝ} (ha : 0 ≤ a) (hl : ∀ H : Graph k, a*d H+b ≤ t H)
    (hm : ∀ j, m j ≤ m₀) (hi : iIndep m μ) (S : Fin (k+1) → Set J)
    (he : ∀ i D, MeasurableSet[localField m (S i)] D → ν D = μ D)
    [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)]
    (g : Ω → ∀ j, C j) (hg : ∀ j c, MeasurableSet[m j] {x | g x j = c})
    (heq : ∀ j c, ν {x | g x j = c} = μ {x | g x j = c})
    {P : Fin (k+1) → (∀ j, C j) → Prop} (hp : LocalRows S P) :
    a * ν.real {x | ∀ i, P i (g x)} + b ≤ μ.real {x | ∀ i, P i (g x)} := by
  classical
  let E (j : J) (c : C j) := {x | g x j = c}
  let p (j : J) (c : C j) := μ.real (E j c)
  let q z := ν.real {x | g x = z}
  have hE (z : ∀ j, C j) : {x | g x = z} = ⋂ j, E j (z j) := by
    ext x
    simp [E,funext_iff]
  have hg' (z) : MeasurableSet {x | g x = z} := by
    rw [hE]
    exact MeasurableSet.iInter fun j => hm j _ (hg j _)
  have hr (z) : μ.real {x | g x = z} = ∏ j, p j (z j) := by
    rw [measureReal_def,hE,hi.meas_iInter (fun j => hg j _),ENNReal.toReal_prod]
    rfl
  have hn (z) : (∏ j, p j (z j)) = 0 → q z = 0 := by
    intro hz
    obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp hz
    have hh : ν.real (E j (z j)) = 0 := by
      rw [measureReal_def,heq]
      exact hj
    exact le_antisymm ((measureReal_mono (μ := ν)
      (show {x | g x = z} ⊆ E j (z j) from fun _ h => congrFun h j)).trans hh.le)
      measureReal_nonneg
  have hc (i) (z : ∀ j, C j) :
      ∑ y, q y * flag (compatibleColours (S i) z y) = partialMass p (S i) z := by
    have hset : {x | compatibleColours (S i) z (g x)} = ⋂ j ∈ (S i).toFinset, E j (z j) := by
      ext x
      simp only [compatibleColours,mem_ofPred_eq,mem_iInter,Set.mem_toFinset,E]
      exact forall_congr' fun _ => forall_congr' fun _ => eq_comm
    have hm' : MeasurableSet[localField m (S i)] (⋂ j ∈ (S i).toFinset, E j (z j)) :=
      Finset.measurableSet_biInter _ fun j hj =>
        le_localField m (Set.mem_toFinset.mp hj) _ (hg j _)
    refine (table_mass ν g hg' (compatibleColours (S i) z)).symm.trans ?_
    rw [hset,measureReal_def,he i _ hm',hi.meas_biInter (fun j _ => hg j _),
      ENNReal.toReal_prod]
    rfl
  have h1 (j) : ∑ c, p j c = 1 :=
    column_total μ (fun x => g x j) fun c => hm j _ (hg j c)
  rw [table_mass ν g hg' (fun z => ∀ i, P i z),table_mass μ g hg' (fun z => ∀ i, P i z)]
  simp_rw [hr]
  exact witness_line ha hl S hp p (fun _ _ => measureReal_nonneg) h1 q
    (fun _ => measureReal_nonneg) hn hc

end Szemeredi.Simplex
