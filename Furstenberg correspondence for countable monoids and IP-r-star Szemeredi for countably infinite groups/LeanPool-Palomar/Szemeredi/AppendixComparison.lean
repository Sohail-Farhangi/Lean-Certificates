module

public import Szemeredi.AppendixTable
public import Szemeredi.AppendixMartingale

/-! # The simplex affine bound for general systems of independent seeds -/
@[expose] public section
noncomputable section
open Set MeasureTheory MeasurableSpace ProbabilityTheory Filter Szemeredi.Seeds
open scoped Topology
namespace Szemeredi.Simplex

variable {Ω J : Type*} [m₀ : MeasurableSpace Ω] [Fintype J]
  {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {k : ℕ}

theorem cylinder_line {a b : ℝ} (ha : 0 ≤ a) (hl : ∀ H : Graph k, a*d H+b ≤ t H)
    (m : J → MeasurableSpace Ω) (cg : ∀ j, @CountablyGenerated Ω (m j)) (hm : ∀ j, m j ≤ m₀)
    (hi : iIndep m μ) (S : Fin (k+1) → Set J)
    (he : ∀ i D, MeasurableSet[localField m (S i)] D → ν D = μ D)
    (n : ℕ) (A : Fin (k+1) → Set Ω)
    (hA : ∀ i, MeasurableSet[localField (level m cg n) (S i)] (A i)) :
    a * ν.real (⋂ i, A i) + b ≤ μ.real (⋂ i, A i) := by
  classical
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure μ
  let C (j : J) := ↥(@countablePartition Ω (m j) (cg j) n)
  let _ : ∀ j, Fintype (C j) := fun j => (@finite_countablePartition Ω (m j) (cg j) n).fintype
  let f (j : J) (x : Ω) : C j :=
    ⟨atom m cg n x j,@countablePartitionSet_mem Ω (m j) (cg j) n x⟩
  let _ : ∀ j, Nonempty (C j) := fun j => ⟨f j x₀⟩
  let g (x : Ω) (j : J) := if ∃ i, j ∈ S i then f j x else f j x₀
  have hg (j : J) (c : C j) : MeasurableSet[m j] {x | g x j = c} := by
    by_cases hj : ∃ i, j ∈ S i
    · have hs : {x | g x j = c} = c.val := by
        ext x
        simp only [g,ite_eq_left hj,mem_ofPred_eq]
        exact Subtype.ext_iff.trans (@countablePartitionSet_eq_iff Ω (m j) (cg j) n x _ c.property)
      rw [hs]
      exact @measurableSet_countablePartition Ω (m j) (cg j) n _ c.property
    by_cases h : f j x₀ = c <;> simp [g,hj,h]
  have heq (j : J) (c : C j) : ν {x | g x j = c} = μ {x | g x j = c} := by
    by_cases hj : ∃ i, j ∈ S i
    · obtain ⟨i,hi'⟩ := hj
      exact he i _ (le_localField m hi' _ (hg j c))
    by_cases h : f j x₀ = c <;> simp [g,hj,h]
  let P (i : Fin (k+1)) (z : ∀ j, C j) := ∃ y ∈ A i, ∀ j ∈ S i, g y j = z j
  have hp : LocalRows S P := by
    intro i z y hy
    exact ⟨fun ⟨u,hu,h⟩ => ⟨u,hu,fun j hj => (h j hj).trans (hy j hj)⟩,
      fun ⟨u,hu,h⟩ => ⟨u,hu,fun j hj => (h j hj).trans (hy j hj).symm⟩⟩
  have he' : {x | ∀ i, P i (g x)} = ⋂ i, A i := by
    ext x
    rw [mem_ofPred_eq,mem_iInter]
    apply forall_congr'
    intro i
    refine ⟨?_,fun h => ⟨x,h,fun _ _ => rfl⟩⟩
    rintro ⟨y,hy,h⟩
    have hy' : y ∈ box m cg (S i) n x := by
      apply mem_iInter₂.mpr
      intro j hj
      have hf : f j y = f j x := by
        simpa only [g,ite_eq_left (show ∃ i, j ∈ S i from ⟨i,hj⟩)] using h j hj
      exact (@countablePartitionSet_eq_iff Ω (m j) (cg j) n y _ (f j x).property).mp
        (congrArg Subtype.val hf)
    have hme : Measurable[localField (level m cg n) (S i)] ((A i).indicator (1 : Ω → ℝ)) := by
      let _ : MeasurableSpace Ω := localField (level m cg n) (S i)
      exact measurable_one.indicator (hA i)
    have he'' := eq_of_box m cg hy' hme
    by_contra hx
    simp [hy,hx] at he''
  simpa only [he'] using table_line ha hl hm hi S he g hg heq hp

/-- Proposition A.1 at the level of the two seed laws. No nonatomicity,
common underlying product type or global absolute continuity is required. -/
theorem seed_line {a b : ℝ} (ha : 0 ≤ a) (hl : ∀ H : Graph k, a*d H+b ≤ t H)
    (m : J → MeasurableSpace Ω) (cg : ∀ j, @CountablyGenerated Ω (m j)) (hm : ∀ j, m j ≤ m₀)
    (hi : iIndep m μ) (S : Fin (k+1) → Set J)
    (he : ∀ i D, MeasurableSet[localField m (S i)] D → ν D = μ D)
    (E : Fin (k+1) → Set Ω) (hE : ∀ i, MeasurableSet[localField m (S i)] (E i)) :
    a * ν.real (⋂ i, E i) + b ≤ μ.real (⋂ i, E i) := by
  have hr := test_approx m cg hm S E (μ+ν) (show μ ≤ μ+ν from
    fun D => by rw [Measure.add_apply]; exact le_self_add) hE
  have hw := test_approx m cg hm S E (μ+ν) (show ν ≤ μ+ν from
    fun D => by rw [Measure.add_apply]; exact le_add_self) hE
  apply le_of_tendsto_of_tendsto' ((hw.const_mul a).add_const b) hr
  exact fun n => cylinder_line ha hl m cg hm hi S he n _ (test_meas m cg hm S E (μ+ν) n)

theorem seed_bound {δ : ℝ} (m : J → MeasurableSpace Ω)
    (cg : ∀ j, @CountablyGenerated Ω (m j)) (hm : ∀ j, m j ≤ m₀)
    (hi : iIndep m μ) (S : Fin (k+1) → Set J)
    (he : ∀ i D, MeasurableSet[localField m (S i)] D → ν D = μ D)
    (E : Fin (k+1) → Set Ω) (hE : ∀ i, MeasurableSet[localField m (S i)] (E i))
    (hd : δ ≤ ν.real (⋂ i, E i)) : envelope k δ ≤ μ.real (⋂ i, E i) := by
  refine csSup_le ⟨0,0,le_rfl,0,fun H => by simpa using t_nonneg H,by ring⟩ ?_
  rintro _ ⟨a,ha,b,hl,rfl⟩
  exact (add_le_add_left (mul_le_mul_of_nonneg_left hd ha) _).trans
    (seed_line ha hl m cg hm hi S he E hE)

end Szemeredi.Simplex
