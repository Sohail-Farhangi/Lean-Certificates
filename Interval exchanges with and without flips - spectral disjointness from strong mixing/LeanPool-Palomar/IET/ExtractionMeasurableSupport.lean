module

public import IET.ExtractionMeasurableProduct

/-! # A canonical coordinate complement depending only on zero tests -/

@[expose] public section
noncomputable section
namespace IET.Extraction.Regular

open Filter MeasureTheory Module

variable {X K ι : Type*} [MeasurableSpace X] [Field K] [Fintype ι]
    {U V : Submodule K (ι → K)} {J : Regular X K}

omit [Fintype ι] in
def coords (K : Type*) [Field K] (s : Finset ι) : Submodule K (ι → K) where
  carrier := {v | ∀ i ∉ s, v i = 0}
  add_mem' h h' i hi := by rw [Pi.add_apply,h i hi,h' i hi,add_zero]
  zero_mem' _ _ := rfl
  smul_mem' t _ h i hi := by rw [Pi.smul_apply,h i hi,smul_zero]

def freeSets (U : Submodule K (ι → K)) := {s : Finset ι | Disjoint U (coords K s)}

omit [Fintype ι] in
theorem free_empty (U : Submodule K (ι → K)) : ∅ ∈ freeSets U := by
  apply disjoint_iff.mpr
  apply eq_bot_iff.mpr
  exact fun v hv => funext fun i => hv.2 i (Finset.notMem_empty i)

def chooseSet (D : Set (Finset ι)) : Finset ι := by
  classical
  exact if h : D.Nonempty then
    (exists_maximalFor_of_wellFoundedGT (fun s => s ∈ D) id h).choose else ∅

theorem chooseSet_spec {D : Set (Finset ι)} (h : D.Nonempty) :
    chooseSet D ∈ D ∧ ∀ s ∈ D, chooseSet D ⊆ s → s ⊆ chooseSet D := by
  classical
  rw [chooseSet,dite_eq_left h]
  obtain ⟨hs,hmax⟩ := (exists_maximalFor_of_wellFoundedGT (fun s => s ∈ D) id h).choose_spec
  exact ⟨hs,fun _ hs h => hmax hs h⟩

def supportSet (U : Submodule K (ι → K)) := chooseSet (freeSets U)

theorem coord_compl (U : Submodule K (ι → K)) : IsCompl (coords K (supportSet U)) U := by
  classical
  let s := supportSet U
  obtain ⟨hd,hmax⟩ := chooseSet_spec (D := freeSets U) ⟨∅,free_empty U⟩
  have hdis : Disjoint U (coords K s) := hd
  refine ⟨hdis.symm,codisjoint_iff.mpr ?_⟩
  let T := coords K s ⊔ U
  have hm (i : ι) : Pi.single i (1 : K) ∈ T := by
    by_contra h
    have hi : i ∉ s := fun hi => h (Submodule.mem_sup_left
      (show Pi.single i (1 : K) ∈ coords K s from
        fun j hj => Pi.single_eq_of_ne (fun he : j = i => hj (he.symm ▸ hi)) _))
    have hnew : insert i s ∈ freeSets U := by
      apply disjoint_iff.mpr
      apply eq_bot_iff.mpr
      intro v hv
      let w := v - v i • Pi.single i (1 : K)
      have hw : w ∈ coords K s := by
        intro j hj
        by_cases he : j = i
        · simp [w,he]
        · have hz := hv.2 j (by simp [he,hj])
          simp [w,hz,Pi.single_eq_of_ne he]
      by_cases hz : v i = 0
      · have hm' : v ∈ U ⊓ coords K s := ⟨hv.1,by simpa [w,hz] using hw⟩
        rwa [hdis.eq_bot] at hm'
      have he : v i • Pi.single i (1 : K) ∈ T := by
        have hs : v - w ∈ T := T.sub_mem (Submodule.mem_sup_right hv.1)
          (Submodule.mem_sup_left hw)
        simpa [w] using hs
      exact (h (by simpa only [inv_smul_smul₀ hz] using T.smul_mem (v i)⁻¹ he)).elim
    exact hi ((hmax _ hnew (Finset.subset_insert _ _)) (Finset.mem_insert_self _ _))
  apply eq_top_iff.mpr
  intro v _
  rw [← (Pi.basisFun K ι).sum_repr v]
  exact T.sum_mem fun i _ => T.smul_mem _
    (by rw [Pi.basisFun_apply]; exact hm i)

end IET.Extraction.Regular
end
