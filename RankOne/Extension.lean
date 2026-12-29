/-
Adapted in part from the cyclic isometry extension argument in
Sohail Farhangi, Mixing/CyclicIntertwiner.lean, Apache-2.0.
Copyright (c) 2026 Sohail Farhangi. All rights reserved.
The present version works with an arbitrary total family.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Extend an isometry from a total family

Equality of Gram matrices gives equality of norms for all finitely
supported linear combinations. The extension theorem for isometries
then gives a linear isometry on the whole space, even when the family
is linearly dependent.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open scoped Topology InnerProductSpace

variable {ι E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

lemma span_dense {u : ι → E}
    (h : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤) :
    Dense (Submodule.span ℂ (Set.range u) : Set E) := by
  intro x
  rw [← Submodule.topologicalClosure_coe,h]
  exact Submodule.mem_top

/-- Equality of the Gram matrices of two families, the first one
total, determines a linear isometry. No independence is required. -/
theorem extend_gram [CompleteSpace F] (u : ι → E) (v : ι → F)
    (hd : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤)
    (he : ∀ i j, ⟪u i,u j⟫_ℂ = ⟪v i,v j⟫_ℂ) :
    ∃ J : E →ₗᵢ[ℂ] F, ∀ i, J (u i) = v i := by
  classical
  let A := Finsupp.linearCombination ℂ u
  let B := Finsupp.linearCombination ℂ v
  have ha : DenseRange A := by
    change Dense (A.range : Set E)
    rw [show A.range = _ from Finsupp.range_linearCombination ℂ]
    exact span_dense hd
  have hn (a : ι →₀ ℂ) : ‖B a‖ = ‖A a‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← inner_self_eq_norm_sq (𝕜:=ℂ),← inner_self_eq_norm_sq (𝕜:=ℂ)]
    congr 1
    simp only [A,B,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
      inner_smul_left,inner_smul_right,he]
  refine ⟨B.extendOfIsometry ha hn,?_⟩
  intro i
  have h := B.extendOfIsometry_eq ha hn (Finsupp.single i 1)
  simpa only [A,B,Finsupp.linearCombination_single,one_smul] using h

lemma agree_on_family (u : ι → E)
    (hd : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤)
    {J K : E →L[ℂ] F} (h : ∀ i, J (u i) = K (u i)) : J = K := by
  refine ContinuousLinearMap.ext_on (span_dense hd) ?_
  rintro _ ⟨i,rfl⟩
  exact h i

end RankOne
