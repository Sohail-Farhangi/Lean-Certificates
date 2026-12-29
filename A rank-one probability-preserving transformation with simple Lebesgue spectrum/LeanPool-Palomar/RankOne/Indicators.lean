module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.Tactic.Positivity

/-!
# Indicators and the mean-zero space

Use indicator vectors in complex L² to turn symmetric differences into
squared distances. Integration is the inner product against the constant
one. Its kernel is complete, and all measurable indicators together
determine any L² vector.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate symmDiff

abbrev Hilb {Y : Type} [MeasurableSpace Y] (μ : Measure Y) := Lp ℂ 2 μ

variable {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
  {A B : Set Y}

def ind (h : MeasurableSet A) : Hilb μ :=
  indicatorConstLp 2 h (measure_ne_top μ _) 1

lemma ind_ae (h : MeasurableSet A) :
    ind μ h =ᵐ[μ] A.indicator (fun _ ↦ (1:ℂ)) := indicatorConstLp_coeFn

lemma ind_inner (h : MeasurableSet A) (g : Hilb μ) :
    ⟪ind μ h,g⟫_ℂ = ∫ x in A, g x ∂μ :=
  L2.inner_indicatorConstLp_one _ _ _

lemma ind_ind (h : MeasurableSet A) (k : MeasurableSet B) :
    ⟪ind μ h,ind μ k⟫_ℂ = (μ.real (A ∩ B) : ℂ) :=
  L2.inner_indicatorConstLp_one_indicatorConstLp_one _ _

lemma ind_sq (h : MeasurableSet A) :
    ‖ind μ h‖ ^ 2 = μ.real A := by
  have hi := ind_ind μ h h
  rw [inter_self,inner_self_eq_norm_sq_to_K] at hi
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact hi

lemma ind_dist (h : MeasurableSet A) (k : MeasurableSet B) :
    ‖ind μ h - ind μ k‖ ^ 2 = μ.real (A ∆ B) := by
  rw [← dist_eq_norm,ind,ind,dist_indicatorConstLp_eq_norm]
  exact ind_sq μ (h.symmDiff k)

lemma ind_congr {h : MeasurableSet A} {k : MeasurableSet B} (e : A = B) :
    ind μ h = ind μ k := by subst B; rfl

lemma ind_sum {ι : Type} {L : ι → Set Y} (hm : ∀ i, MeasurableSet (L i))
    (hd : Pairwise (Function.onFun Disjoint L)) (J : Finset ι)
    (h : MeasurableSet (⋃ i ∈ J, L i)) :
    ind μ h = ∑ i ∈ J, ind μ (hm i) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,ind_congr μ (k:=MeasurableSet.empty) (by simp)]
    exact indicatorConstLp_empty
  | @insert i J hi ih =>
    have hj : MeasurableSet (⋃ j ∈ J, L j) :=
      MeasurableSet.biUnion J.countable_toSet (fun _ _ ↦ hm _)
    have he : (⋃ j ∈ insert i J, L j) = L i ∪ ⋃ j ∈ J, L j := by simp
    have hdis : Disjoint (L i) (⋃ j ∈ J, L j) := by
      simp only [Set.disjoint_iUnion_right]
      intro j hj
      exact hd (by rintro rfl; contradiction)
    rw [Finset.sum_insert hi,← ih hj,ind_congr μ (k:=(hm i).union hj) he]
    exact indicatorConstLp_disjoint_union _ _ _ _ hdis _

lemma ind_all {ι : Type} [Fintype ι] {L : ι → Set Y} (hm : ∀ i, MeasurableSet (L i))
    (hd : Pairwise (Function.onFun Disjoint L)) (h : MeasurableSet (⋃ i, L i)) :
    ind μ h = ∑ i, ind μ (hm i) := by
  have hj : MeasurableSet (⋃ i ∈ (Finset.univ : Finset ι), L i) := by simpa using h
  rw [← ind_sum μ hm hd Finset.univ hj]
  exact ind_congr _ (by simp)

def ones : Hilb μ := ind μ MeasurableSet.univ

lemma ones_ae : ones μ =ᵐ[μ] (fun _ ↦ (1:ℂ)) := by
  simpa [ones] using ind_ae μ MeasurableSet.univ

/-- The kernel of integration with respect to μ on complex L². -/
def meanZero : Submodule ℂ (Hilb μ) :=
  LinearMap.ker (innerSL ℂ (ones μ)).toLinearMap

instance : CompleteSpace (meanZero μ) :=
  (innerSL ℂ (ones μ)).isClosed_ker.completeSpace_coe

lemma mem_zero (g : Hilb μ) : g ∈ meanZero μ ↔ ⟪ones μ,g⟫_ℂ = 0 := Iff.rfl

lemma integral_zero (g : Hilb μ) : g ∈ meanZero μ ↔ (∫ x, g x ∂μ) = 0 := by
  rw [mem_zero,ones,ind_inner,setIntegral_univ]

lemma indicators_total {g : Hilb μ} (h : ∀ A : Set Y, ∀ hA : MeasurableSet A,
    ⟪ind μ hA,g⟫_ℂ = 0) : g = 0 := by
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℂ 2 μ).symm
  apply Lp.ae_eq_zero_of_forall_setIntegral_eq_zero g (by norm_num) (by norm_num)
  · exact fun _ _ _ ↦ ((Lp.memLp g).integrable (by norm_num)).integrableOn
  · intro A hA _
    rw [← ind_inner μ hA]
    exact h A hA

end RankOne
