module
public import Revision.WNegative

/-! Rational upper tests for the orbit averages. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Generic
open TopologicalSpace
variable {X : Type} [TopologicalSpace X] (T : System X) (f : X → ℝ)

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] {μ : ProbabilityMeasure X}

def avg (x : X) (n : ℕ) := ((n:ℝ)+1)⁻¹ * ∑ i ∈ Finset.range (n+1), f (T i x)

theorem upper (hf : Continuous f) (h : T.ErgodicLaw μ) :
    ∀ᵐ x ∂(μ : Measure X), ∀ a : ℝ, (∫ y, f y ∂(μ : Measure X)) < a →
      ∀ᶠ n in atTop, avg T f x n < a := by
  have hi : Integrable f (μ : Measure X) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let S := {r : ℚ | (∫ x, f x ∂(μ : Measure X)) < (r:ℝ)}
  have hh (r : ↥S) : ∀ᵐ x ∂(μ : Measure X), ∃ M : ℝ, ∀ n : ℕ,
      ∑ i ∈ Finset.range n, (f (T i x) - (r.val:ℝ)) ≤ M := by
    apply negative T _ (hf.sub continuous_const) h
    change (∫ x, f x - (r.val:ℝ) ∂(μ:Measure X)) < 0
    simp only [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
    exact sub_neg.mpr r.property
  filter_upwards [ae_all_iff.mpr hh] with x hx
  intro a ha
  obtain ⟨r,hr,hra⟩ := exists_rat_btwn ha
  obtain ⟨M,hM⟩ := hx ⟨r,hr⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop (M/(a-r)))] with n hn
  have hp := (div_lt_iff₀ (sub_pos.mpr hra)).mp hn
  have hm := hM (n+1)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one] at hm
  apply (inv_mul_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
  linarith

end Generic

end Katznelson.Lifting
end
