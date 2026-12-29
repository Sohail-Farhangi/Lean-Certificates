module
public import Covers.Daily

/-! Cost of discarding an exceptional subset when comparing two averages. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Refreshing
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Stages Spin Finset

variable {X I : Type} [MeasurableSpace X] [Fintype I] [Nonempty I]

omit [Nonempty I] in
theorem avg_integrable {μ : Measure X} {f : I → X → ℝ} (h : ∀ i, Integrable (f i) μ) :
    Integrable (fun x => avg (fun i => f i x)) μ :=
  (integrable_finsetSum _ (fun i _ => h i)).const_mul _

theorem avg_bounded {f : I → ℝ} {M : ℝ} (h : ∀ i, |f i| ≤ M) : |avg f| ≤ M := by
  have hh := avg_bounds (f:=f) (g:=fun _ => 0) (e:=M) (fun i => by simpa using h i)
  rwa [avg_const,sub_zero] at hh

theorem ignore_bad {μ : Measure X} [IsProbabilityMeasure μ] {f g : X → ℝ}
    {M ε : ℝ} {E : Set X} (hf : Integrable f μ) (hg : Integrable g μ)
    (hm : MeasurableSet E) (he : 0 ≤ ε) (hb : ∀ x, |f x| ≤ M) (hb' : ∀ x, |g x| ≤ M)
    (hc : ∀ x, x ∉ E → |f x - g x| ≤ ε) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ ε + μ.real E * (2*M) := by
  have hu (x : X) : |f x-g x| ≤ ε + E.indicator (fun _ => 2*M) x := by
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx]
      linarith [abs_sub (f x) (g x),hb x,hb' x]
    rw [Set.indicator_of_notMem hx,add_zero]
    exact hc x hx
  have ht := abs_integral_le_integral_abs.trans (integral_mono (hf.sub hg).abs
    ((integrable_const ε).add ((integrable_const (2*M)).indicator hm)) hu)
  change |∫ x, f x - g x ∂μ| ≤ ∫ x, ε + E.indicator (fun _ => 2*M) x ∂μ at ht
  rw [integral_sub hf hg,integral_add (integrable_const _)
    ((integrable_const _).indicator hm),integral_const,integral_indicator_const _ hm,
    probReal_univ,one_smul,smul_eq_mul] at ht
  exact ht

end Katznelson.Eleven.Refreshing
end
