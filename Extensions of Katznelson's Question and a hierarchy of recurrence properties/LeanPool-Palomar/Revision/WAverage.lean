module
public import Revision.WUpper

/-! Almost sure convergence for a fixed test, and its identification with the empirical integral. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Generic
open TopologicalSpace
variable {X : Type} [TopologicalSpace X] (T : System X) (f : X → ℝ)

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] {μ : ProbabilityMeasure X}

theorem scalar (hf : Continuous f) (h : T.ErgodicLaw μ) :
    ∀ᵐ x ∂(μ : Measure X), Tendsto (avg T f x) atTop (𝓝 (∫ y, f y ∂(μ : Measure X))) := by
  filter_upwards [upper T f hf h,upper T (fun x => -f x) hf.neg h] with x hu hl
  refine tendsto_order.mpr ⟨fun a ha => ?_,hu⟩
  have hneg : (∫ y, -f y ∂(μ : Measure X)) < -a := by
    rw [integral_neg]; exact neg_lt_neg ha
  filter_upwards [hl (-a) hneg] with n hn
  simpa only [avg,Finset.sum_neg_distrib,mul_neg,neg_lt_neg_iff] using hn

open scoped BoundedContinuousFunction

omit [CompactSpace X] in
theorem avg_eq (g : X →ᵇ ℝ) (x : X) (n : ℕ) :
    ∫ y, g y ∂(T.orbitLaw (point x) n : Measure X) = avg T g x n := by
  rw [System.orbitLaw,mix_integral,Finset.card_range,Nat.cast_add,Nat.cast_one,avg]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [System.translates,point_map (T.cont _).measurable]
  exact integral_dirac' g _ g.continuous.stronglyMeasurable

end Generic

end Katznelson.Lifting
end
