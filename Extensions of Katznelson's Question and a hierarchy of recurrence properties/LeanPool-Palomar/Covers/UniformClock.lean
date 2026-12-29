module
public import Covers.SameLevel

/-! The finite clock contributes no degrees of freedom to the invariant law. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)

variable {μ ν : ProbabilityMeasure (Room D)}

abbrev floorLaw (μ : ProbabilityMeasure (Room D)) := μ.map Prod.fst

theorem spread (h : B.time.InvariantLaw μ) (f : Room D → ℝ) (hf : Continuous f) :
    (∫ x, ∑ v : Clock, f (x,v) ∂(floorLaw μ : Measure D.X)) =
    (Fintype.card Clock:ℝ) * ∫ z, f z ∂(μ : Measure (Room D)) := by
  have hc : Continuous (fun x : D.X => ∑ v : Clock, f (x,v)) :=
    continuous_finsetSum _ (fun _ _ => hf.comp (continuous_id.prodMk continuous_const))
  have he (z : Room D) : (∑ v : Clock, f (offset v z)) = ∑ v : Clock, f (z.1,v) := by
    exact Equiv.sum_comp (Equiv.subLeft z.2) (fun v => f (z.1,v))
  have ha (v : Clock) : (∫ z, f (offset v z) ∂(μ:Measure (Room D))) =
      ∫ z, f z ∂(μ:Measure (Room D)) := by
    rw [← integral_map (offset_cont v).measurable.aemeasurable hf.aestronglyMeasurable,
      (B.offsets h v).map_eq]
  rw [floorLaw,ProbabilityMeasure.toMeasure_map,integral_map measurable_fst.aemeasurable
    hc.aestronglyMeasurable]
  simp_rw [← he]
  rw [integral_finsetSum (f:=fun v z => f (offset v z)) _ (fun v _ => (hf.comp (offset_cont v)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  simp only [ha,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem equal_on_compact {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] {m n : ProbabilityMeasure X}
    (h : ∀ f : C(X,ℝ), (∫ x, f x ∂(m:Measure X)) = ∫ x, f x ∂(n:Measure X)) : m = n :=
  ProbabilityMeasure.toMeasure_injective
    (Measure.ext_of_integral_eq_on_compactlySupported fun f => h f.toContinuousMap)

theorem clock_inj (h : B.time.InvariantLaw μ) (k : B.time.InvariantLaw ν)
    (e : floorLaw μ = floorLaw ν) : μ = ν := by
  apply equal_on_compact
  intro f
  have hh := B.spread h _ f.continuous
  rw [e,B.spread k _ f.continuous] at hh
  exact (mul_left_cancel₀ (by positivity : (Fintype.card Clock:ℝ) ≠ 0) hh).symm

end Katznelson.Eleven.Tempo
end
