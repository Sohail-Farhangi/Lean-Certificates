module

public import Szemeredi.MomentsActive

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace
open TopologicalSpace
namespace Szemeredi.Moments.Grid

open Szemeredi.Graph (Cell FaceAction coordinate field Hierarchy)
open Szemeredi.Seeds (RelativeTo localField le_localField)

variable {Ω : Type*} [mo : MeasurableSpace Ω] {μ : Measure Ω}
  {J X : Type} [DecidableEq J] [Fintype J] [mx : MeasurableSpace X]
  {z : Ω → Pair J X} {j i : J}


open Szemeredi.Graph.Hierarchy (below below_meas)
open Sections (Local block)

variable [PartialOrder J] {p : X → Iio j → X}
  {S : Type} [Semigroup S] [TopologicalSpace X] [CompactSpace X]
  [MetrizableSpace X] [SecondCountableTopology X] [BorelSpace X]
  {D : FaceAction S J X} {ρ ν ω : ProbabilityMeasure (Cell J X)}
  {q : Ultrafilter S}
  (hd : D.consistent ρ)
  (hz : MeasurePreserving z μ (Szemeredi.Graph.limit q (D.motion.graph ρ) : Measure (Pair J X)))
  [IsProbabilityMeasure μ]


/-! ## Coherence of parent records implies compatibility

Input and output each carry their correct parent record. At finite time
the two ways of producing the same parent may disagree, but this is a
two-face test, so the probability of disagreement converges to zero. -/

omit [DecidableEq J] [IsProbabilityMeasure μ] in
include hd hz in
theorem compatible_from_records {p : X → Iio j → X}
    (hp : Measurable p) (hr : Records ρ j p)
    (he : ∀ᵐ t ∂μ, p ((z t).2 j) = below j (z t).2) :
    Compatible (D.marg j : Measure X) q (fun s => D.act s j) p
      (fun s x i => D.act s i.val (p x i)) := by
  intro i A hA
  have h₀ := Szemeredi.Graph.Test.marginal ((continuous_apply j).comp continuous_snd)
    (D.graph_mp hd j) (hA.preimage ((measurable_pi_apply i).comp hp))
  have h₁ := Szemeredi.Graph.Test.marginal ((continuous_apply i.val).comp continuous_snd)
    (D.graph_mp hd i.val) hA
  let F : Set (Pair J X) := {t | ¬ (p (t.2 j) i ∈ A ↔ t.2 i.val ∈ A)}
  have ht : Szemeredi.Graph.Test (D.motion.graph ρ) F := by
    have h := ((h₀.inter h₁).union (h₀.compl.inter h₁.compl)).compl
    convert h using 1
    ext t
    simp only [F, mem_ofPred_eq, mem_compl_iff, mem_union, mem_inter_iff, mem_preimage,
      Function.comp_apply]
    tauto
  have hlim := ht.tendsto (Szemeredi.Graph.limit_tendsto q (D.motion.graph ρ))
  rw [← hz.measureReal_preimage ht.measurable.nullMeasurableSet] at hlim
  have hn : μ (z ⁻¹' F) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [he] with t h
    change ¬ ¬ (p ((z t).2 j) i ∈ A ↔ (z t).2 i.val ∈ A)
    rw [h]
    exact not_not.mpr Iff.rfl
  rw [measureReal_def, hn, ENNReal.toReal_zero] at hlim
  refine hlim.congr' ?_
  refine Eventually.of_forall fun s => ?_
  dsimp only
  rw [← (D.motion.mp ρ s).measureReal_preimage ht.measurable.nullMeasurableSet]
  have hm : MeasurableSet {x | ¬ (p (D.act s j x) i ∈ A ↔ D.act s i.val (p x i) ∈ A)} :=
    ((hA.preimage (((measurable_pi_apply i).comp hp).comp (D.mp s j).measurable)).iff
      (hA.preimage ((D.mp s i.val).measurable.comp ((measurable_pi_apply i).comp hp)))).compl
  rw [← (hd j).measureReal_preimage hm.nullMeasurableSet]
  apply measureReal_congr
  filter_upwards [hr] with x hx
  apply propext
  change (¬ (p (D.act s j (x j)) i ∈ A ↔ D.act s i.val (x i.val) ∈ A)) ↔
    (¬ (p (D.act s j (x j)) i ∈ A ↔ D.act s i.val (p (x j) i) ∈ A))
  rw [hx]
  rfl

omit [DecidableEq J] [IsProbabilityMeasure μ] in
include hd hz in
theorem stable_from_records {p : X → Iio j → X}
    (hp : Measurable p) (hr : Records ρ j p)
    (he : ∀ᵐ t ∂μ, p ((z t).2 j) = below j (z t).2) :
    Stable (fun s => D.mp s j) q hp.comap_le := by
  classical
  have hc := compatible_from_records hd hz hp hr he
  refine stable_of_compatible (fun s => D.mp s j) q hp ?_ hc
  intro s
  have hv : Measurable (fun a : Iio j → X => fun i : Iio j => D.act s i.val (a i)) :=
    Measurable.of_eval fun i => (D.mp s i.val).measurable.comp (measurable_pi_apply i)
  exact hv.comp (comap_measurable p)

end Szemeredi.Moments.Grid
