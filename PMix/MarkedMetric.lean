module

public import PMix.TapeGood

/-! # A compatible metric for compact shadows with countably many auxiliary slots -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096


variable {ι : Type} [Countable ι] {M : ι → ProbabilityMeasure ℝ}


theorem marked_metric {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace.MetrizableSpace X] [TopologicalSpace.MetrizableSpace Y]
    (y₀ : Y) (z : ℤ → X × (ι → Y)) [CompactSpace (shadow z)] :
    TopologicalSpace.MetrizableSpace (shadow z) := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  obtain ⟨a,ha⟩ := exists_surjective_nat (ℤ × Option ι)
  let f (p : ℤ × Option ι) (u : shadow z) :=
    ((u.val p.1).1,p.2.elim y₀ (u.val p.1).2)
  have hm (p) : Continuous (f p) := by
    rcases p with ⟨l,_|i⟩
    · exact ((continuous_apply l).comp continuous_subtype_val).fst.prodMk continuous_const
    exact ((continuous_apply l).comp continuous_subtype_val).fst.prodMk
      ((continuous_apply i).comp ((continuous_apply l).comp continuous_subtype_val).snd)
  refine Metric.PiNatEmbed.TopologicalSpace.MetrizableSpace.of_countable_separating
    (Y:=fun _ : ℕ ↦ X × Y) (fun j ↦ f (a j)) (fun j ↦ hm _) ?_
  intro x y h
  by_contra! he
  have hh (p) : f p x = f p y := by obtain ⟨j,rfl⟩ := ha p; exact he j
  apply h
  apply Subtype.ext
  funext l
  exact Prod.ext (congrArg (@Prod.fst X Y) (hh (l,none)))
    (funext fun i ↦ congrArg (@Prod.snd X Y) (hh (l,some i)))

end PMix.Reversal.Atlas
