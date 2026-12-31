module

public import PMix.TapeSplits
public import Mathlib.Topology.MetricSpace.PiNat

/-! # Extraction of a split pair law from any realized comparison -/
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

variable {z w : U.Tape} {b k : ℕ → ℕ} {ρ : CouplingSpace}

def Admitted.Good (z : U.Tape) : Prop :=
  ∃ u : U.states ω, u.val = (z 0).1 ∧ A.Splits u ((z 0).2.map Prod.fst)

theorem shadow_metric {X : Type} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    (z : ℤ → X) [CompactSpace (shadow z)] :
    TopologicalSpace.MetrizableSpace (shadow z) := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨a,ha⟩ := exists_surjective_nat ℤ
  refine Metric.PiNatEmbed.TopologicalSpace.MetrizableSpace.of_countable_separating
    (Y := fun _ : ℕ ↦ X) (fun j (x : shadow z) ↦ x.val (a j))
    (fun j ↦ (continuous_apply (a j)).comp continuous_subtype_val) ?_
  intro x y h
  by_contra! he
  apply h
  apply Subtype.ext
  funext k
  obtain ⟨j,rfl⟩ := ha k
  exact he j

theorem Admitted.extract_good (hz : z ∈ U.actual ω) :
    ∃ w ∈ shadow z, A.Good w := by
  let Y := ↥(shadow z)
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have hc := shadow_bounded (A.tape_in hz) A.compact_bounds
  have : Nonempty Y := hc.1.to_subtype
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hc.2
  have : TopologicalSpace.MetrizableSpace (ProbabilityMeasure Picture) := inferInstance
  have : TopologicalSpace.MetrizableSpace U.Screen := inferInstance
  have : TopologicalSpace.MetrizableSpace Y := shadow_metric (X := U.Screen) z
  let : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  have : SecondCountableTopology Y := inferInstance
  have : CompleteSpace Y := inferInstance
  have : PolishSpace Y := inferInstance
  have : StandardBorelSpace Y := inferInstance
  let I : U.Index ω Y := {
    shift := (slide z).toMeasurableEquiv
    play := Subtype.val
    cont := continuous_subtype_val
    real := fun y ↦ actual_shadow hz y.property
    next := fun _ ↦ rfl }
  obtain ⟨m,hm,h⟩ := stationary_borel (A.tape_in hz) A.compact_bounds
  obtain ⟨y,hy⟩ := I.choose A (m := m) h
  exact ⟨y.val,y.property,I.node y,rfl,hy⟩

end PMix.Reversal.Atlas
