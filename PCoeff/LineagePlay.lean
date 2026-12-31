module

public import PCoeff.LineageWhole
public import PCoeff.LineageFilm
public import PMix.MarkedPlay
public import PMix.MarkedChoice
public import PMix.MarkedMetric
public import PMix.MarkedShadow

/-! # Selection of a common recurrent marked view -/
@[expose] public section
noncomputable section

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096

open PMix.Twist
variable {ι : Type} [Countable ι] {M : ι → ProbabilityMeasure ℝ}

namespace Marked
variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y]


structure Play (U : Atlas n) (ω : ℕ → Fin U.m) {ι : Type} (M : ι → ProbabilityMeasure ℝ)
    (Y : Type) [MeasurableSpace Y] [TopologicalSpace Y] where
  step : Y ≃ᵐ Y
  run : Y → Film U ι
  cont : Continuous run
  real : ∀ y, run y ∈ actual U ω M
  shift : ∀ y, run (step y) = move 1 (run y)

namespace Play
variable (P : Play U ω M Y)

def index : U.Index ω Y where
  shift := P.step
  play y := strip (P.run y)
  cont := strip_cont.comp P.cont
  real y := strip_real (P.real y)
  next y := by rw [P.shift]; rfl

def law (i : ι) (y : Y) := (P.run y 0).2 i

omit [Countable ι] [OpensMeasurableSpace Y] in
theorem continuous_law (i : ι) : Continuous (P.law i) :=
  (continuous_apply _).comp (((continuous_apply (0:ℤ)).comp P.cont).snd)

theorem stream (i : ι) (hd : Cascade.Diffuse (M i) (U.roofAt ω)) :
    A.Stream P.index.node P.step (Weak.kernel (P.continuous_law i)) where
  tuned y := tuned (P.real y) i
  sings y := sings A (P.real y) i _
  diffuse y := exit (P.real y) i hd
  push y := by
    refine ⟨(U.advance_cont _).measurable,?_⟩
    have h : (P.run (P.step y) 0).2 i = (P.run y 1).2 i := by rw [P.shift,move,zero_add]
    exact congrArg (fun ρ : ProbabilityMeasure (Book (n+2)) ↦ (ρ : Measure (Book (n+2))))
      ((next (P.real y) i).trans h.symm)

end Play
end Marked
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096

open PMix.Twist
variable {ι : Type} [Countable ι] {M : ι → ProbabilityMeasure ℝ}

namespace Marked
variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y]


def Clear (z : Film U ι) : Prop :=
  ∃ u : U.states ω, u.val = (z 0).1.1 ∧ ∀ i : ι,
    (A.Frame u).Alone (A.intrinsic u ((z 0).1.2.map Prod.fst))
      ((z 0).2 i : Measure (Book (n+2)))

namespace Play
variable (P : Play U ω M Y)

theorem choose [StandardBorelSpace Y] [Nonempty Y] {m : Measure Y} [IsProbabilityMeasure m]
    (hd : ∀ i, Cascade.Diffuse (M i) (U.roofAt ω)) (h : MeasurePreserving P.step m m) :
    ∃ y : Y, Clear A (P.run y) := by
  let B := P.index.reel A
  have ht := P.index.family A h
  have hh i := B.whole ht (P.stream A i (hd i))
  obtain ⟨y,hy⟩ := (ae_all_iff.mpr hh).exists
  exact ⟨y,P.index.node y,rfl,hy⟩

end Play
end Marked
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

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

end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096

open PMix.Twist
variable {ι : Type} [Countable ι] {M : ι → ProbabilityMeasure ℝ}

namespace Marked
variable {z w : Film U ι} {b k : ℕ → ℕ}


theorem choose_shadow (hz : z ∈ actual U ω M) (hd : ∀ i, Cascade.Diffuse (M i) (U.roofAt ω)) :
    ∃ w ∈ shadow z, Clear A w := by
  let Y := ↥(shadow z)
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have hc := shadow_bounded (film_in A hz) (box_compact A)
  have : Nonempty Y := hc.1.to_subtype
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hc.2
  have : TopologicalSpace.MetrizableSpace (ProbabilityMeasure Picture) := inferInstance
  have : TopologicalSpace.MetrizableSpace U.Screen := inferInstance
  have : TopologicalSpace.MetrizableSpace (Book (n+2)) := inferInstance
  have : TopologicalSpace.MetrizableSpace (ProbabilityMeasure (Book (n+2))) := inferInstance
  have : TopologicalSpace.MetrizableSpace Y :=
    marked_metric (X:=U.Screen) (ι:=ι) (unitLaw.map (record (0:Row (n+2)))) z
  let : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  have : SecondCountableTopology Y := inferInstance
  have : CompleteSpace Y := inferInstance
  have : PolishSpace Y := inferInstance
  have : StandardBorelSpace Y := inferInstance
  let P : Play U ω M Y := {
    step := (slide z).toMeasurableEquiv
    run := Subtype.val
    cont := continuous_subtype_val
    real := fun y ↦ actual_shadow hz y.property
    shift := fun _ ↦ rfl }
  obtain ⟨m,h,_,hm⟩ := exists_measurePreserving_probabilityMeasure (slide z).continuous
  obtain ⟨y,hy⟩ := P.choose A (m:=m) hd h
  exact ⟨y.val,y.property,hy⟩

end Marked
end PMix.Lineage.Atlas
end
