module

public import PCoeff.LineageTape
public import PMix.TapeFamily
public import PMix.TapeSplits
public import PMix.TapeGood
public import PMix.TapeMatch

/-! # Families of compatible observation tapes -/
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

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y]

namespace Index
variable (I : U.Index ω Y)

theorem vertical (y : Y) (t : ℝ) :
    MeasurePreserving ((A.Frame (I.node y)).V.together.move t)
      ((I.reel A).inside I.kernel y) ((I.reel A).inside I.kernel y) := by
  obtain ⟨b,k,hb,_,ht,_⟩ := realize_adjacent (I.real y)
  have hJ : Tendsto (fun j ↦ seen U ω (b j) (k j)) atTop (𝓝 (I.pairLaw y)) :=
    A.picture_limit (b := b) (k := k) ht.snd_nhds
  exact A.intrinsic_preserves (u := I.node y) hb ht.fst_nhds hJ t

theorem roll (y : Y) :
    MeasurePreserving ((I.reel A).roll y) ((I.reel A).inside I.kernel y)
      ((I.reel A).inside I.kernel (I.shift.symm y)) := by
  let z := I.shift.symm y
  obtain ⟨b,k,_,_,ht,hs⟩ := realize_adjacent (I.real z)
  have he : I.play z 1 = I.play y 0 := by
    unfold z
    rw [← I.next_zero,MeasurableEquiv.apply_symm_apply]
  rw [he] at hs
  have hJ : Tendsto (fun j ↦ seen U ω (b j) (k j)) atTop (𝓝 (I.pairLaw z)) :=
    A.picture_limit (b := b) (k := k) ht.snd_nhds
  have hL : Tendsto (fun j ↦ seen U ω (b j+1) (k j)) atTop (𝓝 (I.pairLaw y)) :=
    A.picture_limit (b := fun j ↦ b j+1) (k := k) hs.snd_nhds
  exact A.intrinsic_step (u := I.node z) (v := I.node y) ((I.reel A).prev y)
    ht.fst_nhds hs.fst_nhds hJ hL

theorem family {m : Measure Y} (h : MeasurePreserving I.shift m m) :
    (I.reel A).Family m I.kernel :=
  ⟨h,.of_forall (I.roll A),fun q ↦ .of_forall fun y ↦ I.vertical A y q⟩

end Index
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

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y]

def Admitted.Splits (u : U.states ω) (J : ProbabilityMeasure Graph) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∃ (X : Type) (_ms : MeasurableSpace X) (m : Measure X),
    IsProbabilityMeasure m ∧ ∃ L : Kernel X (A.Frame u).Pair, IsMarkovKernel L ∧
      L ∘ₘ m = A.intrinsic u J ∧ ∀ᵐ x ∂m, A.Ladder b u (L x)

namespace Index
variable (I : U.Index ω Y)

theorem choose [StandardBorelSpace Y] [Nonempty Y] {m : Measure Y} [IsProbabilityMeasure m]
    (h : MeasurePreserving I.shift m m) :
    ∃ y : Y, A.Splits (I.node y) (I.pairLaw y) := by
  obtain ⟨b,hb,ht⟩ := (I.reel A).decomposition (I.family A h)
  obtain ⟨y,L,hL,h₁,h₂⟩ := ht.exists
  exact ⟨y,b,hb,(I.reel A).Space,inferInstance,(I.reel A).lifted I.kernel y,
    inferInstance,L,hL,h₁,h₂⟩

end Index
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

variable {z w : U.Tape} {b k : ℕ → ℕ} {ρ : CouplingSpace}

include A in
theorem Admitted.graph_tape (hρ : GraphLimit (exchange U.docket.π (U.docket.strip (U.parameter ω))) ρ) :
    ∃ z ∈ U.actual ω, ∃ (t : ℝ) (_ : 0 < t) (b k : ℕ → ℕ),
      Tendsto (fun j ↦ (U.scaleAt ω (b j))⁻¹ * (k j : ℝ)) atTop (𝓝 t) ∧
      Tendsto (fun j ↦ U.screen ω (b j) (k j)) atTop (𝓝 (z 0)) ∧
      (z 0).2.map Prod.snd = ρ := by
  obtain ⟨q,hq,hl⟩ := hρ
  obtain ⟨r,b,hr,hb,h⟩ := A.matching hq
  obtain ⟨z,d,hd,he⟩ := A.tape_extract b (q ∘ r)
  have hz := actual_of (b := b ∘ d) (k := q ∘ r ∘ d)
    (hb.comp hd.tendsto_atTop) (hq.comp (hr.comp hd.tendsto_atTop)) he
  obtain ⟨t,ht,l,hf,hm⟩ := isCompact_Icc.tendsto_subseq
    (x := fun j ↦ (U.scaleAt ω (b (d j)))⁻¹ * (q (r (d j)) : ℝ)) (fun j ↦ h (d j))
  have hs : Tendsto (fun j ↦ U.screen ω (b (d j)) (q (r (d j)))) atTop (𝓝 (z 0)) := by
    simpa only [sampleTape,add_zero,Int.toNat_natCast,Function.comp_apply] using tendsto_pi_nhds.mp he 0
  exact ⟨z,hz,t,lt_of_lt_of_le (by norm_num) ht.1,b ∘ d ∘ l,q ∘ r ∘ d ∘ l,hm,
    hs.comp hf.tendsto_atTop,A.old_limit (b := b ∘ d) (k := q ∘ r ∘ d) hs.snd_nhds
      (hl.comp (hr.comp hd.tendsto_atTop))⟩

end PMix.Lineage.Atlas
end
