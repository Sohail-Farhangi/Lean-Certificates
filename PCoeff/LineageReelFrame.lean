module

public import PCoeff.LineageReelShift
public import PMix.ReelFrame
public import PMix.ReelRecording
public import PMix.ReelPin
public import PMix.ReelMixture

/-! # Recorded samples over the invariant factor -/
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


namespace Reel
open PMix.Sectors
variable {Y : Type*} [MeasurableSpace Y] {A : U.Admitted ω D δ} (B : Reel A Y)

variable {ν : Measure B.Space}

theorem switch_key (i : ℤ × ℚ) (x : B.Space) : B.key (B.switch i x) = B.key x :=
  (B.shifted_key (B.key_pulse i.2 (B.level i.1 x)) (-i.1)).trans
    (congrArg B.key (B.inverse_level i.1 x))

theorem switch_level (a : ℤ) (i : ℤ × ℚ) :
    B.level a ∘ B.switch i = B.switch (i.1-a,i.2) ∘ B.level a := by
  simp only [switch,← Function.comp_assoc,← B.ladd]
  rw [show a + -i.1 = -(i.1-a) by omega]
  rw [Function.comp_assoc,Function.comp_assoc,← B.ladd,sub_add_cancel]
  rfl

theorem frame [StandardBorelSpace Y] (h : B.Law ν) :
    Components.Frame ν B.switch B.key B.level := by
  refine ⟨B.switch_law h,B.level_law h,?_,?_,?_,B.mkey,?_⟩
  · rw [B.lzero]; exact fun _ ↦ rfl
  · intro a; rw [B.ladd]
  · exact fun a i ↦ ⟨(i.1-a,i.2),EventuallyEq.of_eq (B.switch_level a i)⟩
  exact fun i ↦ EventuallyEq.of_eq (funext (B.switch_key i))

end Reel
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


namespace Reel
open PMix.Sectors
variable {Y : Type*} [MeasurableSpace Y] {A : U.Admitted ω D δ} (B : Reel A Y)

variable {ν : Measure B.Space}

theorem stack (x : B.Space) : A.Stacks B.chart B.view (B.level 1) x := by
  have h (z : B.Space) : A.Unpacks (B.chart (B.back z)) (B.chart z) (B.view (B.back z))
      (B.view z) := (B.read_back z).symm
  rw [B.lone]
  simpa only [Admitted.Stacks,B.ba] using h (B.advance x)

theorem recoding :
    A.Recording ν B.key B.level B.switch B.chart B.view B.whenAt := by
  refine ⟨B.mchart,B.mview,fun x y h ↦ congrArg B.state h,?_,?_,?_,?_,.of_forall B.stack⟩
  · intro i x y h
    exact congrArg (fun y ↦ (B.pulse_time i y).choose) h
  · exact fun q ↦ ⟨(0,q),fun x ↦ (B.pulse_time (0,q) (B.key x)).choose_spec.1 rfl⟩
  · intro i
    refine .of_forall fun x ↦ ?_
    unfold Admitted.Acts
    rw [B.pulse_real]
    exact (B.read_pulse _ _).symm
  refine .of_forall fun x ↦ ?_
  rw [B.lone,chart,chart,B.key_forward]
  exact B.link _

end Reel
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


namespace Reel
open PMix.Sectors
variable {Y : Type*} [MeasurableSpace Y] {A : U.Admitted ω D δ} (B : Reel A Y)

def pin (y : Y) (p : Graph) := B.atKey y ((A.Frame (B.state y)).snapBack p)

theorem mpin : Measurable (Function.uncurry B.pin) :=
  (measurable_fst.prodMk ((A.canopy (B.meas.comp measurable_fst)).watch
    measurable_snd)).subtype_mk

theorem mpin_y (y : Y) : Measurable (B.pin y) :=
  B.mpin.comp (measurable_const.prodMk measurable_id)

def lifted (κ : Kernel Y Graph) [IsMarkovKernel κ] : Kernel Y B.Space where
  toFun y := (κ y).map (B.pin y)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun E he ↦ ?_
    simp only [Measure.map_apply (B.mpin_y _) he]
    exact Kernel.measurable_kernel_prodMk_left (B.mpin he)

theorem lifted_eq (κ : Kernel Y Graph) [IsMarkovKernel κ] (y : Y) :
    B.lifted κ y = (κ y).map (B.pin y) := rfl

instance lifted_markov (κ : Kernel Y Graph) [IsMarkovKernel κ] :
    IsMarkovKernel (B.lifted κ) := by
  constructor
  intro y
  rw [B.lifted_eq]
  constructor
  rw [Measure.map_apply (B.mpin_y _) MeasurableSet.univ,preimage_univ,measure_univ]

end Reel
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


namespace Reel
open PMix.Sectors
variable {Y : Type*} [MeasurableSpace Y] {A : U.Admitted ω D δ} (B : Reel A Y)

theorem preserve_mix {X : Type*} [MeasurableSpace X] {κ : Kernel Y X} {m : Measure Y}
    {f : X → X} {S : Y → Y} (hf : Measurable f) (hs : MeasurePreserving S m m)
    (h : ∀ᵐ y ∂m, MeasurePreserving f (κ y) (κ (S y))) :
    MeasurePreserving f (κ ∘ₘ m) (κ ∘ₘ m) := by
  refine ⟨hf,?_⟩
  ext E he
  rw [Measure.map_apply hf he,Measure.bind_apply (hf he) κ.aemeasurable,
    Measure.bind_apply he κ.aemeasurable]
  calc
    _ = ∫⁻ y, κ (S y) E ∂m := by
      apply lintegral_congr_ae
      filter_upwards [h] with y hy
      exact hy.measure_preimage he.nullMeasurableSet
    _ = ∫⁻ y, κ y E ∂m := by
      rw [← lintegral_map (Kernel.measurable_coe κ he) hs.measurable,hs.map_eq]

end Reel
end PMix.Lineage.Atlas
end
