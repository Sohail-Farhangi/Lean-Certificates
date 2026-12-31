module

public import PCoeff.LineageReelFrame
public import PMix.ReelInside
public import PMix.ReelFamily
public import PMix.ReelPinned
public import PMix.ReelAverage

/-! # Pinning and recovering sample kernels -/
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

variable {κ : Kernel Y Graph} [IsMarkovKernel κ] {m : Measure Y}

def inside (κ : Kernel Y Graph) (y : Y) : Measure (B.pair y) :=
  (κ y).map (A.Frame (B.state y)).snapBack

theorem at_meas (y : Y) : Measurable (B.atKey y) :=
  (measurable_const.prodMk (A.Frame (B.state y)).snapshot_emb.measurable).subtype_mk

theorem at_preserves (κ : Kernel Y Graph) [IsMarkovKernel κ] (y : Y) :
    MeasurePreserving (B.atKey y) (B.inside κ y) (B.lifted κ y) := by
  refine ⟨B.at_meas y,?_⟩
  rw [inside,Measure.map_map (B.at_meas y) (A.Frame (B.state y)).mdecode]
  rfl

theorem pin_preserves (κ : Kernel Y Graph) [IsMarkovKernel κ] (y : Y) :
    MeasurePreserving (B.pin y) (κ y) (B.lifted κ y) := ⟨B.mpin_y _,rfl⟩

theorem pulse_at (y : Y) (p : B.pair y) (t : ℝ) :
    B.pulse t (B.atKey y p) = B.atKey y ((A.Frame (B.state y)).V.together.move t p) :=
  congrArg (fun a ↦ B.atKey y ((A.Frame (B.state y)).V.together.move t a)) (B.read_put y p)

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

variable {κ : Kernel Y Graph} [IsMarkovKernel κ] {m : Measure Y}

structure Family (m : Measure Y) (κ : Kernel Y Graph) : Prop where
  levels : MeasurePreserving B.step m m
  roll : ∀ᵐ y ∂m, MeasurePreserving (B.roll y) (B.inside κ y) (B.inside κ (B.step.symm y))
  vert : ∀ q : ℚ, ∀ᵐ y ∂m, MeasurePreserving ((A.Frame (B.state y)).V.together.move q)
    (B.inside κ y) (B.inside κ y)

theorem assembled (h : B.Family m κ) : B.Law (B.lifted κ ∘ₘ m) := by
  constructor
  · apply preserve_mix B.mback h.levels.symm
    filter_upwards [h.roll] with y hy
    have H := (B.at_preserves κ (B.step.symm y)).comp hy
    refine ⟨B.mback,?_⟩
    have he : B.back ∘ B.atKey y = B.atKey (B.step.symm y) ∘ B.roll y := funext (B.back_put y)
    rw [← (B.at_preserves κ y).map_eq,Measure.map_map B.mback (B.at_meas y),he]
    exact H.map_eq
  intro q
  apply preserve_mix (B.mpulse q) (MeasurePreserving.id m)
  filter_upwards [h.vert q] with y hy
  have H := (B.at_preserves κ y).comp hy
  refine ⟨B.mpulse q,?_⟩
  have he : B.pulse q ∘ B.atKey y =
      B.atKey y ∘ (A.Frame (B.state y)).V.together.move q := funext fun p ↦ B.pulse_at y p q
  conv_lhs => rw [← (B.at_preserves κ y).map_eq,Measure.map_map (B.mpulse q) (B.at_meas y),he]
  exact H.map_eq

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

variable {X : Type*} [MeasurableSpace X] {m : Measure Y} [IsProbabilityMeasure m]
  {w : X → Y} {κ : Kernel Y X} [IsMarkovKernel κ]

theorem pinned_map (hw : Measurable w) (h : ∀ᵐ y ∂m, ∀ᵐ x ∂κ y, w x = y) :
    m ⊗ₘ κ = (κ ∘ₘ m).map (fun x ↦ (w x,x)) := by
  ext E he
  have hp : Measurable (fun x ↦ (w x,x)) := hw.prodMk measurable_id
  rw [Measure.compProd_apply he, Measure.map_apply hp he,Measure.bind_apply (hp he) κ.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [h] with y hy
  apply measure_congr
  filter_upwards [hy] with x hx
  simp only [mem_preimage,hx]

theorem pinned_unique [StandardBorelSpace X] [Nonempty X] {η : Kernel Y X} [IsMarkovKernel η]
    (hw : Measurable w) (h : ∀ᵐ y ∂m, ∀ᵐ x ∂κ y, w x = y)
    (k : ∀ᵐ y ∂m, ∀ᵐ x ∂η y, w x = y)
    (he : η ∘ₘ m = κ ∘ₘ m) : η =ᵐ[m] κ := by
  have hj : m ⊗ₘ η = m ⊗ₘ κ := by rw [pinned_map hw k,he,← pinned_map hw h]
  have h₁ := eq_condKernel_of_measure_eq_compProd (ρ := m ⊗ₘ κ) η (by
    rw [Measure.fst_compProd,hj])
  have h₂ := eq_condKernel_of_measure_eq_compProd (ρ := m ⊗ₘ κ) κ (by
    rw [Measure.fst_compProd])
  rw [Measure.fst_compProd] at h₁ h₂
  filter_upwards [h₁,h₂] with y h₁ h₂ using h₁.trans h₂.symm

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

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {m : Measure Y} [IsProbabilityMeasure m] {κ : Kernel Y X} [IsMarkovKernel κ]
    {w : X → Y} {I : Type*} {T : I → X → X} {R : ℤ → X → X}

theorem kernel_barycenter {μ : Measure X} [IsProbabilityMeasure μ]
    (H : Components.Frame μ T w R) : H.kernel ∘ₘ μ = μ := by
  have he := condDistrib_comp_map H.meas.aemeasurable (μ := μ) aemeasurable_id
  rw [Measure.map_id] at he
  refine Eq.trans ?_ he
  ext E hE
  rw [Measure.bind_apply hE H.kernel.aemeasurable,Measure.bind_apply hE
    (condDistrib id (track μ T w R) μ).aemeasurable,lintegral_map
      (Kernel.measurable_coe _ hE) H.meas]
  rfl

end Reel
end PMix.Lineage.Atlas
end
