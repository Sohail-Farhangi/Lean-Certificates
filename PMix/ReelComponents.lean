module

public import PMix.ReelPinned
public import PMix.ReelAverage

/-! # Disintegration inside each fixed history -/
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


namespace Reel
open PMix.Sectors
variable {Y : Type*} [MeasurableSpace Y] {A : U.Admitted ω D δ} (B : Reel A Y)

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {m : Measure Y} [IsProbabilityMeasure m] {κ : Kernel Y X} [IsMarkovKernel κ]
    {w : X → Y} {I : Type*} {T : I → X → X} {R : ℤ → X → X}

theorem component_identity [Countable I] [MeasurableEq Y]
    (H : Components.Frame (κ ∘ₘ m) T w R)
    (hw : ∀ᵐ y ∂m, ∀ᵐ x ∂κ y, w x = y) :
    H.kernel ∘ₖ κ =ᵐ[m] κ := by
  apply pinned_unique H.base hw
  · have h : ∀ᵐ x ∂(κ ∘ₘ m), ∀ᵐ a ∂H.kernel x, w a = w x :=
      H.split.mono fun _ hx ↦ hx.2.2.1
    filter_upwards [hw,Measure.ae_ae_of_ae_comp h] with y hy hh
    refine Kernel.ae_comp_of_ae_ae (measurableSet_eq_fun H.base measurable_const) ?_
    filter_upwards [hy,hh] with x hx ha
    exact ha.mono fun a he ↦ he.trans hx
  rw [← Measure.comp_assoc,kernel_barycenter]

theorem lifted_key [MeasurableEq Y] (κ : Kernel Y Graph) [IsMarkovKernel κ] (y : Y) :
    ∀ᵐ x ∂B.lifted κ y, B.key x = y := by
  rw [B.lifted_eq]
  refine (ae_map_iff (B.mpin_y _).aemeasurable (measurableSet_eq_fun B.mkey
    measurable_const)).mpr ?_
  exact .of_forall fun _ ↦ rfl

end Reel
end PMix.Reversal.Atlas
