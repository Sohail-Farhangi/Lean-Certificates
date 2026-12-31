module

public import PMix.ReelFamily

/-! # Recovery of conditional laws from their mixture and a label -/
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
end PMix.Reversal.Atlas
