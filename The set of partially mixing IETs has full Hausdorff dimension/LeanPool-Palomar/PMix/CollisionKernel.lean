module

public import PMix.CollisionMass

/-! # Recurrence of the small-collision test on conditional laws -/
@[expose] public section
noncomputable section
namespace PMix.Isolation
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory
variable {X : Type*} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m] {f : X → ℝ}

variable {Y : X → Type*} [∀ x, MeasurableSpace (Y x)] {κ : Kernel X X} [IsMarkovKernel κ]

theorem measurable_mass {F : ∀ x, Y x → ℝ} {p : ∀ x, X → Y x}
    (hf : ∀ x, Measurable (F x)) (hp : ∀ x, Measurable (p x))
    (hu : Measurable fun z : X × X ↦ F z.1 (p z.1 z.2)) (r : ℝ) :
    Measurable fun x ↦ mass ((κ x).map (p x)) (F x) r := by
  let U := {z : X × X × X | |F z.1 (p z.1 z.2.1) - F z.1 (p z.1 z.2.2)| ≤ r}
  have hm : MeasurableSet U := measurableSet_le (continuous_abs.measurable.comp
    ((hu.comp (measurable_fst.prodMk measurable_snd.fst)).sub
      (hu.comp (measurable_fst.prodMk measurable_snd.snd)))) measurable_const
  have he (x) : mass ((κ x).map (p x)) (F x) r =
      ((κ.prod κ) x (Prod.mk x ⁻¹' U)).toReal := by
    rw [mass,measureReal_def,Measure.map_prod_map _ _ (hp x) (hp x),
      Measure.map_apply ((hp x).prodMap (hp x)) (mclose (hf x) _),Kernel.prod_apply]
    rfl
  simp only [he]
  exact (Kernel.measurable_kernel_prodMk_left hm).ennreal_toReal

end PMix.Isolation
