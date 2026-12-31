module

public import PMix.CollisionTime

/-! # Finite tubes and the error of moving the source -/
@[expose] public section
noncomputable section
namespace PMix.Isolation
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory
variable {X : Type*} [MeasurableSpace X] {m : Measure X} [IsFiniteMeasure m] {f : X → ℝ}

open scoped ENNReal
variable {T : ℝ → X → X} {E : Set X}


variable {Q : Set X} {L : ℝ}

def spill (T : ℝ → X → X) (Q : Set X) (L : ℝ) :=
  Prod.fst ⁻¹' Q ∩ tube T Qᶜ L

omit [MeasurableSpace X] in
theorem tube_subset (T : ℝ → X → X) (E : Set X) (L : ℝ) :
    tube T E L ⊆ univ ×ˢ Ico 0 L := fun _ h ↦ ⟨mem_univ _,h.1⟩

theorem cylinder_finite (m : Measure X) [IsFiniteMeasure m] (L : ℝ) :
    m.prod volume (univ ×ˢ Ico (0:ℝ) L) ≠ ⊤ := by
  rw [Measure.prod_prod,Real.volume_Ico]
  exact ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top

theorem tube_finite (m : Measure X) [IsFiniteMeasure m] (T : ℝ → X → X) (E : Set X) (L : ℝ) :
    m.prod volume (tube T E L) ≠ ⊤ :=
  ne_top_of_le_ne_top (cylinder_finite m L) (measure_mono (tube_subset T E L))

theorem tube_real (ht : Measurable (fun q : X × ℝ ↦ T q.2 q.1))
    (hv : ∀ t, MeasurePreserving (T t) m m) (he : MeasurableSet E) (hl : 0 < L) :
    (m.prod volume).real (tube T E L) = m.real E * L := by
  rw [measureReal_def,tube_mass ht hv he,Real.volume_Ico,sub_zero,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hl.le]
  rfl

end PMix.Isolation
