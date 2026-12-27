module
public import Revision.SqSeries

/-! Measurable conjugacy on conull sets suffices to reproduce every invariant law. -/
@[expose] public section
noncomputable section
namespace Katznelson.Square
open Finset
open Set TopologicalSpace Filter Topology Function MeasureTheory
open scoped NNReal ENNReal


open Rotations
variable {a : Plane} (R : Run a)

def Run.shear (p : Plane) : Plane := (p.1,p.2 - (R.transfer p.1 : Torus))
def Run.undo (p : Plane) : Plane := (p.1,p.2 + (R.transfer p.1 : Torus))

theorem Run.recover : R.undo ∘ R.shear = id := by
  ext p <;> simp [shear,undo]

theorem Run.measurable_shear : Measurable R.shear :=
  measurable_fst.prodMk (measurable_snd.sub
    ((AddCircle.continuous_mk' _).measurable.comp (R.meas.comp measurable_fst)))

theorem Run.measurable_undo : Measurable R.undo :=
  measurable_fst.prodMk (measurable_snd.add
    ((AddCircle.continuous_mk' _).measurable.comp (R.meas.comp measurable_fst)))

theorem law_of_intertwining {F : Plane → Plane} {μ : Measure Plane}
    (h : MeasurePreserving F μ μ) (h' : ∀ᵐ x ∂μ, R.shear (F x) = a + R.shear x) :
    MeasurePreserving (fun p => a+p) (μ.map R.shear) (μ.map R.shear) := by
  have hh := R.measurable_shear
  refine ⟨measurable_const.add measurable_id,?_⟩
  rw [Measure.map_map (show Measurable (fun p => a+p) from measurable_const.add measurable_id) hh,
    Measure.map_congr (show (fun p => a+p) ∘ R.shear =ᵐ[μ] R.shear ∘ F from h'.mono (fun _ h => h.symm)),
    ← Measure.map_map hh h.measurable,h.map_eq]

end Katznelson.Square
end
