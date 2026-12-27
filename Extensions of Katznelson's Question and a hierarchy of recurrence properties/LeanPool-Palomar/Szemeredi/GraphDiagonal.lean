module
public import Szemeredi.GraphGrid
public import Szemeredi.GraphSelected

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Invariance of replicated grid laws under the diagonal exterior action -/

open Seeds.Grid Replicas
namespace Suffix.Exterior
variable {k d a : ℕ} {Y : Type} [m : MeasurableSpace Y] {D : DiagramAt k d Y}
    (E : Exterior D a)

def lift (g : Axes k) (z : Cell (Node d) Y) (i : Node d) :=
  E.rep g (support i) (z i)

theorem lift_meas (g : Axes k) : Measurable (E.lift g) :=
  measurable_pi_iff.mpr fun i => (E.rep g _).mp.measurable.comp (measurable_pi_apply i)

theorem lift_one (z : Cell (Node d) Y) : E.lift 1 z = z := by
  funext i
  rw [lift,map_one]
  rfl

theorem lift_mul (g h : Axes k) (z : Cell (Node d) Y) :
    E.lift (g*h) z = E.lift g (E.lift h z) := by
  funext i
  rw [lift,map_mul]
  rfl

theorem read_lift (g : Axes k) (s : Fin d → ℕ) (z : Cell (Node d) Y) :
    view s (E.lift g z) = D.applyMaps (E.rep g) (view s z) := by
  funext i
  change (E.rep g (support (cell s i))) (z (cell s i)) = _
  rw [support_cell]
  rfl

theorem lift_coord (g : Axes k) (i : Node d) :
    (coordinate Y i).comap (E.lift g) = coordinate Y i := by
  have h (t : Axes k) : (coordinate Y i).comap (E.lift t) ≤ coordinate Y i := by
    rw [coordinate,MeasurableSpace.comap_comp]
    change m.comap ((E.rep t (support i)).toFun ∘ fun z : Cell (Node d) Y => z i) ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (E.rep t _).mp.measurable.comap_le
  refine le_antisymm (h g) ?_
  have ht := MeasurableSpace.comap_mono (g := E.lift g) (h g⁻¹)
  rw [MeasurableSpace.comap_comp,show E.lift g⁻¹ ∘ E.lift g = id from funext fun z =>
    by simp [Function.comp_apply,← lift_mul,lift_one],MeasurableSpace.comap_id] at ht
  exact ht

theorem lift_field (g : Axes k) (S : Set (Node d)) :
    (field Y S).comap (E.lift g) = field Y S := by
  rw [field,local_comap]
  simp only [lift_coord]

variable {α : Measure (Cell (Node d) Y)} [IsProbabilityMeasure α]
    {ν : ProbabilityMeasure (Cell (Face d) Y)}

theorem preserve (g : Axes k) (h : Grid D.ref ν α)
    (hν : MeasurePreserving (D.applyMaps (E.rep g)) (ν : Measure _) (ν : Measure _)) :
    MeasurePreserving (E.lift g) α α := by
  have hm := E.lift_meas g
  have hp : IsProbabilityMeasure (α.map (E.lift g)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hk (s : Fin d → ℕ) (τ : ProbabilityMeasure (Cell (Face d) Y))
      (hv : MeasurePreserving (view s) α (τ : Measure _))
      (ht : MeasurePreserving (D.applyMaps (E.rep g)) (τ : Measure _) (τ : Measure _)) :
      MeasurePreserving (view s) (α.map (E.lift g)) (τ : Measure _) := by
    refine ⟨view_meas _,?_⟩
    rw [Measure.map_map (view_meas _) hm,show view s ∘ E.lift g =
      D.applyMaps (E.rep g) ∘ view s from funext (E.read_lift g s)]
    exact (ht.comp hv).map_eq
  refine ⟨hm,Replicas.unique ?_ h⟩
  refine ⟨hk 0 ν h.base hν,fun s hs => hk s _ (h.off s hs) (E.ref g),fun i hi => ?_⟩
  apply relative_map (show MeasurePreserving (E.lift g) α (α.map (E.lift g)) from ⟨hm,rfl⟩)
    (coord_le _) (field_le _) (field_le _)
  rw [E.lift_coord,E.lift_field,E.lift_field]
  exact h.fresh i hi

end Suffix.Exterior
end Szemeredi.Graph
