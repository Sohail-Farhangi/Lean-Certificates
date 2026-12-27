module
public import Szemeredi.GraphEntrance

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

namespace Suffix

open Replicas

variable {k d a : ℕ} {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y]
    [BorelSpace Y] [MetrizableSpace Y] [SecondCountableTopology Y] [CompactSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    {D : DiagramAt k d Y} {μ : ProbabilityMeasure (ShiftSpace k)}
    {p : Ultrafilter Gamma} {α β : ProbabilityMeasure (space d Y)}
    (L : Level D μ a) (S : Selected D a p)

/-! # The two laws after adjoining the physical coordinate -/
namespace Entry

abbrev film (d k : ℕ) (Y : Type) := space d Y × ShiftSpace k

def stack (L : Level D μ a) (z : space d Y) : film d k Y := (z,L.diagonal.x (view 0 z))

omit [StandardBorelSpace Y] [Nonempty Y] [TopologicalSpace Y] [BorelSpace Y]
    [MetrizableSpace Y] [SecondCountableTopology Y] [CompactSpace Y] in
theorem stack_meas : Measurable (stack L) :=
  measurable_id.prodMk (L.diagonal.mp.measurable.comp (view_meas _))

variable {L S} (R : Entry L S α β)

def ref : ProbabilityMeasure (film d k Y) :=
  ⟨R.sample.joint (α : Measure _) (originLabel L S),
    (Measure.isProbabilityMeasure_map_iff (R.sample.drawn
      (π := (α : Measure _)) (measurable_origin (L := L) (S := S))).measurable.aemeasurable).mpr
        inferInstance⟩

def wit (L : Level D μ a) (β : ProbabilityMeasure (space d Y)) : ProbabilityMeasure (film d k Y) :=
  β.map (stack L)

theorem paired :
    (wit L β : Measure (film d k Y)).map (Prod.map (labels (S.label L)) id) =
    (R.ref : Measure (film d k Y)).map (Prod.map (labels (S.label L)) id) := by
  let : StandardBorelSpace (Alphabet k) := inferInstance
  have : StandardBorelSpace (Moments.Grid.Off d → Alphabet k) := inferInstance
  have hm := Moments.Grid.punctured_meas (S.measurable L)
  change ((β : Measure _).map (stack L)).map _ = _
  rw [Measure.map_map (hm.prodMap measurable_id) (stack_meas L)]
  exact R.sample.entrance R.grid.witness hm measurable_origin hm R.law R.conclusion.puncture

theorem ref_act (i : Fin d) (g : Axes k) : MeasurePreserving
    (Prod.map (L.exterior.lift g) (outside k a g))
    (R.ref : Measure (film d k Y)) (R.ref : Measure (film d k Y)) := by
  refine R.sample.symmetry measurable_origin R.law
    (L.exterior.preserve g (reference R.grid) (L.exterior.ref g)) (L.exterior.wit g)
    (rollIso g) (continuous_symShift _).measurable ?_ (R.equiv g) (common_equiv L g i)
  intro z
  change S.label L (view 0 (L.exterior.lift g z)) = roll g (S.label L (view 0 z))
  rw [L.exterior.read_lift,S.equivariant]

include R in
theorem wit_act (i : Fin d) (g : Axes k) : MeasurePreserving
    (Prod.map (L.exterior.lift g) (outside k a g))
    (wit L β : Measure (film d k Y)) (wit L β : Measure (film d k Y)) := by
  have ht := L.exterior.preserve g (witness R.grid) (L.exterior.wit g)
  have hm : Measurable (Prod.map (L.exterior.lift g) (outside k a g)) :=
    ht.measurable.prodMap (continuous_symShift _).measurable
  refine ⟨hm,?_⟩
  change ((β : Measure _).map (stack L)).map _ = (β : Measure _).map (stack L)
  rw [Measure.map_map hm (stack_meas L)]
  have he : Prod.map (L.exterior.lift g) (outside k a g) ∘ stack L =ᵐ[(β : Measure _)]
      stack L ∘ L.exterior.lift g := by
    filter_upwards [R.grid.witness.quasiMeasurePreserving.ae (common_equiv L g i)] with z hz
    refine Prod.ext ?_ ?_
    · rfl
    change outside k a g (L.diagonal.x (view 0 z)) = L.diagonal.x (view 0 (L.exterior.lift g z))
    rw [L.exterior.read_lift]
    exact hz.symm
  rw [Measure.map_congr he,← Measure.map_map (stack_meas L) ht.measurable,ht.map_eq]

end Entry
end Suffix
end Szemeredi.Graph
