module

public import Szemeredi.MomentsMask
public import Szemeredi.MomentsJointFresh

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace
open TopologicalSpace
namespace Szemeredi.Moments.Grid

open Szemeredi.Graph (Cell FaceAction coordinate field Hierarchy)
open Szemeredi.Seeds (RelativeTo localField le_localField)

variable {Ω : Type*} [mo : MeasurableSpace Ω] {μ : Measure Ω}
  {J X : Type} [DecidableEq J] [Fintype J] [mx : MeasurableSpace X]
  {z : Ω → Pair J X} {j i : J}


open Szemeredi.Graph.Hierarchy (below below_meas below_field)
variable [PartialOrder J]

/-- The designated coordinate is the entire face, so its literal parent
tuple is recovered almost surely by a measurable restriction map. -/
def Records (ρ : ProbabilityMeasure (Cell J X)) (j : J) (p : X → Iio j → X) : Prop :=
  ∀ᵐ y ∂(ρ : Measure (Cell J X)), p (y j) = below j y

def IndependentAt (ρ : ProbabilityMeasure (Cell J X)) (j : J) : Prop :=
  RelativeTo (ρ : Measure (Cell J X)) (coordinate X j)
    (field X {i | i ≠ j}) (field X (Iio j))


variable {p : X → Iio j → X}

omit [Fintype J] [DecidableEq J] in
theorem maximal_independent {ρ ω : ProbabilityMeasure (Cell J X)} (h : Hierarchy ρ ω)
    (hj : IsMax j) : IndependentAt ρ j := by
  have he : {i | i ≠ j} = {i | ¬ j ≤ i} := by
    ext i
    exact ⟨fun h' h => h' (le_antisymm (hj h) h),
      fun h' e => h' (show j ≤ i from e.symm ▸ le_rfl)⟩
  unfold IndependentAt
  rw [he]
  exact h.relative _

omit mo [Fintype J] in
theorem below_old (z : Ω → Pair J X) (j : J) :
    Measurable[oldOthers z j] (below j ∘ Prod.fst ∘ z) := by
  let _ : MeasurableSpace Ω := oldOthers z j
  exact Measurable.of_eval fun i => (off_meas (ne_of_lt i.property)).1

omit mo [Fintype J] in
theorem below_new (z : Ω → Pair J X) (j : J) :
    Measurable[bothOthers z j] (below j ∘ Prod.snd ∘ z) := by
  let _ : MeasurableSpace Ω := bothOthers z j
  exact Measurable.of_eval fun i => (off_meas (ne_of_lt i.property)).2

variable {S : Type} [Semigroup S] [TopologicalSpace X] [CompactSpace X]
  [MetrizableSpace X] [SecondCountableTopology X] [BorelSpace X]
  {D : FaceAction S J X} {ρ : ProbabilityMeasure (Cell J X)}
  {q : Ultrafilter S}
  (hd : D.consistent ρ)
  (hz : MeasurePreserving z μ (Szemeredi.Graph.limit q (D.motion.graph ρ) : Measure (Pair J X)))
  [IsProbabilityMeasure μ]

theorem on_graph (hp : Measurable p) (hi : IndependentAt ρ j)
    (hr : Records ρ j p) :
    Fresh (old_mp hd hz j) hp.comap_le (old_le (j := j) hz.measurable) := by
  have h : RelativeTo (ρ : Measure (Cell J X)) (coordinate X j) (field X {i | i ≠ j})
      (MeasurableSpace.comap (below (Y := X) j) inferInstance) := by
    change RelativeTo _ _ _ (Seeds.observed (below (Y := X) j))
    rw [below_field]
    exact hi
  have hf := fresh_actual (hd j) (Sections.coordinate_le X {i | i ≠ j})
    hp (below_meas j) h (EventuallyEq.symm hr)
  exact hf.lift (input_mp hz) (old_le hz.measurable) (old_field j)

theorem as_relative {Ω Z : Type*} {L : MeasurableSpace Ω} [mo : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Z} [mz : MeasurableSpace Z] {ν : Measure Z}
    [IsProbabilityMeasure ν] {x : Ω → Z} {hx : MeasurePreserving x μ ν}
    {hL : L ≤ mo} {hm : m ≤ mz} (hf : Fresh hx hm hL) :
    RelativeTo μ (mz.comap x) L (m.comap x) := by
  rintro _ ⟨A, ha, rfl⟩
  have hi : (pull hx (ind ν ha 1) : Ω → ℝ) =ᵐ[μ] (x ⁻¹' A).indicator (1 : Ω → ℝ) := by
    rw [pull_ind]
    exact ind_ae _ _
  have he := ((Q_ae hL _).trans (condExp_congr_ae hi)).symm
  rw [hf, ← pull_cond hx hm] at he
  exact he.trans ((Q_ae _ _).trans (condExp_congr_ae hi))

end Szemeredi.Moments.Grid
