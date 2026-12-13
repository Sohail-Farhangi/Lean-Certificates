module
public import Szemeredi.GraphRunStar
public import Szemeredi.ArrayListing
public import Szemeredi.GraphNoStar
public import Szemeredi.GraphSource

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
namespace Suffix

open Replicas

variable {k d a : ℕ} {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y]
    [BorelSpace Y] [MetrizableSpace Y] [SecondCountableTopology Y] [CompactSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    {D : DiagramAt k d Y} {μ : ProbabilityMeasure (ShiftSpace k)}
    {p : Ultrafilter Gamma} {α β : ProbabilityMeasure (space d Y)}
    (L : Level D μ a) (S : Selected D a p)


namespace Entry

open Parts MeasurableSpace
open Seeds.Grid (gridRef gridWit Scene Extra total uses visibleRule segment sceneInfo)
open Moments.Listing (Record B)

variable {L S} {K : Hierarchy.Keys D.ref} (R : Entry L S (gridRef K) (gridWit K D.wit))
    (i₀ : Fin d)

set_option linter.unusedSectionVars false

open Seeds.Grid (visibleLaw scenario Success visibleLaw_prob each)
open Moments.Listing (Family before after before_meas after_meas)
variable {W : Seeds.Grid.Trial d (Record Y) → space d Y}
    (F : Family d (D.Times Gamma))

/-! # The input of the visible rule and its dependence on a face -/

abbrev good (K : Hierarchy.Keys D.ref) (L : Level D μ a) (S : Selected D a p)
    (F : Family d (D.Times Gamma)) (W : Seeds.Grid.Trial d (Record Y) → space d Y) :=
  ∀ l, Success K (marks K S F l) (S.label L) before after (visibleRule K W)

theorem scatter_mp (l : Bool) :
    MeasurePreserving scatter ((sourceLaw K R F l : Measure (Frame d k Y)).prod (total d))
      (scenario K before (marks K S F l)) := by
  let _ := visibleLaw_prob K (marks K S F l) before_meas
  have hm : Measurable (scatter (d := d) (k := k) (Y := Y)) := by unfold scatter; fun_prop
  apply Seeds.Grid.push_mp ((observe_mp K R F l).prod (MeasurePreserving.id (total d))) hm
  exact measurePreserving_fst.prod (MeasurePreserving.id (total d))

theorem perform_center (hs : good K L S F W) (l : Bool) :
    ∀ᵐ z ∂((sourceLaw K R F l : Measure (Frame d k Y)).prod (total d)),
      view 0 (perform K W z).1 = each after z.1.2 :=
  (R.scatter_mp F l).quasiMeasurePreserving.ae (hs l).center

theorem perform_plain (hs : good K L S F W) (j : Face (d+1)) (hj : ¬ star j) (l : Bool) :
    ∀ᵐ z ∂((sourceLaw K R F l : Measure (Frame d k Y)).prod (total d)),
      (R.live i₀).name z.1.1 j = (R.live i₀).name (perform K W z) j := by
  have h (s : Fin d → ℕ) : ∀ᵐ z ∂((sourceLaw K R F l : Measure (Frame d k Y)).prod (total d)),
      s ≠ 0 → S.label L (view s z.1.1.1) = S.label L (view s (perform K W z).1) := by
    by_cases he : s = 0
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    filter_upwards [(R.scatter_mp F l).quasiMeasurePreserving.ae ((hs l).labels s he)] with z hz
    exact fun _ => hz.symm
  filter_upwards [ae_all_iff.mpr h] with z hz
  exact R.plain_equal i₀ (split_full K L.hierarchy (S.measurable L)) j hj z.1.1 (perform K W z) hz rfl

theorem locality (f : Face d → Y → ShiftSpace k) (hu : uses W) (hs : good K L S F W)
    (j : Face (d+1)) : ∃ g : Frame d k Y × Extra d → film d k Y,
    Measurable[room (R.live i₀) (wrap f) j,(R.live i₀).M j] g ∧
      ∀ l, ∀ᵐ z ∂((sourceLaw K R F l : Measure (Frame d k Y)).prod (total d)),
        (R.live i₀).name (g z) j = (R.live i₀).name (perform K W z) j := by
  by_cases hj : star j
  · obtain ⟨t,rfl⟩ := star_is_full hj
    exact ⟨_,R.star_local i₀ f hu t,fun _ => Eventually.of_forall fun _ => rfl⟩
  exact ⟨_,room_static _ _ _,R.perform_plain i₀ F hs j hj⟩

end Entry
end Suffix
end Szemeredi.Graph
