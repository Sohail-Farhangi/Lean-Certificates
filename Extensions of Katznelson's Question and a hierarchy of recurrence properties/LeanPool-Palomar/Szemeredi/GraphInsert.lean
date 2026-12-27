module
public import Szemeredi.GraphCost
public import Szemeredi.GraphPerform
public import Szemeredi.GraphReduction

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

open Hierarchy (Aux uniform)
open Moments.Listing (move move_local pack encode_meas)

/-! # Inserting one physical row without a sampling hypothesis -/

def rule {f : Face d → Y → ShiftSpace k} (hf : ∀ i, Measurable (f i))
    (he : ∀ i, f (opposite i) = D.row i) (hu : uses W) (hs : good K L S F W) :
    Rule (R.live i₀) S.q Prod.fst (Mask d (B k)) (data d Y) (total d) (uniform (Face d)) where
  box := wrap f
  box_meas := wrap_meas hf
  move := presentMarks K a F
  local_move := R.local_move i₀ F hf
  law := sourceLaw K R F
  converge := R.moving_limit i₀ F hf
  run := perform K W
  sample := R.perform_mp F hu hs
  locality := R.locality i₀ F f hu hs
  read := R.readRow i₀
  read_meas := R.read_meas i₀
  fixed := R.seen i₀ F he
  actual := R.actual i₀ F he
  physical := R.realization i₀ F he hs

include R in
theorem insert_row (i : Fin d) : Reached μ p a (d+1) := by
  obtain ⟨f,hf,he⟩ := readers D
  obtain ⟨G,hc⟩ := Moments.Listing.capture K (production D a).maps
  obtain ⟨ht,_,href,_⟩ := Presentation.admissible_iff.mp S.ok
  obtain ⟨V,hu,h1,h2⟩ := Moments.Listing.realize K (production D a).maps G S.q hc
    L.hierarchy D.href D.hwit href S.idem (S.stationary L)
  have hs : good K L S G V := by
    intro l
    cases l
    · exact h1
    · exact h2
  have hq : Tendsto Prod.fst (S.q : Filter (D.Times Gamma)) (p : Filter Gamma) := by
    have heq := congrArg (fun u : Ultrafilter Gamma => (u : Filter Gamma)) ht
    simp only [Ultrafilter.coe_map] at heq
    exact heq.le
  exact (R.rule i G hf he hu hs).trial.reached hq 0

end Entry

theorem extend_rows (k : ℕ) : ExtendRows k := by
  intro ν _ r hr n b hn _ X m t bo co sc me sb E H h
  let i : Fin n := ⟨0,hn⟩
  let _ : Nonempty X := nonempty_of_isProbabilityMeasure (E.marg (opposite i) : Measure X)
  obtain ⟨Q⟩ := select hr h
  obtain ⟨K'⟩ := Hierarchy.keys_exist H.hierarchy
  obtain ⟨J⟩ := make_entry H Q hn (Seeds.Grid.gridLaw K' H.hierarchy)
  exact J.insert_row i

end Suffix
end Szemeredi.Graph
