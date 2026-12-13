module
public import Szemeredi.GraphRun
public import Szemeredi.GraphMarkLabel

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

/-! # Local realization with a single uniform attached at the empty face

The empty face is a subset of every zero support. A single uniform there
can generate the entire independent auxiliary vector. The equality of
the joint laws below retains all the enlarged marks at the origin.
-/

open Seeds.Grid (Full Node zeroSupport cell)

/-- The same rule and the same input mark coordinates serve both laws. -/
theorem local_sample (hc : Moments.Listing.Captures K (production D a).maps F) :
    ∃ U : Scene d Y (Record Y) × unitInterval → Full d Y,
      (∀ j : Node d, Measurable[(sceneInfo Y (Record Y) (zeroSupport j)).prod inferInstance]
        (fun z => U z j)) ∧
      ∀ l : Bool,
        let π := (visibleLaw K before (marks K S F l)).prod Rejoin.V
        MeasurePreserving (fun z => (U z,z.1.2)) π (visibleLaw K after (marks K S F l)) ∧
        (∀ᵐ z ∂π, U z ∘ cell 0 = each after z.1.2) ∧
        (∀ᵐ z ∂π, ∀ s : Fin d → ℕ, S.label L (U z ∘ cell s) =
          if s = 0 then labelAt K R l (z.1.1 ∘ cell 0) else S.label L (z.1.1 ∘ cell s)) := by
  obtain ⟨_,_,href,_⟩ := Presentation.admissible_iff.mp S.ok
  obtain ⟨V,hu,h1,h2⟩ := Moments.Listing.realize K (production D a).maps F S.q hc
    L.hierarchy D.href D.hwit href S.idem (S.stationary L)
  have hs : good K L S F V := by
    intro l
    cases l
    · exact h1
    · exact h2
  obtain ⟨b⟩ := Bits.supply_exists (total d)
  let r := Prod.fst ∘ b.use
  have hr : MeasurePreserving r Rejoin.V (total d) := measurePreserving_fst.comp b.use_mp
  let φ : Scene d Y (Record Y) × unitInterval → Scene d Y (Record Y) × Extra d := Prod.map id r
  refine ⟨visibleRule K V ∘ φ,fun j => ?_,fun l => ?_⟩
  · let _ : MeasurableSpace (Scene d Y (Record Y)) := sceneInfo Y (Record Y) (zeroSupport j)
    exact (hu.visible K j).comp (measurable_id.prodMap hr.measurable)
  · let ξ := visibleLaw K before (marks K S F l)
    let _ := visibleLaw_prob K (marks K S F l) before_meas
    have h : MeasurePreserving φ (ξ.prod Rejoin.V) (scenario K before (marks K S F l)) :=
      (MeasurePreserving.id ξ).prod hr
    exact ⟨(hs l).output.comp h,h.quasiMeasurePreserving.ae (hs l).center,
      h.quasiMeasurePreserving.ae (cell_labels K R F l (hs l))⟩

end Entry
end Suffix
end Szemeredi.Graph
