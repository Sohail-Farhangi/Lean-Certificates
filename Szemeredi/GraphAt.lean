module
public import Szemeredi.GraphRun
public import Szemeredi.GraphSourceConverge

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

/-! # Actual moving records on the marked grid and their physical projection -/

theorem readers (D : DiagramAt k d Y) :
    ∃ f : Face d → Y → ShiftSpace k, (∀ i, Measurable (f i)) ∧ ∀ r, f (opposite r) = D.row r := by
  classical
  have hi : Function.Injective (opposite (d := d)) := by
    intro i j h
    by_contra he
    have ht : i ∈ (opposite j).val := Finset.mem_erase.mpr ⟨he,Finset.mem_univ i⟩
    rw [← h] at ht
    exact Finset.notMem_erase i _ ht
  let f (i : Face d) := if h : ∃ r, opposite r = i then D.row h.choose
    else fun _ => (fun _ => false : ShiftSpace k)
  refine ⟨f,fun i => ?_,fun r => ?_⟩
  · unfold f
    split
    · exact D.meas _
    · exact measurable_const
  · have he : ∃ j, opposite j = opposite r := ⟨r,rfl⟩
    simp only [f,dite_eq_left he,hi he.choose_spec]

def presentMarks (K : Hierarchy.Keys D.ref) (a : ℕ) (F : Family d (D.Times Gamma))
    (s : D.Times Gamma) (z : film d k Y × Aux (Face d)) :=
  move K (production D a).maps F s (view 0 z.1.1,z.2)

variable {f : Face d → Y → ShiftSpace k}

theorem local_move (hf : ∀ i, Measurable (f i)) (s : D.Times Gamma) (j : Face (d+1)) :
    Measurable[((R.live i₀).M j).prod inferInstance]
      (fun z => wrap f (presentMarks K a F s z) j) := by
  let _ : MeasurableSpace (film d k Y × Aux (Face d)) := ((R.live i₀).M j).prod inferInstance
  refine Measurable.of_eval fun i => ?_
  by_cases h : full i ≤ j
  · simp only [wrap,mask,h,ite_true,pack]
    have hv := (R.old_view i₀ i).mono ((R.live i₀).mono h) le_rfl
    have hu : Measurable[(inferInstance : MeasurableSpace (Aux (Face d))),field unitInterval (Iic i)]
        id := measurable_id.mono le_rfl (field_le _)
    have hl : Measurable[((R.live i₀).M j).prod inferInstance,(R.live i₀).M j]
        (Prod.fst : film d k Y × Aux (Face d) → film d k Y) :=
      Measurable.of_comap_le le_sup_left
    have hr : Measurable[((R.live i₀).M j).prod inferInstance]
        (Prod.snd : film d k Y × Aux (Face d) → Aux (Face d)) :=
      Measurable.of_comap_le le_sup_right
    have hm := (move_local K (production D a).maps F s i).comp ((hv.comp hl).prodMk (hu.comp hr))
    exact (encode_meas (hf i)).comp hm
  · simp only [wrap,mask,h,ite_false]
    exact measurable_const

theorem moving_limit (hf : ∀ i, Measurable (f i)) (l : Bool) :
    Tendsto (fun s => (Bits.independent (uniform (Face d)) ((R.live i₀).side l)).map
      (fun z => exposeBoard (R.live i₀) (wrap f) (z.1,presentMarks K a F s z)))
        (S.q : Filter (D.Times Gamma))
        (𝓝 ((sourceLaw K R F l).map (exposeBoard (R.live i₀) (wrap f)))) := by
  let b := Classical.arbitrary (B k)
  let post := Prod.map (id : Fields.codes k (d+1) → Fields.codes k (d+1)) (mask (d := d) b)
  have hc : Continuous post := continuous_id.prodMap (mask_cont _)
  have ht := (ProbabilityMeasure.continuous_map hc).continuousAt.tendsto.comp
    (source_converge K R F i₀ f hf l)
  have hm (s : D.Times Gamma) : Measurable (presentMarks K a F s) :=
    (Moments.Listing.move_meas K (production D a).maps F s).comp
      (((view_meas _).comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
  have he {Z : Type} [MeasurableSpace Z] (π : ProbabilityMeasure Z) (u : Z → film d k Y)
      (v : Z → data d Y) (hu : Measurable u) (hv : Measurable v) :
      (π.map (fun z => ((R.live i₀).name (u z),pack f (v z)))).map post =
      π.map (fun z => exposeBoard (R.live i₀) (wrap f) (u z,v z)) :=
    ProbabilityMeasure.toMeasure_injective (Measure.map_map hc.measurable
      (((R.live i₀).name_meas.comp hu).prodMk ((Moments.Listing.pack_meas hf).comp hv)))
  have h0 := he (sourceLaw K R F l) Prod.fst Prod.snd measurable_fst measurable_snd
  have ht' := ht.congr' (Eventually.of_forall fun s =>
    he _ Prod.fst (presentMarks K a F s) measurable_fst (hm s))
  exact h0 ▸ ht'

end Entry
end Suffix
end Szemeredi.Graph
