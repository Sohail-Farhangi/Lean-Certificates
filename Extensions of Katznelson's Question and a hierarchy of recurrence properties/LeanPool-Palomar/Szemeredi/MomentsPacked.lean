module
public import Szemeredi.MomentsVisible
public import Szemeredi.MomentsEncode

@[expose] public section
noncomputable section
open MeasureTheory Filter Set MeasurableSpace TopologicalSpace
open scoped Topology Classical
namespace Szemeredi.Moments.Listing

open Szemeredi.Graph (Cell Face FaceAction coordinate field Hierarchy Motion field_le)
open Szemeredi.Seeds (RelativeTo localField le_localField observed observed_pi Obs readBit Lists)
open Szemeredi.Seeds.Grid (Node support cell address origin support_cell cell_address cell_of_le
  Noise noise Full roll gridRef rename rename_cell proper independent_fields)
open Szemeredi.Graph.Hierarchy (Keys Aux)

variable {d : ℕ} {S X : Type}

open Szemeredi.Seeds.Table (event event_meas)
open Szemeredi.Seeds.Grid (roll_local roll_meas roll_equivariant gridRef_mp)
open Szemeredi.Graph (comap_field coord_le relative_map)

variable [mx : MeasurableSpace X] [Semigroup S]
  {ρ ν : ProbabilityMeasure (Cell (Face d) X)}
  (K : Keys ρ) (D : FaceAction S (Face d) X)

open Szemeredi.Graph (limit limit_fixed limit_map)
open Szemeredi.Moments.Grid (Pair replicate measureGraph whole)

variable (F : Family d S) (q : Ultrafilter S)


open Szemeredi.Seeds.Grid (gridLaw gridWit gridWit_mp Base)
open Szemeredi.Moments.Grid (view view_meas grownLabels marked_labels)
attribute [local instance] Ultrafilter.mul

open Szemeredi.Graph.Hierarchy (World uniform extended)
open Szemeredi.Seeds.Grid (insertOrigin inputLaw insert_mp replaced_mp put_origin roll_cell)
variable [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X]
open Szemeredi.Graph (limit_tendsto)

set_option synthInstance.maxSize 4096
open Szemeredi.Graph.Bits (Code)
open Szemeredi.Graph (Test)

variable {k : ℕ} (f : Face d → X → ShiftSpace k)


/-! ## Rectangular tests on the compact physical codes -/

def actual (ν : ProbabilityMeasure (Cell (Face d) X)) (s : S) :=
  (source ν).map (move K D F s)

omit [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [SecondCountableTopology X]
  [BorelSpace X] in
theorem actual_mark (s : S) :
    MeasurePreserving (move K D F s) (extended ν)
      (actual K D F ν s : Measure (Cell (Face d) (Record X))) :=
  ⟨move_meas K D F s,rfl⟩

omit [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [SecondCountableTopology X]
  [BorelSpace X] in
theorem actual_old (s : S) :
    MeasurePreserving (Prod.fst ∘ unpack)
      (actual K D F ν s : Measure (Cell (Face d) (Record X))) (ν : Measure _) :=
  pushed (move_meas K D F s) (measurable_fst.comp unpack_meas) measurePreserving_fst

omit [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [SecondCountableTopology X]
  [BorelSpace X] in
theorem actual_coord (h : D.consistent ν) (i : Face d) (s : S) :
    MeasurePreserving (fun z => (z i).1)
      (actual K D F ν s : Measure (Cell (Face d) (Record X))) (D.marg i : Measure X) ∧
    MeasurePreserving (fun z => (z i).2.1)
      (actual K D F ν s : Measure (Cell (Face d) (Record X))) (D.marg i : Measure X) :=
  ⟨(h i).comp (actual_old K D F s),
    pushed (move_meas K D F s)
      (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i)))
      ((D.mp s i).comp ((h i).comp measurePreserving_fst))⟩

omit mx [CompactSpace X] [MetrizableSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem unpack_old_cont : Continuous (Prod.fst ∘ unpack (d := d) (X := X)) :=
  continuous_pi fun i => continuous_fst.comp (continuous_apply i)

variable [StandardBorelSpace X]

omit [CompactSpace X] in
theorem actual_visible (h : D.consistent ν) (hf : ∀ i, Measurable (f i)) :
    Visible (actual K D F ν) (pack f) := by
  apply Visible.pi
  intro i
  have ho : Continuous (fun z : Cell (Face d) (Record X) => (z i).1) :=
    continuous_fst.comp (continuous_apply _)
  have hv : Continuous (fun z : Cell (Face d) (Record X) => (z i).2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_apply _))
  have hb : Continuous (fun z : Cell (Face d) (Record X) => (z i).2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_apply _))
  have h₁ := visible_marginal ho (fun s => (actual_coord K D F h i s).1)
    Szemeredi.Graph.Bits.encode_meas
  have h₂ := visible_marginal hv (fun s => (actual_coord K D F h i s).2)
    Szemeredi.Graph.Bits.encode_meas
  have h₃ := visible_continuous (actual K D F ν) hb
  have h₄ := visible_marginal hv (fun s => (actual_coord K D F h i s).2) (hf i)
  exact h₁.prod (h₂.prod (h₃.prod h₄))

omit [CompactSpace X] in
theorem stable_of_limit {π : ProbabilityMeasure (Cell (Face d) (Record X))}
    (ht : Tendsto (actual K D F ν) (q : Filter S) (𝓝 π))
    (h : D.consistent ν) (hf : ∀ i, Measurable (f i)) :
    Stable (extended ν) (π : Measure (Cell (Face d) (Record X))) Prod.fst
      (fun s => pack f ∘ move K D F s) (Prod.fst ∘ unpack) (pack f) (q : Filter S) := by
  intro A hA C hC
  have hx := Szemeredi.Graph.Test.marginal unpack_old_cont
    (ν := ν) (actual_old K D F) hA
  have hy := actual_visible K D F f h hf C hC
  have t := (hx.inter hy).tendsto ht
  have hd := (hx.inter hy).measurable
  simp_rw [← (actual_mark K D F _).measureReal_preimage hd.nullMeasurableSet] at t
  exact t

theorem reference_stable (h : Hierarchy ρ ν) (hr : D.consistent ρ)
    (_hw : D.consistent ν) (f : Face d → X → ShiftSpace k) (hf : ∀ i, Measurable (f i)) :
    Stable (extended ρ) (originLaw (reference K D F q) : Measure (Cell (Face d) (Record X)))
      Prod.fst (fun s => pack f ∘ move K D F s) (Prod.fst ∘ unpack) (pack f) (q : Filter S) :=
  stable_of_limit K D F q f (reference_limit K D F q h) hr hf

theorem witness_stable (h : Hierarchy ρ ν) (_hr : D.consistent ρ)
    (hw : D.consistent ν) (f : Face d → X → ShiftSpace k) (hf : ∀ i, Measurable (f i)) :
    Stable (extended ν) (originLaw (witness K D F q ν) : Measure (Cell (Face d) (Record X)))
      Prod.fst (fun s => pack f ∘ move K D F s) (Prod.fst ∘ unpack) (pack f) (q : Filter S) :=
  stable_of_limit K D F q f (witness_limit K D F q h) hw hf

end Szemeredi.Moments.Listing
