module
public import Szemeredi.GraphLook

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

/-! # Actual physical costs under the reference law -/

variable {f : Face d → Y → ShiftSpace k} (he : ∀ i, f (opposite i) = D.row i)

abbrev lead (d k : ℕ) (Y : Type) := film d k Y × Aux (Face d)
abbrev prior := ((R.live i₀).ρ : Measure (film d k Y)).prod (uniform (Face d))

def see (f : Face d → Y → ShiftSpace k) (r : Fin (d+1)) (s : D.Times Gamma) (z : lead d k Y) :=
  R.readRow i₀ r ((R.live i₀).name z.1 (opposite r),wrap f (presentMarks K a F s z) (opposite r))

include he in
theorem see_row (r : Fin d) (s : D.Times Gamma) (z : lead d k Y) :
    R.see i₀ F f r.succ s z = D.row r ((production D a).maps.act s (D.face r)
      (view 0 z.1.1 (D.face r))) := by
  unfold see
  rw [R.project i₀ he]
  rfl

include he in
theorem seen (r : Fin (d+1)) :
    (R.readRow i₀ r = (R.live i₀).read r ∘ Prod.fst) ∨
    (Continuous (R.readRow i₀ r) ∧ ∀ s,
      MeasurePreserving (R.see i₀ F f r s) (R.prior i₀) (μ : Measure _)) := by
  induction r using Fin.cases with
  | zero => exact Or.inl rfl
  | succ r =>
    refine Or.inr ⟨R.read_cont i₀ r,fun s => ?_⟩
    rw [funext (R.see_row i₀ F he r s)]
    exact (L.diagonal.row_mp r).comp (((production D a).maps.mp s (D.face r)).comp
      ((D.href _).comp (R.origin_mp i₀)))

include he in
theorem actual (r : Fin (d+1)) (A : Set (ShiftSpace k)) (hA : MeasurableSet A) :
    Tendsto (fun s : D.Times Gamma => (R.prior i₀).real {z | ¬ (R.see i₀ F f r s z ∈ A ↔
      (motion k (d+1) a 0).move r s.1 ((R.live i₀).row r z.1) ∈ A)})
      (S.q : Filter (D.Times Gamma)) (𝓝 0) := by
  induction r using Fin.cases with
  | zero =>
    have hz (s : D.Times Gamma) (z : lead d k Y) :
        R.see i₀ F f 0 s z = (motion k (d+1) a 0).move 0 s.1 ((R.live i₀).row 0 z.1) := by
      change (R.live i₀).read 0 ((R.live i₀).name z.1 (opposite 0)) =
        symShift (active k a 0 s.1) ((R.live i₀).row 0 z.1)
      rw [active_zero,shift_one]
      exact (R.live i₀).read_name 0 z.1
    simp only [hz,iff_self,not_true_eq_false,ofPred_false,measureReal_empty]
    exact tendsto_const_nhds
  | succ r =>
    apply ((Presentation.admissible_iff.mp S.ok).2.1 r A hA).congr'
    refine Eventually.of_forall fun s => ?_
    have h := (D.href (D.face r)).comp (R.origin_mp i₀)
    have ht := h.measureReal_preimage ((production D a).bad_meas r hA s).nullMeasurableSet
    simp only [R.see_row i₀ F he,R.row_succ i₀]
    exact ht.symm

end Entry
end Suffix
end Szemeredi.Graph
