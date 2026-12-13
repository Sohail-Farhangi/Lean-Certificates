module

public import Szemeredi.MomentsReplicaAux

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace TopologicalSpace
namespace Szemeredi.Moments.Grid
open Szemeredi.Graph (Cell Face FaceAction coordinate field Hierarchy Motion field_le)
open Szemeredi.Seeds (RelativeTo localField le_localField observed observed_pi)
open Szemeredi.Seeds.Grid (Node support cell address origin support_cell cell_address cell_of_le)

variable {d : ℕ} {X S : Type} [mx : MeasurableSpace X] [Semigroup S]
  {ρ ν : ProbabilityMeasure (Cell (Face d) X)} {α β : ProbabilityMeasure (Cell (Node d) X)}
  {D : FaceAction S (Face d) X} {q : Ultrafilter S}
  {Z : Type} [mz : MeasurableSpace Z] {L : Cell (Face d) X → Z}
open Szemeredi.Graph (cylinders cylinders_gen)

attribute [local instance] Ultrafilter.mul
variable [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X]
variable (H : GridLaw ρ ν α β) (hr : D.consistent ρ) (hw : D.consistent ν)
  (ht : D.motion.Sends ρ ρ q) (hs : D.motion.Sends ν ρ q)
variable [StandardBorelSpace X] [Nonempty X]


/-! ## Origin and punctured-array kernels for actual hierarchical laws -/

set_option maxHeartbeats 1600000 in
theorem GridLaw.moment (h : Hierarchy ρ ν) (hi : q * q = q)
    (hl : Measurable[((D.proper hr).join ht).factor] L)
    (ha : Measurable (punctured L)) {T : Set (Off d → Z)} (he : T ∈ cylinders (Off d) Z) :
    Trace.Moment ((view_meas 0).comp measurable_fst) (H.output hw hs) (H.reference 0)
      ha (ha.comp measurable_fst) (cylinders_gen.meas he) := by
  classical
  let E := punctured L ⁻¹' T
  let P := E.indicator (1 : Cell (Node d) X → ℝ)
  have hT := (cylinders_gen.meas he).preimage ha
  have hm : Measurable P := measurable_const.indicator hT
  have hp : Integrable P (β : Measure (Cell (Node d) X)) :=
    (integrable_const (1 : ℝ)).indicator hT
  obtain ⟨I,A,hA,e⟩ := he
  let s : I → Fin d → ℕ := fun i => i.val.val
  let g (i : I) := (L ⁻¹' A i).indicator (1 : Cell (Face d) X → ℝ)
  have hg (i : I) : Measurable[((D.proper hr).join ht).factor] (g i) := by
    let _ : MeasurableSpace (Cell (Face d) X) := ((D.proper hr).join ht).factor
    exact measurable_const.indicator (hl (hA i))
  have hb (i : I) (x : Cell (Face d) X) : ‖g i x‖ ≤ 1 := by
    by_cases he : x ∈ L ⁻¹' A i <;> simp [g,he]
  have he : P = fun x => ∏ i, g i (view (s i) x) := by
    funext x
    have hx : x ∈ E ↔ ∀ i : I, view (s i) x ∈ L ⁻¹' A i := by
      unfold E
      rw [e]
      rfl
    by_cases hu : x ∈ E
    · rw [show P x = 1 from indicator_of_mem hu _]
      exact (Finset.prod_eq_one (fun i _ => indicator_of_mem (hx.mp hu i) _)).symm
    · rw [show P x = 0 from indicator_of_notMem hu _]
      obtain ⟨i,hi'⟩ := not_forall.mp (hx.not.mp hu)
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi' _)).symm
  obtain ⟨f,_,hf,_,sw,ca,cb⟩ := H.common hr ht h hw hs hi s (fun i => i.val.prop) hg hb he
  refine Trace.moment_of_functions _ _ _ _ _ _ hf ca ?_ sw
  have hμ := inputs_mp (D := replicate D) (q := q) (ρ := β)
  have hz := Szemeredi.Graph.pull_ce hμ (view_meas (X := X) (0 : Fin d → ℕ)).comap_le hp hm
  rw [MeasurableSpace.comap_comp] at hz
  refine EventuallyEq.trans ?_ (hz.trans (hμ.quasiMeasurePreserving.ae_eq_comp cb))
  refine condExp_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases h' : z.1 ∈ E
  · exact (indicator_of_mem (show z ∈ (punctured L ∘ Prod.fst) ⁻¹' T from h') _).trans
      (indicator_of_mem h' (1 : Cell (Node d) X → ℝ)).symm
  exact (indicator_of_notMem (show z ∉ (punctured L ∘ Prod.fst) ⁻¹' T from h') _).trans
    (indicator_of_notMem h' (1 : Cell (Node d) X → ℝ)).symm


variable [StandardBorelSpace Z] [Nonempty Z]

set_option maxHeartbeats 1600000 in
/-- The stationary trace at the origin and both conditional entrance laws.
The assumptions involve only the two initial laws, their replicated
coupling, the idempotent limits, and a generator of the stationary factor. -/
theorem GridLaw.trace
    {ρ ν : ProbabilityMeasure (Cell (Face (d+1)) X)}
    {α β : ProbabilityMeasure (Cell (Node (d+1)) X)}
    {D : FaceAction S (Face (d+1)) X} {L : Cell (Face (d+1)) X → Z}
    (H : GridLaw ρ ν α β) (h : Hierarchy ρ ν)
    (hr : D.consistent ρ) (hw : D.consistent ν)
    (ht : D.motion.Sends ρ ρ q) (hs : D.motion.Sends ν ρ q) (hi : q * q = q)
    (hL : Measurable[((D.proper hr).join ht).factor] L)
    (hl : Measurable[mz.comap L] ((D.proper hr).join ht).label) :
    ∃ ℓ, Trace.Conclusion (measureGraph (replicate D) q β) (α : Measure (Cell (Node (d+1)) X))
      ν ρ (view 0 ∘ Prod.fst) (view 0 ∘ Prod.snd) (view 0)
      (punctured L ∘ Prod.fst) (punctured L) L ℓ := by
  have hm := hL.mono ((D.proper hr).join ht).factor_le le_rfl
  have ha := punctured_meas hm
  exact Trace.graph_trace (D.proper hw) (D.proper hr) hs ht hi (H.joint D q)
    (H.reference 0) ha (ha.comp measurable_fst) cylinders_gen
    (fun _ he => H.auxiliary hr hw hs hm he)
    (fun _ he => H.moment hr hw ht hs h hi hL ha he) hL hl (H.determined L hm)

end Szemeredi.Moments.Grid
