module
public import Szemeredi.GraphPanel

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

namespace Suffix
open Bits

variable {k d a : ℕ} {Ω B I T : Type}
    [mo : MeasurableSpace Ω] [MeasurableSpace T]
    [MeasurableSpace B] [TopologicalSpace B] [BorelSpace B] [SecondCountableTopology B]
    [MetrizableSpace B] [CompactSpace B] [TotallyDisconnectedSpace B]
    {μ : ProbabilityMeasure (ShiftSpace k)}
    {P : Fields Ω μ d a} {τ : Measure T} [IsProbabilityMeasure τ]
    {q : Ultrafilter I} {time : I → Gamma}

/-! # Reading the static and randomized names at each face -/
namespace Fields
open MeasurableSpace

variable (P) (j : Face d)

theorem factor {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    {f : Ω → X} (hf : Measurable[P.M j] f) :
    ∃ g : FaceCode k → X, Measurable g ∧ ∀ x, g (P.name x j) = f x := by
  rw [← P.name_field] at hf
  obtain ⟨g,hg,he⟩ := hf.exists_eq_measurable_comp
  exact ⟨g,hg,fun x => (congrFun he x).symm⟩

abbrev enhanced := P.withSeeds unif

theorem merge_exists :
    ∃ f : FaceCode k × unitInterval → FaceCode k, Measurable f ∧
      ∀ z u, f (P.name z j,u) = P.enhanced.name (z,u) j := by
  have h : ((inferInstance : MeasurableSpace (FaceCode k × unitInterval)).comap
      (fun z : Ω × unitInterval => (P.name z.1 j,z.2))) = P.enhanced.M j := by
    change ((inferInstance : MeasurableSpace (FaceCode k)).prod inferInstance).comap _ =
      (P.M j).prod inferInstance
    rw [← P.name_field]
    simp only [MeasurableSpace.prod,MeasurableSpace.comap_sup,MeasurableSpace.comap_comp]
    rfl
  have hm := P.enhanced.name_local j
  rw [← h] at hm
  obtain ⟨f,hf,he⟩ := hm.exists_eq_measurable_comp
  exact ⟨f,hf,fun z u => (congrFun he (z,u)).symm⟩

def merge := (P.merge_exists j).choose

theorem merge_meas : Measurable (P.merge j) := (P.merge_exists j).choose_spec.1

theorem merge_name (z : Ω) (u : unitInterval) :
    P.merge j (P.name z j,u) = P.enhanced.name (z,u) j := (P.merge_exists j).choose_spec.2 z u

abbrev side (b : Bool) := if b then P.ω else P.ρ

theorem mp_side (l : Bool) : MeasurePreserving P.enhanced.name
    ((P.side l : Measure Ω).prod unif)
    (P.enhanced.diagram.input l : Measure (Cell (Face d) (FaceCode k))) := by
  cases l
  · exact P.enhanced.name_ref
  · exact P.enhanced.name_wit

abbrev codes (k d : ℕ) := Cell (Face d) (FaceCode k)

def stack (z : codes k d × unitInterval) : codes k d := fun i => P.merge i (z.1 i,z.2)

theorem stack_meas : Measurable P.stack := Measurable.of_eval fun i =>
  (P.merge_meas i).comp (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd)

theorem stack_name (z : Ω × unitInterval) : P.stack (P.name z.1,z.2) = P.enhanced.name z :=
  funext fun i => P.merge_name i _ _

theorem stack_mp : MeasurePreserving P.stack ((P.diagram.ref : Measure (codes k d)).prod unif)
    (P.enhanced.diagram.ref : Measure (codes k d)) := by
  have h := P.name_ref.prod (MeasurePreserving.id unif)
  refine ⟨P.stack_meas,?_⟩
  rw [← h.map_eq,Measure.map_map P.stack_meas h.measurable,
    show P.stack ∘ Prod.map P.name id = P.enhanced.name from funext P.stack_name]
  exact P.enhanced.name_ref.map_eq

theorem stack_read (i : Fin d) : ∀ᵐ z ∂((P.diagram.ref : Measure (codes k d)).prod unif),
    P.enhanced.read i (P.stack z (opposite i)) = P.read i (z.1 (opposite i)) := by
  have h := P.name_ref.prod (MeasurePreserving.id unif)
  rw [← h.map_eq]
  apply (ae_map_iff h.measurable.aemeasurable (measurableSet_eq_fun
    ((P.enhanced.read_meas i).comp ((measurable_pi_apply (opposite i)).comp P.stack_meas))
    ((P.read_meas i).comp ((measurable_pi_apply (opposite i)).comp measurable_fst)))).mpr
  refine Eventually.of_forall fun z => ?_
  change P.enhanced.read i (P.stack (P.name z.1,z.2) (opposite i)) = P.read i (P.name z.1 (opposite i))
  rw [P.stack_name,P.enhanced.read_name,P.read_name]
  rfl

end Fields
end Suffix
end Szemeredi.Graph
