module
public import Szemeredi.GraphRule

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

set_option synthInstance.maxSize 4096
namespace Suffix
open Bits

variable {k d a : ℕ} {Ω B I T U M : Type} [MeasurableSpace U] [StandardBorelSpace U] {η : Measure U} [IsProbabilityMeasure η]
    [mo : MeasurableSpace Ω] [MeasurableSpace M] [MeasurableSpace T]
    [MeasurableSpace B] [TopologicalSpace B] [BorelSpace B] [SecondCountableTopology B]
    [MetrizableSpace B] [CompactSpace B] [TotallyDisconnectedSpace B] [Nonempty B] [StandardBorelSpace B]
    [StandardBorelSpace T] [Nonempty T]
    {μ : ProbabilityMeasure (ShiftSpace k)}
    {P : Fields Ω μ d a} {τ : Measure T} [IsProbabilityMeasure τ]
    {q : Ultrafilter I} {time : I → Gamma}


namespace Rule

variable (E : Rule P q time B M τ η)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-! # Factorizing a local rule into actual functions on the encoded data -/

def target (l : Bool) := (E.law l).map (exposeBoard P E.box)

def place (z : (Ω × M) × T) := (exposeBoard P E.box z.1,z.2)

theorem place_mp (l : Bool) : MeasurePreserving E.place ((E.law l : Measure _).prod τ)
    ((E.target l : Measure _).prod τ) := by
  have h : MeasurePreserving (exposeBoard P E.box) (E.law l : Measure _) (E.target l : Measure _) :=
    ⟨P.name_meas.prodMap E.box_meas,rfl⟩
  exact h.prod (MeasurePreserving.id τ)

theorem extract (j : Face d) :
    ∃ g : (FaceCode k × B) × T → FaceCode k, Measurable g ∧
      ∀ l, ∀ᵐ z ∂((E.law l : Measure _).prod τ), g (window P E.box j z) = P.name (E.run z) j := by
  obtain ⟨f,hf,he⟩ := E.locality j
  obtain ⟨g,hg,h⟩ := ((P.name_local j).comp hf).exists_eq_measurable_comp
  refine ⟨g,hg,fun l => ?_⟩
  filter_upwards [he l] with z hz
  exact (congrFun h z).symm.trans hz

def send (j : Face d) := (E.extract j).choose

theorem meas (j : Face d) : Measurable (E.send j) := (E.extract j).choose_spec.1

def deliver (z : Board d k B × T) := fun j => E.send j (pairAt j z.1,z.2)

theorem detail (j : Face d) :
    Measurable (fun z : Board d k B × T => (pairAt j z.1,z.2)) := by unfold pairAt; fun_prop

theorem deliver_mp (l : Bool) : MeasurePreserving E.deliver
    ((E.target l : Measure _).prod τ) (P.diagram.ref : Measure _) := by
  have hm : Measurable E.deliver := Measurable.of_eval fun j => (E.meas j).comp (detail j)
  apply Seeds.Grid.push_mp (E.place_mp l) hm
  refine ⟨hm.comp (E.place_mp l).measurable,?_⟩
  rw [← (P.name_ref.comp (E.sample l)).map_eq]
  exact Measure.map_congr ((ae_all_iff.mpr fun j => (E.extract j).choose_spec.2 l).mono
    fun _ hz => funext hz)

theorem picture (r : Fin d) :
    ∀ᵐ z ∂((E.target false : Measure (Board d k B)).prod τ),
    E.read r (pairAt (opposite r) z.1) =
      P.read r (E.send (opposite r) (pairAt (opposite r) z.1,z.2)) := by
  have h := E.place_mp false
  rw [← h.map_eq]
  have hm := detail (B := B) (k := k) (T := T) (opposite r)
  apply (ae_map_iff h.measurable.aemeasurable (measurableSet_eq_fun
    ((E.read_meas r).comp (measurable_fst.comp hm))
    ((P.read_meas r).comp ((E.meas (opposite r)).comp hm)))).mpr
  filter_upwards [E.physical r,(E.extract (opposite r)).choose_spec.2 false] with z hz he
  exact hz.trans ((P.read_name r (E.run z)).symm.trans (congrArg (P.read r) he.symm))

def trial : Trial P q time B T τ η where
  move s z := E.box (E.move s z)
  local_move := E.local_move
  target := E.target
  converge := E.converge
  output := E.send
  measurable := E.meas
  sample := E.deliver_mp
  read := E.read
  read_meas := E.read_meas
  fixed := E.fixed
  actual := E.actual
  physical := E.picture

end Rule
end Suffix
end Szemeredi.Graph
