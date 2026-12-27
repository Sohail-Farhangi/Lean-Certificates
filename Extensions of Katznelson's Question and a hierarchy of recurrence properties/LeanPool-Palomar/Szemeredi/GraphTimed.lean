module
public import Szemeredi.GraphRaw
public import Szemeredi.ArrayGridLaw

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

set_option synthInstance.maxSize 4096
namespace Suffix
open Bits

variable {k d a : ℕ} {Ω B I T U : Type} [MeasurableSpace U] [StandardBorelSpace U] {η : Measure U} [IsProbabilityMeasure η]
    [mo : MeasurableSpace Ω] [MeasurableSpace T]
    [MeasurableSpace B] [TopologicalSpace B] [BorelSpace B] [SecondCountableTopology B]
    [MetrizableSpace B] [CompactSpace B] [TotallyDisconnectedSpace B] [Nonempty B] [StandardBorelSpace B]
    [StandardBorelSpace T] [Nonempty T]
    {μ : ProbabilityMeasure (ShiftSpace k)}
    {P : Fields Ω μ d a} {τ : Measure T} [IsProbabilityMeasure τ]
    {q : Ultrafilter I} {time : I → Gamma}

namespace Trial
variable (E : Trial P q time B T τ η) (K : Supply (η.prod τ))
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
/-! # Exact laws at each time and the spare independent seed -/

open Diagram

def join (z : Ω × (U × T) × unitInterval) : (Ω × U) × T × unitInterval :=
  ((z.1,z.2.1.1),(z.2.1.2,z.2.2))

theorem join_mp (ν : Measure Ω) [IsProbabilityMeasure ν] :
    MeasurePreserving join (ν.prod ((η.prod τ).prod unif)) ((ν.prod η).prod (τ.prod unif)) :=
  (measurePreserving_prodAssoc ν η (τ.prod unif)).symm.comp
    ((MeasurePreserving.id ν).prod (measurePreserving_prodAssoc η τ unif))

theorem enter_mp (ν : Measure Ω) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun z => (z.1,(K.use z.2).1.1)) (ν.prod unif) (ν.prod η) :=
  measurePreserving_fst.comp ((join_mp (τ := τ) ν).comp ((MeasurePreserving.id ν).prod K.use_mp))

theorem realized (l : Bool) (s : I) : MeasurePreserving (collect (E.mark K s))
    (P.enhanced.diagram.input l : Measure _) (E.law l s : Measure _) := by
  have hm : Measurable (collect (E.mark K s)) :=
    Measurable.of_eval fun j => (E.mark_meas K s j).comp (measurable_pi_apply _)
  apply Seeds.Grid.push_mp (P.mp_side l) hm
  have he : collect (E.mark K s) ∘ P.enhanced.name =
      tile (E.now s) ∘ join ∘ Prod.map id K.use :=
    funext fun z => funext fun j => E.mark_eval K s j z
  rw [he]
  exact (tile_mp (E.current_mp l s)).comp ((join_mp _).comp ((MeasurePreserving.id _).prod K.use_mp))

theorem spare (s : I) (j : Face d) :
    Spare (P.enhanced.diagram.marg j : Measure _) (E.mark K s j) := by
  have h := P.enhanced.coord_mp j
  have hu : Measurable[P.enhanced.M j] (fun z => K.spare z.2) :=
    (measurable_snd.comp K.mp.measurable).comp (Measurable.of_comap_le le_sup_right)
  obtain ⟨u,hum,hue⟩ := P.enhanced.factor j hu
  refine ⟨u,?_⟩
  have hz := (MeasurePreserving.id (P.ρ : Measure Ω)).prod K.use_mp
  have hf := E.raw_meas s j
  have h' : (P.enhanced.diagram.marg j : Measure _).map (E.mark K s j) =
      ((P.ρ : Measure Ω).prod ((η.prod τ).prod unif)).map (E.raw s j) := by
    rw [← h.map_eq,Measure.map_map (E.mark_meas K s j) h.measurable,← hz.map_eq,
      Measure.map_map hf hz.measurable]
    exact congrArg (fun f => Measure.map f ((P.ρ : Measure Ω).prod unif)) (funext (E.mark_eval K s j))
  rw [h']
  apply Seeds.Grid.push_mp h ((E.mark_meas K s j).prodMk hum)
  have he : (fun y => (E.mark K s j y,u y)) ∘ (fun z => P.enhanced.name z j) =
      fun z => (E.raw s j (z.1,K.use z.2),K.spare z.2) :=
    funext fun z => Prod.ext (E.mark_eval K s j z) (hue z)
  rw [he]
  exact K.spare_mp hf

end Trial
end Suffix
end Szemeredi.Graph
