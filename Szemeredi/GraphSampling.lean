module
public import Szemeredi.GraphTimed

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
/-! # Sampling the outgoing name and an independent replacement seed -/
open Diagram

abbrev draws (τ : Measure T) := τ.prod unif
abbrev space (d k : ℕ) (B T : Type) := Board d k B × T × unitInterval

def simulated (z : Board d k B × T) : Fields.codes k d :=
  fun i => E.output i (pairAt i z.1,z.2)

def renewed (z : space d k B T) := (E.simulated (z.1,z.2.1),z.2.2)

theorem renewed_mp (l : Bool) : MeasurePreserving E.renewed
    ((E.target l : Measure _).prod (draws τ)) ((P.diagram.ref : Measure _).prod unif) :=
  ((E.sample l).prod (MeasurePreserving.id unif)).comp (measurePreserving_prodAssoc _ _ _).symm

def decoder : Code → T × unitInterval := decode_exists.choose

theorem decoder_meas : Measurable (decoder (T := T)) := decode_exists.choose_spec.1

theorem decoder_encode (x : T × unitInterval) : decoder (encode x) = x :=
  decode_exists.choose_spec.2 _

def send (i : Face d) (z : Mark k B) : FaceCode k :=
  P.merge i (E.output i (z.1,(decoder z.2).1),(decoder (T := T) z.2).2)

theorem send_meas (i : Face d) : Measurable (E.send i) := by
  have h := decoder_meas (T := T)
  exact (P.merge_meas i).comp (((E.measurable i).comp
    (measurable_fst.prodMk ((measurable_fst.comp h).comp measurable_snd))).prodMk
      ((measurable_snd.comp h).comp measurable_snd))

def report (z : space d k B T) : Cell (Face d) (Mark k B) := tile id z

theorem report_mp (l : Bool) :
    MeasurePreserving (report (T := T) (d := d) (k := k) (B := B)) ((E.target l : Measure _).prod (draws τ))
      (E.result l : Measure _) :=
  tile_mp (π := E.target l) (MeasurePreserving.id (E.target l : Measure (Board d k B)))

theorem sent (z : space d k B T) : collect E.send (report z) = P.stack (E.renewed z) := by
  funext j
  change P.merge j (E.output j (pairAt j z.1,(decoder (encode z.2)).1),
    (decoder (T := T) (encode z.2)).2) = _
  rw [decoder_encode]
  rfl

theorem send_mp (l : Bool) : MeasurePreserving (collect E.send)
    (E.result l : Measure _) (P.enhanced.diagram.ref : Measure _) := by
  apply Seeds.Grid.push_mp (g := collect E.send) (E.report_mp l)
    (Measurable.of_eval fun i => (E.send_meas i).comp (measurable_pi_apply i))
  rw [show collect E.send ∘ report = P.stack ∘ E.renewed from funext E.sent]
  exact P.stack_mp.comp (E.renewed_mp l)

theorem read_limit (r : Fin d) :
    ∀ᵐ z ∂(E.result false : Measure (Cell (Face d) (Mark k B))), E.read r (z (opposite r)).1 =
      P.enhanced.read r (E.send (opposite r) (z (opposite r))) := by
  have hp := E.report_mp false
  rw [← hp.map_eq]
  have hm : Measurable (fun z : Cell (Face d) (Mark k B) => z (opposite r)) := measurable_pi_apply _
  apply (ae_map_iff hp.measurable.aemeasurable (measurableSet_eq_fun
    ((E.read_meas r).comp (measurable_fst.comp hm))
    ((P.enhanced.read_meas r).comp ((E.send_meas (opposite r)).comp hm)))).mpr
  have hr := (measurePreserving_prodAssoc (E.target false : Measure (Board d k B)) τ unif).symm
  have ht := (measurePreserving_fst.comp hr).quasiMeasurePreserving.ae (E.physical r)
  filter_upwards [ht,(E.renewed_mp false).quasiMeasurePreserving.ae (P.stack_read r)] with z hz he
  change E.read r (pairAt (opposite r) z.1) =
    P.enhanced.read r (collect E.send (report z) (opposite r))
  rw [E.sent]
  rw [he]
  exact hz

end Trial
end Suffix
end Szemeredi.Graph
