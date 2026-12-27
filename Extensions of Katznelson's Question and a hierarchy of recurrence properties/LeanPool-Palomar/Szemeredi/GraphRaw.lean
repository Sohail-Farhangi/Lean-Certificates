module
public import Szemeredi.GraphTrial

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
/-! # Finite-time names on the enhanced diagram -/

abbrev Mark (k : ℕ) (B : Type) := Tile (FaceCode k) B

def now (s : I) (z : Ω × U) : Board d k B := (P.name z.1,E.move s z)

theorem now_meas (s : I) : Measurable (E.now s) :=
  (P.name_meas.comp measurable_fst).prodMk (Measurable.of_eval fun i =>
    (E.local_move s i).comp (((measurable_id.mono le_rfl (P.le i)).comp measurable_fst).prodMk measurable_snd))

def current (l : Bool) (s : I) := (independent η (P.side l)).map (E.now s)

theorem current_mp (l : Bool) (s : I) : MeasurePreserving (E.now s)
    ((P.side l : Measure Ω).prod η) (E.current l s : Measure _) := ⟨E.now_meas s,rfl⟩

def law (l : Bool) (s : I) := Bits.add (τ.prod unif) (E.current l s)
def result (l : Bool) := Bits.add (τ.prod unif) (E.target l)

theorem tends (l : Bool) : Tendsto (E.law l) (q : Filter I) (𝓝 (E.result l)) :=
  add_tend _ (E.converge l)

def raw (s : I) (j : Face d) (z : Ω × ((U × T) × unitInterval)) : Mark k B :=
  ((P.name z.1 j,E.move s (z.1,z.2.1.1) j),encode (z.2.1.2,z.2.2))

theorem raw_meas (s : I) (j : Face d) : Measurable (E.raw s j) := by
  have h := (E.now_meas s).comp (show Measurable
    (fun z : Ω × ((U × T) × unitInterval) => (z.1,z.2.1.1)) by fun_prop)
  exact (((measurable_pi_apply j).comp (measurable_fst.comp h)).prodMk
    ((measurable_pi_apply j).comp (measurable_snd.comp h))).prodMk
    (encode_meas.comp (show Measurable
      (fun z : Ω × ((U × T) × unitInterval) => (z.2.1.2,z.2.2)) by fun_prop))

theorem marking (s : I) (j : Face d) :
    ∃ f : FaceCode k → Mark k B, Measurable f ∧
      ∀ z : Ω × unitInterval, f (P.enhanced.name z j) = E.raw s j (z.1,K.use z.2) := by
  apply P.enhanced.factor
  change Measurable[(P.M j).prod inferInstance] _
  have ht : Measurable[(P.M j).prod inferInstance] (fun z : Ω × unitInterval => K.use z.2) :=
    K.use_mp.measurable.comp (Measurable.of_comap_le le_sup_right)
  have ho : Measurable[(P.M j).prod inferInstance, P.M j] (Prod.fst : Ω × unitInterval → Ω) :=
    Measurable.of_comap_le le_sup_left
  exact (((P.name_local j).comp ho).prodMk
    ((E.local_move s j).comp (ho.prodMk (measurable_fst.comp (measurable_fst.comp ht))))).prodMk
    (encode_meas.comp ((measurable_snd.comp (measurable_fst.comp ht)).prodMk (measurable_snd.comp ht)))

def mark (s : I) (j : Face d) := (E.marking K s j).choose

theorem mark_meas (s : I) (j : Face d) : Measurable (E.mark K s j) :=
  (E.marking K s j).choose_spec.1

theorem mark_eval (s : I) (j : Face d) (z : Ω × unitInterval) :
    E.mark K s j (P.enhanced.name z j) = E.raw s j (z.1,K.use z.2) :=
  (E.marking K s j).choose_spec.2 z

end Trial
end Suffix
end Szemeredi.Graph
