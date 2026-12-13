module
public import Szemeredi.GraphTrialEnd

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


/-! # A sampling rule written on the original fields -/

def exposeBoard (P : Fields Ω μ d a) (box : M → Cell (Face d) B) (z : Ω × M) : Board d k B :=
  (P.name z.1,box z.2)

def window (P : Fields Ω μ d a) (box : M → Cell (Face d) B) (j : Face d) (z : (Ω × M) × T) :=
  (pairAt j (exposeBoard P box z.1),z.2)

structure Rule (P : Fields Ω μ d a) (q : Ultrafilter I) (time : I → Gamma)
    (B M : Type) [MeasurableSpace B] [TopologicalSpace B] [BorelSpace B] [SecondCountableTopology B]
    [MetrizableSpace B] [CompactSpace B] [TotallyDisconnectedSpace B] [MeasurableSpace M]
    {T U : Type} [MeasurableSpace T] [MeasurableSpace U] (τ : Measure T) (η : Measure U)
    [IsProbabilityMeasure η] where
  box : M → Cell (Face d) B
  box_meas : Measurable box
  move : I → Ω × U → M
  local_move : ∀ s i, Measurable[(P.M i).prod inferInstance] (fun z => box (move s z) i)
  law : Bool → ProbabilityMeasure (Ω × M)
  converge : ∀ l, Tendsto (fun s => (independent η (P.side l)).map
    (fun z => exposeBoard P box (z.1,move s z))) (q : Filter I)
      (𝓝 ((law l).map (exposeBoard P box)))
  run : (Ω × M) × T → Ω
  sample : ∀ l, MeasurePreserving run ((law l : Measure _).prod τ) (P.ρ : Measure _)
  locality : ∀ j, ∃ f : (Ω × M) × T → Ω,
    Measurable[MeasurableSpace.comap (window (T := T) P box j) inferInstance,P.M j] f ∧
      ∀ l, ∀ᵐ z ∂((law l : Measure _).prod τ), P.name (f z) j = P.name (run z) j
  read : Fin d → FaceCode k × B → ShiftSpace k
  read_meas : ∀ r, Measurable (read r)
  fixed : ∀ r, (read r = P.read r ∘ Prod.fst) ∨
    (Continuous (read r) ∧ ∀ s, MeasurePreserving (fun z => read r (P.name z.1 (opposite r),
      box (move s z) (opposite r))) ((P.ρ : Measure Ω).prod η) (μ : Measure _))
  actual : ∀ r A, MeasurableSet A →
    Tendsto (fun s => ((P.ρ : Measure Ω).prod η).real
      {z | ¬ (read r (P.name z.1 (opposite r),box (move s z) (opposite r)) ∈ A ↔
        (motion k d a 0).move r (time s) (P.row r z.1) ∈ A)}) (q : Filter I) (𝓝 0)
  physical : ∀ r, ∀ᵐ z ∂((law false : Measure _).prod τ),
    read r (window P box (opposite r) z).1 = P.row r (run z)

end Suffix
end Szemeredi.Graph
