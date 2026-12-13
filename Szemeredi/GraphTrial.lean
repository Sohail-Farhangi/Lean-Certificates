module
public import Szemeredi.GraphMerge

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

set_option synthInstance.maxSize 4096
namespace Suffix
open Bits

variable {k d a : ℕ} {Ω B I T : Type}
    [mo : MeasurableSpace Ω] [MeasurableSpace T]
    [MeasurableSpace B] [TopologicalSpace B] [BorelSpace B] [SecondCountableTopology B]
    [MetrizableSpace B] [CompactSpace B] [TotallyDisconnectedSpace B]
    {μ : ProbabilityMeasure (ShiftSpace k)}
    {P : Fields Ω μ d a} {τ : Measure T} [IsProbabilityMeasure τ]
    {q : Ultrafilter I} {time : I → Gamma}

/-! # What is needed of the limiting local sampling rule -/
abbrev Board (d k : ℕ) (B : Type) := Panel (Face d) (FaceCode k) B

def pairAt (j : Face d) (z : Board d k B) := (z.1 j,z.2 j)

structure Trial (P : Fields Ω μ d a) (q : Ultrafilter I) (time : I → Gamma)
    (B T : Type) [MeasurableSpace B] [TopologicalSpace B] [BorelSpace B] [SecondCountableTopology B]
    [MetrizableSpace B] [CompactSpace B] [TotallyDisconnectedSpace B]
    [MeasurableSpace T] (τ : Measure T) {U : Type} [MeasurableSpace U] (η : Measure U) [IsProbabilityMeasure η] where
  move : I → Ω × U → Cell (Face d) B
  local_move : ∀ s i, Measurable[(P.M i).prod inferInstance] (fun z => move s z i)
  target : Bool → ProbabilityMeasure (Board d k B)
  converge : ∀ l, Tendsto (fun s => (independent η (P.side l)).map (fun z => (P.name z.1,move s z)))
    (q : Filter I) (𝓝 (target l))
  output : Face d → (FaceCode k × B) × T → FaceCode k
  measurable : ∀ j, Measurable (output j)
  sample : ∀ l, MeasurePreserving
    (fun z : Board d k B × T => fun j => output j (pairAt j z.1,z.2))
    ((target l : Measure _).prod τ) (P.diagram.ref : Measure _)
  read : Fin d → FaceCode k × B → ShiftSpace k
  read_meas : ∀ r, Measurable (read r)
  fixed : ∀ r, (read r = P.read r ∘ Prod.fst) ∨
    (Continuous (read r) ∧ ∀ s, MeasurePreserving (fun z => read r (P.name z.1 (opposite r),
      move s z (opposite r))) ((P.ρ : Measure Ω).prod η) (μ : Measure _))
  actual : ∀ r A, MeasurableSet A →
    Tendsto (fun s => ((P.ρ : Measure Ω).prod η).real
      {z | ¬ (read r (P.name z.1 (opposite r),move s z (opposite r)) ∈ A ↔
        (motion k d a 0).move r (time s) (P.row r z.1) ∈ A)}) (q : Filter I) (𝓝 0)
  physical : ∀ r, ∀ᵐ z ∂((target false : Measure (Board d k B)).prod τ),
    read r (pairAt (opposite r) z.1) = P.read r (output (opposite r) (pairAt (opposite r) z.1,z.2))

end Suffix
end Szemeredi.Graph
