module
public import Szemeredi.GraphSupply

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Adding an independent encoded mark to joint weak limits -/
namespace Bits
variable {X Y T I J : Type} [TopologicalSpace X] [MeasurableSpace X]
    [SecondCountableTopology X] [BorelSpace X] [MetrizableSpace X] [CompactSpace X]
    [TotallyDisconnectedSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [SecondCountableTopology Y] [BorelSpace Y] [MetrizableSpace Y] [CompactSpace Y]
    [TotallyDisconnectedSpace Y]
    [MeasurableSpace T] {τ : Measure T} [IsProbabilityMeasure τ]
    {q : Ultrafilter I} {μ : I → ProbabilityMeasure X} {ν : ProbabilityMeasure X}

def independent (τ : Measure T) [IsProbabilityMeasure τ] (ν : ProbabilityMeasure X) :
    ProbabilityMeasure (X × T) := ⟨(ν : Measure X).prod τ,inferInstance⟩

theorem pair_independent (π : Measure Y) [IsProbabilityMeasure π]
    (h : Tendsto μ (q : Filter I) (𝓝 ν)) :
    Tendsto (fun s => independent π (μ s)) (q : Filter I) (𝓝 (independent π ν)) := by
  apply pair
  intro A hA B _
  have ht (v : ProbabilityMeasure X) :
      (independent π v : Measure (X × Y)).real (A ×ˢ B) = (v : Measure X).real A * π.real B := by
    simp [independent,Measure.real,Measure.prod_prod]
  simp only [ht]
  exact (clopen_tendsto h hA).mul_const _

variable [Countable J]

abbrev Panel (J X Y : Type) := Cell J X × Cell J Y
abbrev Tile (X Y : Type) := (X × Y) × Code

def pack (z : Panel J X Y × Code) : Cell J (Tile X Y) :=
  fun i => ((z.1.1 i,z.1.2 i),z.2)

omit [MeasurableSpace X] [MeasurableSpace Y] [SecondCountableTopology X]
    [SecondCountableTopology Y] [BorelSpace X] [BorelSpace Y] [MetrizableSpace X] [MetrizableSpace Y]
    [CompactSpace X] [CompactSpace Y] [TotallyDisconnectedSpace X] [TotallyDisconnectedSpace Y]
    [Countable J] in
theorem pack_cont : Continuous (pack (J := J) (X := X) (Y := Y)) := by unfold pack; fun_prop

variable [MeasurableSpace.CountablyGenerated T]

def random (τ : Measure T) [IsProbabilityMeasure τ] : ProbabilityMeasure Code :=
  ⟨τ.map encode,(Measure.isProbabilityMeasure_map_iff encode_meas.aemeasurable).mpr inferInstance⟩

def add (τ : Measure T) [IsProbabilityMeasure τ] (π : ProbabilityMeasure (Panel J X Y)) :
    ProbabilityMeasure (Cell J (Tile X Y)) :=
  (independent (random τ : Measure Code) π).map pack

theorem add_tend (τ : Measure T) [IsProbabilityMeasure τ]
    {π : I → ProbabilityMeasure (Panel J X Y)} {η : ProbabilityMeasure (Panel J X Y)}
    (h : Tendsto π (q : Filter I) (𝓝 η)) :
    Tendsto (fun i => add τ (π i)) (q : Filter I) (𝓝 (add τ η)) :=
  (ProbabilityMeasure.continuous_map pack_cont).continuousAt.tendsto.comp
    (pair_independent (random τ : Measure Code) h)

variable {Ω : Type} [MeasurableSpace Ω] {σ : Measure Ω} [IsProbabilityMeasure σ]
    {π : ProbabilityMeasure (Panel J X Y)} {a : Ω → Panel J X Y}

def tile (a : Ω → Panel J X Y) (z : Ω × T) : Cell J (Tile X Y) :=
  pack (a z.1,encode z.2)

omit [MetrizableSpace X] [MetrizableSpace Y] [TotallyDisconnectedSpace X]
    [TotallyDisconnectedSpace Y] [CompactSpace X] [CompactSpace Y] in
theorem tile_mp (ha : MeasurePreserving a σ (π : Measure _)) :
    MeasurePreserving (tile a) (σ.prod τ) (add τ π : Measure _) := by
  have h := ha.prod (show MeasurePreserving encode τ (random τ : Measure Code)
    from ⟨encode_meas,rfl⟩)
  have he : MeasurePreserving (pack (J := J) (X := X) (Y := Y))
      ((π : Measure (Panel J X Y)).prod (random τ : Measure Code))
      (add τ π : Measure (Cell J (Tile X Y))) := ⟨pack_cont.measurable,rfl⟩
  exact he.comp h

end Bits
end Szemeredi.Graph
