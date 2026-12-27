module
public import Szemeredi.GraphClosed
public import Szemeredi.GraphGenerator

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Weak convergence of joint laws tested by clopen rectangles -/

namespace Bits
variable {X Y I J : Type} [TopologicalSpace X] [MeasurableSpace X]
    [SecondCountableTopology X] [BorelSpace X] [MetrizableSpace X] [CompactSpace X]
    [TotallyDisconnectedSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y]
    [SecondCountableTopology Y] [BorelSpace Y] [MetrizableSpace Y] [CompactSpace Y]
    [TotallyDisconnectedSpace Y]

def windows (X : Type) [TopologicalSpace X] := {A : Set X | IsClopen A}

theorem basis : Generator (windows X) := by
  refine ⟨?_,fun _ ha _ hb _ => IsClopen.inter ha hb,isClopen_univ⟩
  exact BorelSpace.measurable_eq.trans isTopologicalBasis_isClopen.borel_eq_generateFrom

theorem rect : Generator (Set.image2 (· ×ˢ ·) (windows X) (windows Y)) := by
  have h := basis (X := X)
  have g := basis (X := Y)
  refine ⟨?_,h.pi.prod g.pi,⟨univ,h.univ_mem,univ,g.univ_mem,by simp⟩⟩
  exact (generateFrom_eq_prod h.generate.symm g.generate.symm
    ⟨fun _ => univ,fun _ => h.univ_mem,by ext; simp⟩
    ⟨fun _ => univ,fun _ => g.univ_mem,by ext; simp⟩).symm

omit [SecondCountableTopology X] [TotallyDisconnectedSpace X] in
theorem sufficient {C : Set (Set X)} (h : Generator C) (hc : ∀ A ∈ C, IsClopen A)
    {q : Ultrafilter I} {μ : I → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (he : ∀ A ∈ C, Tendsto (fun s => (μ s : Measure X).real A) (q : Filter I)
      (𝓝 ((ν : Measure X).real A))) : Tendsto μ (q : Filter I) (𝓝 ν) := by
  have ht := limit_tendsto q μ
  have hν : limit q μ = ν := by
    apply ProbabilityMeasure.toMeasure_injective
    refine ext_of_generate_finite C h.generate h.pi ?_ (by simp)
    intro A ha
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    exact tendsto_nhds_unique (clopen_tendsto ht (hc A ha)) (he A ha)
  exact hν ▸ ht

theorem pair {q : Ultrafilter I} {μ : I → ProbabilityMeasure (X × Y)}
    {ν : ProbabilityMeasure (X × Y)}
    (he : ∀ A : Set X, IsClopen A → ∀ B : Set Y, IsClopen B →
      Tendsto (fun s => (μ s : Measure (X × Y)).real (A ×ˢ B)) (q : Filter I)
        (𝓝 ((ν : Measure (X × Y)).real (A ×ˢ B)))) :
    Tendsto μ (q : Filter I) (𝓝 ν) := by
  refine sufficient rect ?_ ?_
  · rintro _ ⟨A,ha,B,hb,rfl⟩
    exact IsClopen.prod ha hb
  · rintro _ ⟨A,ha,B,hb,rfl⟩
    exact he A ha B hb

theorem generate [Countable J] (j : J) (law : Bool → I → ProbabilityMeasure (Cell J X)) :
    (inferInstance : MeasurableSpace X) = MeasurableSpace.generateFrom
      (observed (fun z => z j) law) := by
  refine le_antisymm (basis.generate.le.trans (MeasurableSpace.generateFrom_mono ?_))
    (MeasurableSpace.generateFrom_le fun _ h => h.1)
  intro D hd
  exact ⟨basis.meas hd,fun _ => Test.clopen _ (IsClopen.preimage hd (continuous_apply j))⟩

end Bits
end Szemeredi.Graph
