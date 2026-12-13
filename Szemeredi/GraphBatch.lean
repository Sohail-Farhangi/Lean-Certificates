module
public import Szemeredi.GraphExperiment

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

namespace Diagram.Experiment

variable {G J Y R X Z I U : Type} [Semigroup G] [Fintype J]
  [MeasurableSpace Y] [MeasurableSpace X] [MeasurableSpace Z] [TopologicalSpace Z]
  [BorelSpace Z] [SecondCountableTopology Z] [MetrizableSpace Z]
  {D : Diagram J Y R X} {V : Motions G R X} {p : Ultrafilter G}
  (E : D.Experiment V p I Z) [Fintype U] (code : J → Y → U → Bool)

def samples (E : D.Experiment V p I Z) (code : J → Y → U → Bool)
    (z : Cell J Z) : J → U → Bool := collect code (collect E.sample z)

structure Batch where
  f : ℕ → J → Z → U → Bool
  meas : ∀ n j, Measurable (f n j)
  bits : ∀ l n j u, Test (E.law l) {z | f n j (z j) u = true}
  error : Tendsto (fun n => E.mix.real {z | collect (f n) z ≠ E.samples code z}) atTop (𝓝 0)

theorem approx (h : ∀ j, Measurable (code j)) : Nonempty (E.Batch code) := by
  have hi (a : J × U) := E.bit_sequence a.1 (v := fun x => code a.1 (E.sample a.1 x) a.2)
    ((measurable_pi_apply a.2).comp ((h a.1).comp (E.measurable a.1)))
  choose f hm ht he using hi
  refine ⟨⟨fun n j x u => f (j,u) n x, fun n j => measurable_pi_iff.mpr fun u => hm (j,u) n,
    fun l n j u => ht (j,u) l n,?_⟩⟩
  let W (n : ℕ) (a : J × U) := {z : Cell J Z |
    f a n (z a.1) ≠ code a.1 (E.sample a.1 (z a.1)) a.2}
  have hw : Tendsto (fun n => ∑ a, E.mix.real (W n a)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun a _ => he a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw
    (fun _ => measureReal_nonneg) ?_
  intro n
  refine (measureReal_mono ?_).trans (measureReal_iUnion_fintype_le (W n))
  intro z hz
  by_contra h'
  exact hz (funext fun j => funext fun u => not_not.mp fun h'' =>
    h' (mem_iUnion.mpr ⟨(j,u),h''⟩))

end Diagram.Experiment
end Szemeredi.Graph
