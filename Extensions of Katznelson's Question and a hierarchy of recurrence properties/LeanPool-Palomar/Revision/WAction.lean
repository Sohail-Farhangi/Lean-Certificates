module
public import Revision.WTransport
public import Revision.WCocycle

/-! The transport maps of a free right action give a genuine compact cocycle. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

namespace Generic.Right
variable {X K : Type} [TopologicalSpace X] [Group K] [MetricSpace K]
    {T : System X} [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [MetrizableSpace X]
    (s : Right T K) {μ : ProbabilityMeasure X}
variable [CompactSpace K] [IsTopologicalGroup K]
theorem cocycle [MeasurableSpace (s.stabilizer μ)] [BorelSpace (s.stabilizer μ)]
    {Z : Process} {b : Z.Y → X} (hb : Measurable b)
    (ht : ∀ᵐ y ∂Z.μ, typical T μ (b y)) (h : T.InvariantLaw μ)
    (hr : ∀ j, ∀ᵐ y ∂Z.μ, ∃ k, s.act k (b (Z.R j y)) = T j (b y))
    (free : ∀ x, Injective fun k => s.act k x) :
    ∃ a : Reduction.Raw Z (s.stabilizer μ),
      ∀ j, ∀ᵐ y ∂Z.μ, s.act (a.c j y) (b (Z.R j y)) = T j (b y) := by
  choose c hm hc using fun j => s.transport (Z:=Z) hb ht h j (hr j)
  have ha (i j : ℤ) : ∀ᵐ z ∂Z.μ, c (i+j) z = c i (Z.R j z) * c j z := by
    filter_upwards [hc (i+j),hc j,(Z.mp j).quasiMeasurePreserving.ae (hc i)] with z h1 h2 h3
    apply Subtype.ext
    apply free (b (Z.R (i+j) z))
    dsimp only
    rw [h1,Subgroup.coe_mul,s.mul,Z.add,h3,s.commute,h2,T.add]
  obtain ⟨a,he⟩ := Reduction.strict_cocycle c hm ha
  refine ⟨a,fun j => ?_⟩
  filter_upwards [he j,hc j] with z h1 h2
  rwa [h1]

end Generic.Right

end Katznelson.Lifting
end
