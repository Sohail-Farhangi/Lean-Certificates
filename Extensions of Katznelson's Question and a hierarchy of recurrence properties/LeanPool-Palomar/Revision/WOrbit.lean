module
public import Revision.WSection
public import Revision.WRight

/-! A section of generic frames and transitivity modulo the stabilizer of the law. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Generic
open TopologicalSpace
variable {X K : Type} [TopologicalSpace X] [Group K] [TopologicalSpace K]
    {T : System X}

namespace Right
variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [MetrizableSpace X]
  (s : Right T K) {μ : ProbabilityMeasure X}
variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
  {π : X → Y} {ν : Measure Y}

def typical (T : System X) (μ : ProbabilityMeasure X) (x : X) :=
  Tendsto (T.orbitLaw (point x)) atTop (𝓝 μ)

omit [CompactSpace X] in
theorem connect {x y : X} (hx : typical T μ x) (hy : typical T μ y)
    (h : ∃ k, s.act k x = y) : ∃ k : s.stabilizer μ, s.act k x = y := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨⟨k,preserve T (s.continuous k) (s.commute k) hx hy⟩,rfl⟩

theorem transitive (h : T.ErgodicLaw μ) (hp : Continuous π)
    (hm : MeasurePreserving π (μ:Measure X) ν)
    (hs : ∀ x y, π x = π y → ∃ k, s.act k x = y) :
    ∃ b : Y → X, Measurable b ∧
      (∀ᵐ y ∂ν, typical T μ (b y) ∧ π (b y) = y) ∧
      ∀ᵐ x ∂(μ:Measure X), ∃ k : s.stabilizer μ, s.act k (b (π x)) = x := by
  obtain ⟨b,hb,he⟩ := choose_ae hp hm (empirical T h)
  refine ⟨b,hb,he,?_⟩
  filter_upwards [hm.quasiMeasurePreserving.ae he,empirical T h] with x hx hx'
  exact s.connect hx.1 hx' (hs _ _ hx.2)

end Right
end Generic

end Katznelson.Lifting
end
