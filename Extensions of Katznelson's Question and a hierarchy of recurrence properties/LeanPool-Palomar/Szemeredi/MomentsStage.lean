module

public import Szemeredi.MomentsTransfer
public import Mathlib.Order.Minimal

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward Set TopologicalSpace
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments.Grid
open Szemeredi.Graph (Cell FaceAction box)


attribute [local instance] Ultrafilter.mul

variable {Ω Ω' : Type*} [mo : MeasurableSpace Ω] [mo' : MeasurableSpace Ω']
  {μ : Measure Ω} {π : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure π]

/-! ## Finite elimination on a pair of graphs

Each step is specified locally on the remaining coordinates. In particular
the order, the index set of the remaining nodes, the auxiliary randomness,
and the proper restricted cell observations can change with the step.
The first graph is the reference. The second can be the same reference
graph or the witness graph. All auxiliary spaces can be codes in Type 0.
-/

/-- A local presentation for one maximal-node elimination. No agreement
between inputs and outputs is included in the data. -/
inductive Stage (π : Measure Ω') (μ : Measure Ω) (A₀ B₀ : Ω' → ℝ)
    (A B C D : Ω → ℝ) : Prop where
  | present
    {J X S W P T Λ I N : Type} {Z : I → Type}
    {m : MeasurableSpace X} [mx : MeasurableSpace X]
    [Fintype J] [Semigroup S] [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [SecondCountableTopology X] [BorelSpace X]
    [MeasurableSpace W] [MeasurableSpace P] [MeasurableSpace T] [MeasurableSpace Λ]
    [Fintype I] [Fintype N]
    [∀ i, TopologicalSpace (Z i)] [∀ i, SecondCountableTopology (Z i)]
    [∀ i, MeasurableSpace (Z i)] [∀ i, BorelSpace (Z i)]
    {E : FaceAction S J X} {ν₀ ν : ProbabilityMeasure (Cell J X)}
    {q : Ultrafilter S} {z₀ : Ω' → Pair J X} {z : Ω → Pair J X} {j : J}
    {r : Ω → X} {u₀ v₀ : Ω' → W} {u v : Ω → W} {F : W × X → ℝ}
    {ρ ω : Measure Λ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ω]
    {ι ι' : Λ → Ω'} {parent : X → P} {sample : P × T → X}
    {τ : Measure T} [IsProbabilityMeasure τ] {b : ℝ}
    (hd₀ : E.consistent ν₀)
    (hz₀ : MeasurePreserving z₀ π (Szemeredi.Graph.limit q (E.motion.graph ν₀) : Measure _))
    (hd : E.consistent ν)
    (hz : MeasurePreserving z μ (Szemeredi.Graph.limit q (E.motion.graph ν) : Measure _))
    (hm : m ≤ mx) (hq : q * q = q) (hb : Stable (fun s => E.mp s j) q hm)
    (hrel₀ : Seeds.RelativeTo π (mx.comap (oldAt z₀ j)) (oldOthers z₀ j)
      (m.comap (oldAt z₀ j)))
    (hrel : Seeds.RelativeTo μ (mx.comap (oldAt z j)) (oldOthers z j)
      (m.comap (oldAt z j)))
    (ho : m.comap (oldAt z j) ≤ oldOthers z j)
    (hn : m.comap (newAt z j) ≤ bothOthers z j)
    (hr : MeasurePreserving r μ (E.marg j : Measure X))
    (hdraw : ∀ a : H (E.marg j : Measure X),
      Q (sup_le (both_le (j := j) hz.measurable) (new_mp hd hz j).measurable.comap_le)
        (pull hr a) = pull (new_mp hd hz j) (Q (factor_le (fun s => E.mp s j) q hm) a))
    (hpar : Measurable[m] parent) (hs : Measurable sample)
    (hk : Sampler (m := m) (E.marg j : Measure X) τ parent sample)
    (hu₀ : Measurable[oldOthers z₀ j] u₀)
    (hv₀ : Measurable[MeasurableSpace.comap (Prod.snd ∘ z₀) inferInstance] v₀)
    (hu : Measurable[oldOthers z j] u) (hv : Measurable[bothOthers z j] v)
    (hF : Measurable F) (hB : ∀ a, ‖F a‖ ≤ b)
    (hi : MeasurePreserving ι ρ π) (hi' : MeasurePreserving ι' ρ π)
    (hY : oldOthers z₀ j ≤ agreement ρ ι ι')
    (hC : (factor (fun s => E.mp s j) q hm).comap (oldAt z₀ j) ≤ agreement ρ ι ι')
    (hpair : LocalPair ρ ω Z N
      (fun t => F (u₀ (ι t), oldAt z₀ j (ι t)))
      (fun t => F (u₀ (ι' t), oldAt z₀ j (ι' t)))
      (fun t => F (v t, newAt z j t)) (fun t => F (v t, r t)) μ)
    (hA₀ : A₀ =ᵐ[π] fun t => F (u₀ t, oldAt z₀ j t))
    (hB₀ : B₀ =ᵐ[π] fun t => F (v₀ t, newAt z₀ j t))
    (ha : A =ᵐ[μ] fun t => F (u t, oldAt z j t))
    (hb' : B =ᵐ[μ] fun t => F (v t, newAt z j t))
    (hc : C =ᵐ[μ] sampledMean τ u (parent ∘ oldAt z j) sample F)
    (hd' : D =ᵐ[μ] sampledMean τ v (parent ∘ newAt z j) sample F) :
    Stage π μ A₀ B₀ A B C D

set_option maxHeartbeats 1000000 in
theorem Stage.run {A₀ B₀ : Ω' → ℝ} {A B C D : Ω → ℝ} (h : Stage π μ A₀ B₀ A B C D)
    (h₀ : A₀ =ᵐ[π] B₀) (h₁ : A =ᵐ[μ] B) : C =ᵐ[μ] D := by
  cases h with
  | present hd₀ hz₀ hd hz hm hq hb hrel₀ hrel ho hn hr hdraw hpar hs hk hu₀ hv₀ hu hv hF hB
      hi hi' hY hC hpair hA₀ hB₀ ha hb' hc hd' =>
    have ht := transfer_from_reference hd₀ hz₀ hm hrel₀ hu₀ hv₀ hF hB
      (hA₀.symm.trans (h₀.trans hB₀)) hi hi' hY hC hpair
    exact hc.trans ((erase_node hd hz hm hq hb hrel ho hn hr hdraw hpar hs hk hu hv hF hB
      (ha.symm.trans (h₁.trans hb')) ht).trans hd'.symm)

end Szemeredi.Moments.Grid
