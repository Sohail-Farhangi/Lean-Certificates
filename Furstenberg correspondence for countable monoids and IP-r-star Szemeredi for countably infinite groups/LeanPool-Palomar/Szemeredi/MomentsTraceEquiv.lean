module

public import Szemeredi.MomentsTraceRecovery

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace
namespace Szemeredi.Moments.Trace
open Szemeredi.Graph (Generator Joining)

variable {Ω Ω' X Y : Type*} {L : MeasurableSpace Ω}
  [mo : MeasurableSpace Ω] [mo' : MeasurableSpace Ω']
  [mx : MeasurableSpace X] [my : MeasurableSpace Y]
  {μ : Measure Ω} {π : Measure Ω'} {ρ : Measure X}
  {W V : Ω → X} {U : Ω' → X} {A : Ω' → Y} {B : Ω → Y} {C : Set (Set Y)}


/-! ## Exterior equivariance from the punctured law

We only need invariance of the old grids. There is no hypothesis on how
an exterior transformation acts on the witness graph output V. -/

variable {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
  {D d : X → Z} {r : Y → Z}

omit mx in
theorem equivariant_old {b : Ω → Z} (ha : Measurable A) (hb : Measurable B)
    (he : μ.map B = π.map A)
    (hr : Measurable r) (hr₀ : D ∘ U =ᵐ[π] r ∘ A)
    (hd₀ : b =ᵐ[μ] r ∘ B)
    {σ : Z → Z} {β : Y → Y} {g : Ω → Ω} {k : Ω' → Ω'}
    (hs : Measurable σ) (hp : Measurable β)
    (hg : MeasurePreserving g μ μ) (hk : MeasurePreserving k π π)
    (hA : A ∘ k =ᵐ[π] β ∘ A) (hB : B ∘ g =ᵐ[μ] β ∘ B)
    (hX : (D ∘ U) ∘ k =ᵐ[π] σ ∘ D ∘ U) :
    b ∘ g =ᵐ[μ] σ ∘ b := by
  have hm : MeasurableSet {y | r (β y) = σ (r y)} :=
    measurableSet_eq_fun (hr.comp hp) (hs.comp hr)
  have h₁ : ∀ᵐ t ∂π, r (β (A t)) = σ (r (A t)) := by
    filter_upwards [hr₀, hk.quasiMeasurePreserving.ae_eq_comp hr₀, hA, hX]
      with t ht hk₀ htA htX
    exact ((congrArg r htA.symm).trans hk₀.symm).trans (htX.trans (congrArg σ ht))
  have h₂ : ∀ᵐ t ∂μ, r (β (B t)) = σ (r (B t)) :=
    (ae_map_iff hb.aemeasurable hm).mp (he.symm ▸ (ae_map_iff ha.aemeasurable hm).mpr h₁)
  filter_upwards [hd₀, hg.quasiMeasurePreserving.ae_eq_comp hd₀, hB, h₂]
    with t ht hg₀ htB ht₂
  exact (hg₀.trans (congrArg r htB)).trans (ht₂.trans (congrArg σ ht.symm))

/-- Simultaneous equivariance under a countable family of exterior maps.
We express it directly in the witness law on the origin cell. -/
theorem equivariant {τ : Measure X} {G : Type*} [Countable G]
    (hw : MeasurePreserving W μ τ) (ha : Measurable A) (hb : Measurable B)
    (he : μ.map B = π.map A)
    (hr : Measurable r) (hr₀ : D ∘ U =ᵐ[π] r ∘ A)
    (hd : Measurable d) (hd₀ : d ∘ W =ᵐ[μ] r ∘ B)
    {σ : G → Z → Z} {β : G → Y → Y} {R : G → X → X}
    {g : G → Ω → Ω} {k : G → Ω' → Ω'}
    (hs : ∀ a, Measurable (σ a)) (hp : ∀ a, Measurable (β a))
    (hR : ∀ a, Measurable (R a))
    (hg : ∀ a, MeasurePreserving (g a) μ μ) (hk : ∀ a, MeasurePreserving (k a) π π)
    (hA : ∀ a, A ∘ k a =ᵐ[π] β a ∘ A) (hB : ∀ a, B ∘ g a =ᵐ[μ] β a ∘ B)
    (hW : ∀ a, W ∘ g a =ᵐ[μ] R a ∘ W)
    (hX : ∀ a, (D ∘ U) ∘ k a =ᵐ[π] σ a ∘ D ∘ U) :
    ∀ᵐ w ∂τ, ∀ a, d (R a w) = σ a (d w) := by
  apply ae_all_iff.mpr
  intro a
  have hi := equivariant_old ha hb he hr hr₀ hd₀
    (hs a) (hp a) (hg a) (hk a) (hA a) (hB a) (hX a)
  have hm : MeasurableSet {w | d (R a w) = σ a (d w)} :=
    measurableSet_eq_fun (hd.comp (hR a)) ((hs a).comp hd)
  rw [← hw.map_eq]
  refine (ae_map_iff hw.measurable.aemeasurable hm).mpr ?_
  filter_upwards [hW a, hi] with t ht ht'
  exact (congrArg d ht.symm).trans ht'

end Szemeredi.Moments.Trace
