module

public import Szemeredi.MomentsReroll
public import Szemeredi.MomentsRefresh

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace
open TopologicalSpace
namespace Szemeredi.Moments.Grid

open Szemeredi.Graph (Cell FaceAction coordinate field Hierarchy)
open Szemeredi.Seeds (RelativeTo localField le_localField)

variable {Ω : Type*} [mo : MeasurableSpace Ω] {μ : Measure Ω}
  {J X : Type} [DecidableEq J] [Fintype J] [mx : MeasurableSpace X]
  {z : Ω → Pair J X} {j i : J}


open Szemeredi.Graph.Hierarchy (below below_meas)
open Sections (Local block)

variable [PartialOrder J] {p : X → Iio j → X}
  {S : Type} [Semigroup S] [TopologicalSpace X] [CompactSpace X]
  [MetrizableSpace X] [SecondCountableTopology X] [BorelSpace X]
  {D : FaceAction S J X} {ρ ν ω : ProbabilityMeasure (Cell J X)}
  {q : Ultrafilter S}
  (hd : D.consistent ρ)
  (hz : MeasurePreserving z μ (Szemeredi.Graph.limit q (D.motion.graph ρ) : Measure (Pair J X)))
  [IsProbabilityMeasure μ]


attribute [local instance] Ultrafilter.mul

variable {Ω' : Type*} [mo' : MeasurableSpace Ω'] {π : Measure Ω'} [IsProbabilityMeasure π]
  {w : Ω' → Pair J X} {T R I : Type*} [MeasurableSpace T] [MeasurableSpace R]
  [CountablyGenerated R] [Fintype I]
  {τ : Measure T} {θ : Measure R} [IsProbabilityMeasure τ] [IsProbabilityMeasure θ]
  {sample : (Iio j → X) × T → X} {K : I → Set J} {f : I → Cell J X × R → ℝ}


/-! ## A concrete moment step from actual hierarchical laws -/

include hd hz in
set_option maxHeartbeats 1800000 in
theorem active_step [StandardBorelSpace X]
    (hj : IsMax j) (hq : q * q = q) (hn : D.consistent ν)
    (hw : MeasurePreserving w π (Szemeredi.Graph.limit q (D.motion.graph ν) : Measure (Pair J X)))
    (hω : MeasurePreserving (Prod.snd ∘ w) π (ω : Measure (Cell J X)))
    (hh : Hierarchy ρ ω)
    (hl : ∀ i, IsLowerSet (K i))
    (he : ∀ i A, MeasurableSet[field X (K i)] A →
      (ω : Measure (Cell J X)) A = (ρ : Measure (Cell J X)) A)
    (hi : IndependentAt ν j)
    (hp : Measurable p) (hr₀ : Records ρ j p) (hr : Records ν j p) (hr' : Records ω j p)
    (hb : Stable (fun s => D.mp s j) q hp.comap_le)
    (hs : Measurable sample)
    (hk : Sampler (m := MeasurableSpace.comap p inferInstance)
      (D.marg j : Measure X) τ p sample)
    (hf : Local K f)
    (hstat : ∀ᵐ t ∂μ, block θ f (z t).1 = block θ f (z t).2)
    (hstat' : ∀ᵐ t ∂π, block θ f (w t).1 = block θ f (w t).2) :
    ∀ᵐ t ∂π, block (τ.prod θ) (refreshed j sample f) (w t).1 =
      block (τ.prod θ) (refreshed j sample f) (w t).2 := by
  let H := block θ f
  have hH := Sections.block_meas θ hf.meas
  have hB (x : Cell J X) : ‖H x‖ ≤ 1 := Sections.block_bound hf.2 x
  have : Nonempty X := nonempty_of_isProbabilityMeasure (D.marg j : Measure X)
  let b := Classical.choice (inferInstance : Nonempty X)
  obtain ⟨c, hc, r, hR, hC⟩ := sample_subfield (D.marg j : Measure X)
    (factor_le (fun s => D.mp s j) q hp.comap_le)
  have hc' := hc.mono (factor_le _ _ _) le_rfl
  have href := reference_roll hd hz hp (maximal_independent hh hj) hr₀ hc' hR hC hH hB hstat
  have ht := transfer_roll hh hl he hf hc' hR href
  have hu := (hω.prod (MeasurePreserving.id _)).quasiMeasurePreserving.ae ht
  let F := H ∘ plug j
  let u := mask j b ∘ Prod.fst ∘ w
  let v := mask j b ∘ Prod.snd ∘ w
  have h₁ : ∀ᵐ t ∂π, F (u t, oldAt w j t) = F (v t, newAt w j t) := by
    simpa only [F, u, v, H, oldAt, newAt, Function.comp_apply, plug_self] using hstat'
  have h₂ : ∀ᵐ a ∂π.prod (volume : Measure unitInterval),
      F (v a.1,newAt w j a.1) = F (v a.1,resample (newAt w j) c r a) := by
    filter_upwards [hu] with a ha
    simp only [F, v, newAt, Function.comp_apply, plug_mask, Function.update_eq_self]
    exact ha
  have hh' := (data hn hw j).eliminate_extended hp
    ((below_old w j).mono old_both le_rfl) (below_new w j)
    ((input_mp hw).quasiMeasurePreserving.ae hr)
    (hω.quasiMeasurePreserving.ae hr') (on_graph hn hw hp hi hr)
    hq (fun s t => funext fun a => D.comp s t j a) hb hs hk hc' hR hC
    ((mask_old j b).mono old_both le_rfl) (mask_both j b)
    (hH.comp (plug_meas j)) (fun _ => hB _) h₁ h₂
  filter_upwards [hh'] with t ha
  rw [block_refreshed b hs hf, block_refreshed b hs hf]
  exact ha

end Szemeredi.Moments.Grid
