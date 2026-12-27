module

public import Szemeredi.MomentsFaceFresh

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


/-! ## Independent redraw over the recoverable factor

For almost every fixed value of the extra seed, replacing the coordinate
at j acts separately within each affected cell. This allows direct use of
local transfer on the original grid of seeds. -/

variable {T P : Type*} [MeasurableSpace T] [MeasurableSpace P]
  {τ : Measure T} [IsProbabilityMeasure τ] {c : X → P} {r : P × T → X}
  {H : Cell J X → ℝ}

def reroll (j : J) (c : X → P) (r : P × T → X) (x : Cell J X) (t : T) :=
  Function.update x j (r (c (x j), t))

omit [Fintype J] [PartialOrder J] [TopologicalSpace X] [CompactSpace X]
  [MetrizableSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem reroll_meas (j : J) (hc : Measurable c) (hr : Measurable r) :
    Measurable (fun a : Cell J X × T => reroll j c r a.1 a.2) := by
  refine Measurable.of_eval fun i => ?_
  by_cases e : i = j
  · subst i
    simp only [reroll, Function.update_self]
    exact hr.comp ((hc.comp ((measurable_pi_apply _).comp measurable_fst)).prodMk measurable_snd)
  · simp only [reroll, Function.update_of_ne e]
    exact (measurable_pi_apply _).comp measurable_fst

include hd hz in
theorem reference_roll (hp : Measurable p)
    (hi : IndependentAt ρ j) (hrec : Records ρ j p)
    (hc : Measurable c) (hr : Measurable r)
    (hk : Sampler (m := factor (fun s => D.mp s j) q hp.comap_le)
      (D.marg j : Measure X) τ c r)
    (hH : Measurable H) (hB : ∀ a, ‖H a‖ ≤ 1)
    (hstat : ∀ᵐ t ∂μ, H (z t).1 = H (z t).2) :
    ∀ᵐ t ∂τ, ∀ᵐ u ∂(ρ : Measure (Cell J X)), H u = H (reroll j c r u t) := by
  let b : X := Classical.choice (nonempty_of_isProbabilityMeasure (D.marg j : Measure X))
  let u := mask j b ∘ Prod.fst ∘ z
  let v := mask j b ∘ Prod.snd ∘ z
  let F := H ∘ plug j
  have hF := hH.comp (plug_meas j)
  have hf := on_graph hd hz hp hi hrec
  have h₁ : ∀ᵐ t ∂μ, F (u t, oldAt z j t) = F (v t, newAt z j t) := by
    simpa only [F, u, v, oldAt, newAt, Function.comp_apply, plug_self] using hstat
  have h₂ := reference_meas hd hz hp.comap_le (as_relative hf) (mask_old j b)
    ((mask_meas j b).comp (comap_measurable (Prod.snd ∘ z))) hF (fun _ => hB _) h₁
  have h₃ := hk.redraw hp.comap_le (factor_le _ _ _) hc hr (old_mp hd hz j)
    hf (base_le_factor _ _ _) (mask_old j b) (old_mask_le j b) hF h₂
  have hmp := (input_mp hz).prod (MeasurePreserving.id τ)
  have hm : MeasurableSet {a : Cell J X × T | H a.1 = H (reroll j c r a.1 a.2)} :=
    measurableSet_eq_fun (hH.comp measurable_fst) (hH.comp (reroll_meas j hc hr))
  have ht : ∀ᵐ a ∂(ρ : Measure (Cell J X)).prod τ, H a.1 = H (reroll j c r a.1 a.2) := by
    rw [← hmp.map_eq]
    refine (ae_map_iff hmp.measurable.aemeasurable hm).mpr ?_
    filter_upwards [h₃] with a ha
    simp only [Function.comp_apply, oldAt, plug_mask, Function.update_eq_self] at ha
    exact ha
  exact (Measure.ae_ae_comm hm).mp (Measure.ae_ae_of_ae_prod ht)

variable {I R : Type*} [Fintype I] [MeasurableSpace R] [CountablyGenerated R]
  {θ : Measure R} [IsProbabilityMeasure θ]
  {K : I → Set J} {f : I → Cell J X × R → ℝ}

omit [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X] in
theorem transfer_roll [StandardBorelSpace X] (hh : Hierarchy ρ ω)
    (hl : ∀ i, IsLowerSet (K i))
    (he : ∀ i A, MeasurableSet[field X (K i)] A →
      (ω : Measure (Cell J X)) A = (ρ : Measure (Cell J X)) A)
    (hf : Local K f) (hc : Measurable c) (hr : Measurable r)
    (ht : ∀ᵐ t ∂τ, ∀ᵐ u ∂(ρ : Measure (Cell J X)),
      block θ f u = block θ f (reroll j c r u t)) :
    ∀ᵐ a ∂(ω : Measure (Cell J X)).prod τ,
      block θ f a.1 = block θ f (reroll j c r a.1 a.2) := by
  have hH := Sections.block_meas θ hf.meas
  have hm : MeasurableSet {a : Cell J X × T |
      block θ f a.1 = block θ f (reroll j c r a.1 a.2)} :=
    measurableSet_eq_fun (hH.comp measurable_fst) (hH.comp (reroll_meas j hc hr))
  refine (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr ?_)
  filter_upwards [ht] with t ht'
  exact Sections.redraw_transfer (j := j) hh.strongRealization hl he hf
    (r := fun x => r (c x,t)) (hr.comp (hc.prodMk measurable_const)) ht'

end Szemeredi.Moments.Grid
