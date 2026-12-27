module
public import Szemeredi.GraphMinimum

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Equivariance of graph operators -/

variable {X : Type*} [MeasurableSpace X] {μ : ProbabilityMeasure X}
    {f : X → X}

def pull (h : MeasurePreserving f (μ : Measure X) (μ : Measure X)) :
    Hilb μ →L[ℝ] Hilb μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ h (p := 2) (E := ℝ)).toContinuousLinearMap

theorem pull_mark (h : MeasurePreserving f (μ : Measure X) (μ : Measure X)) {A : Set X}
    (ha : MeasurableSet A) :
    pull h (mark μ ha) = mark μ (ha.preimage h.measurable) := by
  have h₁ : (pull h (mark μ ha) : X → ℝ) =ᵐ[(μ : Measure X)] (mark μ ha) ∘ f :=
    Lp.coeFn_compMeasurePreserving (mark μ ha) h
  have h₂ : (mark μ ha : X → ℝ) =ᵐ[(μ : Measure X)] A.indicator (fun _ => 1) :=
    indicatorConstLp_coeFn
  have h₃ : (mark μ (ha.preimage h.measurable) : X → ℝ) =ᵐ[(μ : Measure X)]
      (f ⁻¹' A).indicator (fun _ => 1) := indicatorConstLp_coeFn
  apply Lp.ext
  refine h₁.trans ((h.quasiMeasurePreserving.ae_eq_comp h₂).trans ?_)
  refine EventuallyEq.trans ?_ h₃.symm
  exact Eventually.of_forall fun x => by by_cases hx : f x ∈ A <;> simp [Set.indicator,hx]

attribute [local instance] Ultrafilter.semigroup
variable {M : Type*} [Semigroup M] {χ : M →ₙ* M} {p : Ultrafilter M}

theorem map_idem (he : p*p = p) (χ : M →ₙ* M) :
    (p.map χ)*(p.map χ) = p.map χ := by
  have h : (p*p).map χ = p.map χ * p.map χ := by
    apply Ultrafilter.coe_inj.mp
    apply Filter.ext'
    intro P
    change (∀ᶠ s in ↑(p*p), P (χ s)) ↔ _
    rw [Ultrafilter.eventually_mul]
    simp only [map_mul]
    rw [Ultrafilter.eventually_mul]
    simp only [Ultrafilter.coe_map,eventually_map]
  rw [← h,he]

namespace Motion
variable {D : Motion M X}

theorem Sends.external {ν : ProbabilityMeasure X} (hp : D.Sends ν μ p)
    (hn : MeasurePreserving f (ν : Measure X) (ν : Measure X))
    (hm : MeasurePreserving f (μ : Measure X) (μ : Measure X))
    (hf : ∀ B ∈ D.family, f ⁻¹' B ∈ D.family)
    (hc : ∀ s x, f (D.act s x) = D.act (χ s) (f x)) :
    D.Sends ν μ (p.map χ) := by
  intro B hb
  rw [Ultrafilter.coe_map,tendsto_map'_iff,Function.comp_def,
    ← hm.measureReal_preimage (D.gen.meas hb).nullMeasurableSet]
  refine (hp _ (hf B hb)).congr' (Eventually.of_forall fun s => ?_)
  have h := hn.measureReal_preimage
    ((D.gen.meas hb).preimage (D.meas (χ s))).nullMeasurableSet
  dsimp only
  rw [← h]
  congr 1
  ext z
  simp only [mem_preimage,hc]

variable [TopologicalSpace X] [BorelSpace X] [MetrizableSpace X]
    [SecondCountableTopology X] [CompactSpace X]

theorem Proper.intertwine (h : D.Proper μ) (hp : D.Sends μ μ p)
    (hp' : D.Sends μ μ (p.map χ)) (hm : MeasurePreserving f (μ : Measure X) (μ : Measure X))
    (hf : ∀ B ∈ D.family, f ⁻¹' B ∈ D.family)
    (hc : ∀ s x, f (D.act s x) = D.act (χ s) (f x)) :
    (pull hm).comp (h.join hp').op = (h.join hp).op.comp (pull hm) := by
  apply D.gen.ext
  intro B hb
  simp only [ContinuousLinearMap.comp_apply,pull_mark]
  apply ext_inner_left ℝ
  intro x
  rw [← ContinuousLinearMap.adjoint_inner_left]
  have t := h.weak hp' hb (ContinuousLinearMap.adjoint (pull hm) x)
  rw [Ultrafilter.coe_map,tendsto_map'_iff,Function.comp_def] at t
  apply tendsto_nhds_unique t
  refine (h.weak hp (hf B hb) x).congr' (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [ContinuousLinearMap.adjoint_inner_left,pull_mark]
  have e : D.act s ⁻¹' (f ⁻¹' B) = f ⁻¹' (D.act (χ s) ⁻¹' B) := by
    ext z
    simp only [mem_preimage,hc]
  congr 2

end Motion
end Szemeredi.Graph
