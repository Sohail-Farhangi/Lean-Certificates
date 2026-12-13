module
public import Szemeredi.GraphWeak

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward


/-! # Graph of a family of face maps

The entire input has fixed law. For each output face we assume only
uniform inner approximation for its tests. The set of times where a law
is transported in the limit is closed under composition in the stated order.
-/
attribute [local instance] Ultrafilter.semigroup

variable {M X : Type*} [Semigroup M] [MeasurableSpace X]

structure Motion (M X : Type*) [Semigroup M] [MeasurableSpace X] where
  act : M → X → X
  comp : ∀ s t x, act (s*t) x = act s (act t x)
  meas : ∀ s, Measurable (act s)
  family : Set (Set X)
  gen : Generator family
  stable : ∀ s, ∀ A ∈ family, act s ⁻¹' A ∈ family

namespace Motion
variable (D : Motion M X) {ν ρ τ : ProbabilityMeasure X}

def graph (ν : ProbabilityMeasure X) (s : M) : ProbabilityMeasure (X × X) :=
  ν.map (fun x => (x,D.act s x))

theorem mp (ν : ProbabilityMeasure X) (s : M) :
    MeasurePreserving (fun x => (x,D.act s x)) (ν : Measure X) (D.graph ν s : Measure (X × X)) :=
  ⟨measurable_id.prodMk (D.meas _),rfl⟩

theorem input (ν : ProbabilityMeasure X) (s : M) :
    MeasurePreserving Prod.fst (D.graph ν s : Measure (X × X)) (ν : Measure X) := by
  refine ⟨measurable_fst,?_⟩
  rw [← (D.mp ν s).map_eq,Measure.map_map measurable_fst (D.mp ν s).measurable]
  exact Measure.map_id

def Sends (ν ρ : ProbabilityMeasure X) (p : Ultrafilter M) : Prop :=
  ∀ A ∈ D.family, Tendsto (fun s => (ν : Measure X).real (D.act s ⁻¹' A)) (p : Filter M)
    (𝓝 ((ρ : Measure X).real A))

theorem sends_closed (ν ρ : ProbabilityMeasure X) :
    IsClosed {p | D.Sends ν ρ p} := by
  have he : {p | D.Sends ν ρ p} = ⋂ A ∈ D.family,
      Stationary.atLimit (fun s => (ν : Measure X).real (D.act s ⁻¹' A))
        ((ρ : Measure X).real A) := by
    ext p
    simp only [Sends,Stationary.atLimit,mem_iInter,Set.mem_ofPred_eq]
  rw [he]
  exact isClosed_biInter fun _ _ => Stationary.atLimit_closed _ _

variable {D} {p q : Ultrafilter M}

/-- Iterating two scalar ultralimits in multiplication order. -/
theorem iterated {f g : M → ℝ} {c : ℝ}
    (h : ∀ s, Tendsto (fun t => f (s*t)) (q : Filter M) (𝓝 (g s)))
    (k : Tendsto g (p : Filter M) (𝓝 c)) :
    Tendsto f (↑(p*q) : Filter M) (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  rw [Ultrafilter.eventually_mul]
  filter_upwards [Metric.tendsto_nhds.mp k _ (half_pos hε)] with s hs
  filter_upwards [Metric.tendsto_nhds.mp (h s) _ (half_pos hε)] with t ht
  exact lt_of_le_of_lt (dist_triangle _ (g s) _) (by linarith)

theorem Sends.mul (hp : D.Sends ρ τ p) (hq : D.Sends ν ρ q) : D.Sends ν τ (p*q) := by
  intro A ha
  apply iterated _ (hp A ha)
  intro s
  have e (t : M) : D.act (s*t) ⁻¹' A = D.act t ⁻¹' (D.act s ⁻¹' A) := by
    ext x
    simp only [mem_preimage,D.comp]
  simp_rw [e]
  exact hq _ (D.stable s A ha)

variable [TopologicalSpace X] [BorelSpace X] [MetrizableSpace X]
    [SecondCountableTopology X]

def Proper (D : Motion M X) (ν : ProbabilityMeasure X) : Prop :=
  ∀ B ∈ D.family, Test (D.graph ν) (Prod.snd ⁻¹' B)

variable [CompactSpace X]

theorem Proper.output (h : D.Proper ν) (hp : D.Sends ν ρ p) :
    MeasurePreserving Prod.snd (limit p (D.graph ν) : Measure (X × X)) (ρ : Measure X) := by
  refine ⟨measurable_snd, ext_of_generate_finite D.family D.gen.generate D.gen.pi ?_ ?_⟩
  · intro A ha
    have hm := D.gen.meas ha
    have he := (h A ha).tendsto (limit_tendsto p (D.graph ν))
    rw [Measure.map_apply measurable_snd hm]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    refine tendsto_nhds_unique he ((hp A ha).congr' (Eventually.of_forall fun i => ?_))
    exact (D.mp ν i).measureReal_preimage (hm.preimage measurable_snd).nullMeasurableSet
  · simp [Measure.map_apply measurable_snd]

def Proper.join (h : D.Proper ν) (hp : D.Sends ν ρ p) : Joining ν ρ where
  law := limit p (D.graph ν)
  input := limit_fixed _ continuous_fst (D.input ν)
  output := h.output hp

theorem Proper.rectangle (h : D.Proper ν) (hp : D.Sends ν ρ p)
    {A B : Set X} (ha : MeasurableSet A) (hb : B ∈ D.family) :
    Tendsto (fun s => (ν : Measure X).real (A ∩ D.act s ⁻¹' B)) (p : Filter M)
      (𝓝 ⟪mark ν ha,(h.join hp).op (mark ρ (D.gen.meas hb))⟫) := by
  rw [Joining.rect]
  have hi := Test.marginal continuous_fst (D.input ν) ha
  have ht := (hi.inter (h B hb)).tendsto (limit_tendsto p (D.graph ν))
  apply ht.congr'
  exact Eventually.of_forall fun i => ((D.mp ν i).measureReal_preimage
    (ha.prod (D.gen.meas hb)).nullMeasurableSet).symm

end Motion
end Szemeredi.Graph
