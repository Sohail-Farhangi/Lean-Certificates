module
public import Szemeredi.Pullback

/-! # Weak convergence along principal right ideals in §2.4

The directed net is indexed by right divisibility. A set is eventual if it
contains a principal right ideal. Positive cylinders determine the topology
on probability laws by compactness and their measure uniqueness property.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology
namespace Szemeredi.QuotientLaw

variable {H S : Type*} [Monoid H] [Monoid S] {B : Set H}

/-- The filter of tails for the right-divisibility preorder. -/
def ideals (h : RightReversible H) : Filter H where
  sets := {A | ∃ t : H, ∀ u, t*u ∈ A}
  univ_sets := ⟨1,fun _ => trivial⟩
  sets_of_superset := by
    rintro A D ⟨t,ht⟩ had
    exact ⟨t,fun u => had (ht u)⟩
  inter_sets := by
    rintro A D ⟨t,ht⟩ ⟨v,hv⟩
    obtain ⟨a,b,he⟩ := h t v
    exact ⟨t*a,fun u => ⟨by rw [mul_assoc]; exact ht _,by rw [he,mul_assoc]; exact hv _⟩⟩

instance ideals_neBot (h : RightReversible H) : NeBot (ideals h) := by
  rw [neBot_iff,ne_eq,← empty_mem_iff_bot]
  rintro ⟨t,ht⟩
  exact ht 1

theorem ideals_eventually (h : RightReversible H) (P : H → Prop) :
    (∀ᶠ v in ideals h, P v) ↔ ∃ t : H, ∀ u, P (t*u) := Iff.rfl

/-- Fixed left multiplication preserves right divisibility and is cofinal. -/
theorem ideals_left (h : RightReversible H) (s : H) :
    Tendsto (s * ·) (ideals h) (ideals h) := by
  rintro A ⟨v,hv⟩
  obtain ⟨a,b,he⟩ := h s v
  change ∃ t : H, ∀ u, s * (t * u) ∈ A
  exact ⟨a,fun u => by rw [← mul_assoc,he,mul_assoc]; exact hv _⟩

theorem ideals_limit (h : RightReversible H) (f : H → ℝ)
    (hf : ∀ t u : H, f t ≤ f (t*u)) (hb : BddAbove (range f)) :
    Tendsto f (ideals h) (𝓝 (sSup (range f))) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb' => ?_⟩
  · obtain ⟨_,⟨t,rfl⟩,ht⟩ := exists_lt_of_lt_csSup (range_nonempty f) ha
    exact (ideals_eventually h _).mpr ⟨t,fun u => ht.trans_le (hf t u)⟩
  exact Eventually.of_forall fun t => (le_csSup hb (mem_range_self t)).trans_lt hb'

variable [Countable H]

theorem mass_mono_right (μ : ProbabilityMeasure (hull B))
    (hμ : ∀ t F, mass F μ ≤ mass F (pushed μ t)) (F : Finset H) (t u : H) :
    mass F (pushed μ t) ≤ mass F (pushed μ (t*u)) := by
  classical
  rw [← push_mul,mass_push,mass_push]
  exact hμ _ _

theorem weak_limit_invariant (h : RightReversible H) (μ ν : ProbabilityMeasure (hull B))
    (hv : Tendsto (pushed μ) (ideals h) (𝓝 ν)) : Invariant ν := by
  intro s
  have ht : Tendsto (fun t => pushed (pushed μ t) s) (ideals h) (𝓝 (pushed ν s)) :=
    ((ProbabilityMeasure.continuous_map (continuous_shift B s)).tendsto ν).comp hv
  simp_rw [push_mul] at ht
  have he : pushed ν s = ν := tendsto_nhds_unique ht (hv.comp (ideals_left h s))
  exact ⟨(continuous_shift B s).measurable, congrArg ProbabilityMeasure.toMeasure he⟩

/-- The whole directed net of translates converges weakly to an invariant
law. Each positive cylinder has the supremum of all its translated masses. -/
theorem weak_limit (h : RightReversible H) (μ : ProbabilityMeasure (hull B))
    (hμ : ∀ t F, mass F μ ≤ mass F (pushed μ t)) :
    ∃ ν : ProbabilityMeasure (hull B), Tendsto (pushed μ) (ideals h) (𝓝 ν) ∧
      Invariant ν ∧ (∀ F, mass F ν = sSup (range fun t => mass F (pushed μ t))) ∧
      (∀ t F, mass F (pushed μ t) ≤ mass F ν) := by
  let J : ProbabilityMeasure (hull B) → Finset H → ℝ := fun ρ F => mass F ρ
  have hj : Topology.IsClosedEmbedding J :=
    (show Continuous J from continuous_pi fun F => mass_cont F).isClosedEmbedding
      fun ρ σ he => cyl_ext ρ σ (congrFun he)
  let L : Finset H → ℝ := fun F => sSup (range fun t => mass F (pushed μ t))
  have hb (F : Finset H) : BddAbove (range fun t => mass F (pushed μ t)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨t,rfl⟩
    exact measureReal_le_one
  have ht : Tendsto (J ∘ pushed μ) (ideals h) (𝓝 L) :=
    tendsto_pi_nhds.mpr fun F => ideals_limit h _ (mass_mono_right μ hμ F) (hb F)
  obtain ⟨ν,he⟩ := hj.isClosed_range.mem_of_tendsto ht
    (Eventually.of_forall fun t => mem_range_self (pushed μ t))
  have hv := hj.isEmbedding.tendsto_nhds_iff.mpr (show
    Tendsto (J ∘ pushed μ) (ideals h) (𝓝 (J ν)) from he.symm ▸ ht)
  refine ⟨ν,hv,weak_limit_invariant h μ ν hv,congrFun he,fun t F => ?_⟩
  change _ ≤ J ν F
  rw [he]
  exact le_csSup (hb F) (mem_range_self t)

theorem projected_limit [Countable S] (h : RightReversible H) (π : S →* H)
    (hπ : Function.Surjective π) (μ : ProbabilityMeasure (hull (π ⁻¹' B))) (hμ : Invariant μ) :
    let η := μ.map (project π B)
    ∃ ν : ProbabilityMeasure (hull B), Tendsto (pushed η) (ideals h) (𝓝 ν) ∧
      Invariant ν ∧ (∀ F, mass F η ≤ mass F ν) ∧
      (μ : Measure _).real (hit (π ⁻¹' B)) ≤ (ν : Measure _).real (hit B) := by
  let η := μ.map (project π B)
  have hm := image_monotone π hπ μ hμ
  obtain ⟨ν,hv,hi,_,hle⟩ := weak_limit h η hm
  have hh (F) := (hm 1 F).trans (hle 1 F)
  refine ⟨ν,hv,hi,hh,?_⟩
  have hh' := hh {1}
  simp only [mass,cyl_one] at hh'
  apply le_trans _ hh'
  have hp : MeasurePreserving (project π B) (μ : Measure _) (η : Measure _) :=
    ⟨measurable_project π B,rfl⟩
  rw [← hp.measureReal_preimage (hit_clopen B).isClosed.measurableSet.nullMeasurableSet]
  exact measureReal_mono (fun x hx => (project_iff π x 1).mpr ⟨1,hx,map_one π⟩)

private theorem integral_pullback {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X → Y} (ht : MeasurePreserving T μ ν)
    {f : Y → ℝ} (hf : Integrable f ν) :
    (∫ x, f x ∂ν) = ∫ x, f (T x) ∂μ := by
  rw [← ht.map_eq]
  exact integral_map ht.measurable.aemeasurable
    (by rw [ht.map_eq]; exact hf.aestronglyMeasurable)

/-- The projected measure increases under every shift against arbitrary
integrable tests increasing under inclusion of configurations. -/
theorem increasing_test [Countable S] (π : S →* H) (hπ : Function.Surjective π)
    (μ : ProbabilityMeasure (hull (π ⁻¹' B))) (hμ : Invariant μ) (t : H)
    (f : hull B → ℝ) (hf : ∀ x y : hull B, (∀ i, x.val i = true → y.val i = true) → f x ≤ f y)
    (h₁ : Integrable f (μ.map (project π B) : Measure _))
    (h₂ : Integrable f (pushed (μ.map (project π B)) t : Measure _)) :
    (∫ y, f y ∂(μ.map (project π B) : Measure _)) ≤
      ∫ y, f y ∂(pushed (μ.map (project π B)) t : Measure _) := by
  obtain ⟨s,rfl⟩ := hπ t
  let η := μ.map (project π B)
  have hp : MeasurePreserving (project π B) (μ : Measure _) (η : Measure _) :=
    ⟨measurable_project π B,rfl⟩
  have ht : MeasurePreserving (shift B (π s)) (η : Measure _) (pushed η (π s)) :=
    ⟨(continuous_shift B _).measurable,rfl⟩
  rw [integral_pullback (hp.comp (hμ s)) h₁,integral_pullback (ht.comp hp) h₂]
  refine integral_mono ((hp.comp (hμ s)).integrable_comp_of_integrable h₁)
    ((ht.comp hp).integrable_comp_of_integrable h₂) (fun x => hf _ _ ?_)
  intro i hi
  obtain ⟨a,ha,he⟩ := (project_iff π (shift _ s x) i).mp hi
  exact (project_iff π x (i * π s)).mpr ⟨a*s,ha,by rw [map_mul,he]⟩

end Szemeredi.QuotientLaw
