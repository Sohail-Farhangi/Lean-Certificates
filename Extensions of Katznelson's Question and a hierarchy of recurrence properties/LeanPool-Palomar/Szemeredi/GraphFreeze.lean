module
public import Szemeredi.GraphTests

@[expose] public section
noncomputable section
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology

namespace Szemeredi.Graph.Freeze

/-! # Passing a fixed measurable input through a weak limit of marks

The time filter is arbitrary. The rectangle argument below needs no sequential
approximation of the filter. Uniform domination by a single finite measure
controls the error when passing from finite unions to countable ones.
-/

variable {I O T : Type*} [MeasurableSpace O] [MeasurableSpace T]
  {L : Filter I}

theorem rectangles {μ : I → Measure (O × T)} [∀ i, IsFiniteMeasure (μ i)]
    {ν κ₀ : Measure (O × T)} [IsFiniteMeasure ν] [IsFiniteMeasure κ₀]
    (bound : ∀ i E, MeasurableSet E → (μ i).real E ≤ κ₀.real E)
    (tests : ∀ A : Set O, MeasurableSet A → ∀ B : Set T, MeasurableSet B →
      Tendsto (fun i => (μ i).real (A ×ˢ B)) L (𝓝 (ν.real (A ×ˢ B))))
    {E : Set (O × T)} (he : MeasurableSet E) :
    Tendsto (fun i => (μ i).real E) L (𝓝 (ν.real E)) := by
  have hu : Tendsto (fun i => (μ i).real univ) L (𝓝 (ν.real univ)) := by
    simpa using tests _ MeasurableSet.univ _ MeasurableSet.univ
  induction E, he using MeasurableSpace.induction_on_inter generateFrom_prod.symm
      isPiSystem_prod with
  | empty => simp; exact tendsto_const_nhds
  | basic _ hs =>
    obtain ⟨s,hs,t,ht,rfl⟩ := hs
    exact tests s hs t ht
  | compl s hs ih =>
    simpa only [measureReal_compl hs] using hu.sub ih
  | iUnion f hd hm ih =>
    let U := ⋃ j, f j
    let D (s : Finset ℕ) := ⋃ j ∈ s, f j
    have hD (s : Finset ℕ) : MeasurableSet (D s) :=
      s.measurableSet_biUnion fun j _ => hm j
    have ds (s : Finset ℕ) : D s ⊆ U :=
      iUnion₂_subset fun j _ => subset_iUnion f j
    have hsum (κ : Measure (O × T)) [IsFiniteMeasure κ] (s : Finset ℕ) :
        κ.real (D s) = ∑ j ∈ s, κ.real (f j) :=
      measureReal_biUnion_finset (fun _ _ _ _ hn => hd hn) (fun j _ => hm j)
    have approx (κ : Measure (O × T)) [IsFiniteMeasure κ] :
        Tendsto (fun s => κ.real (D s)) atTop (𝓝 (κ.real U)) := by
      have hf : ∑' j, κ (f j) ≠ ∞ := by rw [← measure_iUnion hd hm]; finiteness
      simp_rw [hsum]
      change HasSum (fun j => κ.real (f j)) (κ (⋃ j, f j)).toReal
      rw [measure_iUnion hd hm, ENNReal.tsum_toReal_eq (fun _ => measure_ne_top κ _)]
      exact ENNReal.hasSum_toReal hf
    have hfin (s : Finset ℕ) : Tendsto (fun i => (μ i).real (D s)) L (𝓝 (ν.real (D s))) := by
      simp_rw [hsum]
      exact tendsto_finsetSum _ fun j _ => ih j
    apply tendsto_order.mpr
    constructor
    · intro x hx
      obtain ⟨s,hs⟩ := ((approx ν).eventually (lt_mem_nhds hx)).exists
      filter_upwards [(hfin s).eventually (lt_mem_nhds hs)] with i hi
      exact lt_of_lt_of_le hi (measureReal_mono (ds s))
    · intro x hx
      have ult : Tendsto (fun s => ν.real U + κ₀.real (U \ D s)) atTop (𝓝 (ν.real U)) := by
        simp_rw [measureReal_sdiff (μ := κ₀) (ds _) (hD _)]
        simpa using (tendsto_const_nhds (x := ν.real U)).add
          ((tendsto_const_nhds (x := κ₀.real U)).sub (approx κ₀))
      obtain ⟨s,hs⟩ := (ult.eventually (gt_mem_nhds hx)).exists
      have hlt : ν.real (D s) < x - κ₀.real (U \ D s) :=
        lt_sub_iff_add_lt.mpr (lt_of_le_of_lt (add_le_add_left
          (measureReal_mono (μ := ν) (ds s)) _) hs)
      filter_upwards [(hfin s).eventually (gt_mem_nhds hlt)] with i hi
      have hb := bound i (U \ D s) ((MeasurableSet.iUnion hm).diff (hD s))
      rw [measureReal_sdiff (ds s) (hD s)] at hb
      exact lt_of_le_of_lt (sub_le_iff_le_add'.mp hb) (lt_sub_iff_add_lt.mp hi)

variable {Λ B : Type*} [MeasurableSpace Λ] [TopologicalSpace B]
  {ρ : Measure O} [IsFiniteMeasure ρ] {π : Measure Λ} [IsFiniteMeasure π]
  {a : Λ → O} {b : Λ → B} {Bs : I → O → B}

/-- Stable convergence of clopen tests against the whole fixed input. -/
def Stable (ρ : Measure O) (π : Measure Λ) (Bs : I → O → B)
    (a : Λ → O) (b : Λ → B) (L : Filter I) : Prop :=
  ∀ A : Set O, MeasurableSet A → ∀ C : Set B, IsClopen C →
    Tendsto (fun i => ρ.real {o | o ∈ A ∧ Bs i o ∈ C}) L
      (𝓝 (π.real {z | a z ∈ A ∧ b z ∈ C}))

/-- An independent random input may be appended before applying any fixed
measurable function. In particular, this applies to an entire seed vector. -/
theorem Stable.input (h : Stable ρ π Bs a b L) (ha : Measurable a)
    (η : Measure T) [IsFiniteMeasure η] {Ω : Type*} [MeasurableSpace Ω]
    {F : O × T → Ω} (hF : Measurable F)
    {A : Set Ω} (hA : MeasurableSet A) {C : Set B} (hC : IsClopen C) :
    Tendsto (fun i => (ρ.prod η).real {z | F z ∈ A ∧ Bs i z.1 ∈ C}) L
      (𝓝 ((π.prod η).real {z | F (a z.1,z.2) ∈ A ∧ b z.1 ∈ C})) := by
  let u : Λ × T → O × T := fun z => (a z.1,z.2)
  have hu : Measurable u := (ha.comp measurable_fst).prodMk measurable_snd
  let r (i : I) := (ρ.prod η).restrict {z | Bs i z.1 ∈ C}
  let s := ((π.prod η).restrict {z | b z.1 ∈ C}).map u
  have hr (i : I) {D : Set (O × T)} (hd : MeasurableSet D) :
      (r i).real D = (ρ.prod η).real {z | z ∈ D ∧ Bs i z.1 ∈ C} :=
    measureReal_restrict_apply hd
  have hs {D : Set (O × T)} (hd : MeasurableSet D) :
      s.real D = (π.prod η).real {z | (a z.1,z.2) ∈ D ∧ b z.1 ∈ C} := by
    unfold s
    rw [measureReal_def, Measure.map_apply hu hd]
    exact measureReal_restrict_apply (hd.preimage hu)
  have th (D : Set O) (hd : MeasurableSet D) (K : Set T) (hk : MeasurableSet K) :
      Tendsto (fun i => (r i).real (D ×ˢ K)) L (𝓝 (s.real (D ×ˢ K))) := by
    simp_rw [hr _ (hd.prod hk), hs (hd.prod hk)]
    have t := (h D hd C hC).mul_const (η.real K)
    simp_rw [← measureReal_prod_prod] at t
    have h1 (i) : {z : O × T | z ∈ D ×ˢ K ∧ Bs i z.1 ∈ C} =
        {o | o ∈ D ∧ Bs i o ∈ C} ×ˢ K := by ext; simp; tauto
    have h2 : {z : Λ × T | (a z.1,z.2) ∈ D ×ˢ K ∧ b z.1 ∈ C} =
        {z | a z ∈ D ∧ b z ∈ C} ×ˢ K := by ext; simp; tauto
    simp_rw [h1,h2]
    exact t
  have bound (i : I) (D : Set (O × T)) (hd : MeasurableSet D) :
      (r i).real D ≤ (ρ.prod η).real D := by
    rw [hr _ hd]
    exact measureReal_mono fun _ hx => hx.1
  have t := rectangles bound th (hA.preimage hF)
  simp_rw [hr _ (hA.preimage hF), hs (hA.preimage hF)] at t
  exact t



variable [MeasurableSpace B] [BorelSpace B] [MetrizableSpace B] [SecondCountableTopology B]
  [TopologicalSpace O] [BorelSpace O] [MetrizableSpace O] [SecondCountableTopology O]

omit [IsFiniteMeasure ρ] [IsFiniteMeasure π] in
/-- The fixed first marginal upgrades joint weak convergence to stable
convergence on every measurable set of the original input space. -/
theorem of_weak [IsProbabilityMeasure ρ]
    {μ : I → ProbabilityMeasure (O × B)} {ν : ProbabilityMeasure (O × B)}
    (hμ : ∀ i, MeasurePreserving (fun o => (o,Bs i o)) ρ (μ i : Measure (O × B)))
    (hν : MeasurePreserving (fun z => (a z,b z)) π (ν : Measure (O × B)))
    (ht : Tendsto μ L (𝓝 ν)) : Stable ρ π Bs a b L := by
  let ρ' : ProbabilityMeasure O := ⟨ρ,inferInstance⟩
  have hp (i : I) :
      MeasurePreserving Prod.fst (μ i : Measure (O × B)) (ρ' : Measure O) := by
    refine ⟨measurable_fst,?_⟩
    rw [← (hμ i).map_eq,Measure.map_map measurable_fst (hμ i).measurable]
    exact Measure.map_id
  intro A hA C hC
  have tx := Test.marginal continuous_fst hp hA
  have ty := Test.clopen μ (hC.preimage continuous_snd)
  have t := (tx.inter ty).tendsto ht
  have hd := (tx.inter ty).measurable
  simp_rw [← (hμ _).measureReal_preimage hd.nullMeasurableSet,
    ← hν.measureReal_preimage hd.nullMeasurableSet] at t
  exact t

end Szemeredi.Graph.Freeze
