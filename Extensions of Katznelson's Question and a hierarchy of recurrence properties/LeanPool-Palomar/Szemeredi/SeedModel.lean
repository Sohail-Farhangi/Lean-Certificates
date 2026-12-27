module

public import Szemeredi.Support
public import Szemeredi.Symbols
public import Mathlib.Topology.Compactification.StoneCech

/-!
# The support step for symbolic idempotent recurrence

The law of the entire tuple is specified by the actual ultrafilter limit.
The representation hypothesis below is on this law, for all events
simultaneously. There is no positivity hypothesis on its rectangles.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set MeasurableSpace ProbabilityTheory
open scoped Topology

namespace Szemeredi.Seeds

attribute [local instance] Ultrafilter.mul

variable {k : ℕ}

abbrev Rows (k : ℕ) := Fin (k + 1) → ShiftSpace k

def physical (k : ℕ) (g : Gamma) (x : ShiftSpace k) : Rows k :=
  fun i => symShift (prefixMap i g) x

theorem continuous_physical (k : ℕ) (g : Gamma) : Continuous (physical k g) :=
  continuous_pi fun i => continuous_symShift (prefixMap i g)

def diagonal (k : ℕ) (x : ShiftSpace k) : Rows k := fun _ => x

theorem continuous_diagonal (k : ℕ) : Continuous (diagonal k) :=
  continuous_pi fun _ => continuous_id

def tupleLaw (μ : ProbabilityMeasure (ShiftSpace k)) (g : Gamma) :=
  μ.map (physical k g)

def tupleLimit (μ : ProbabilityMeasure (ShiftSpace k)) (p : Ultrafilter Gamma) :
    ProbabilityMeasure (Rows k) :=
  Ultrafilter.extend (tupleLaw μ) p

theorem tendsto_tupleLaw (μ : ProbabilityMeasure (ShiftSpace k)) (p : Ultrafilter Gamma) :
    Tendsto (tupleLaw μ) p (𝓝 (tupleLimit μ p)) := by
  have h := (ultrafilter_extend_eq_iff (f := tupleLaw μ) (b := p)).mp rfl
  rwa [Ultrafilter.coe_map] at h

theorem tupleLimit_marginal (μ : ProbabilityMeasure (ShiftSpace k)) (hi : ShiftInvariant μ)
    (p : Ultrafilter Gamma) (i : Fin (k + 1)) :
    (tupleLimit μ p).map (fun y => y i) = μ := by
  have ht := (ProbabilityMeasure.continuous_map (continuous_apply (A := fun _ : Fin (k + 1) =>
    ShiftSpace k) i)).continuousAt.tendsto.comp (tendsto_tupleLaw μ p)
  refine tendsto_nhds_unique ht ?_
  convert tendsto_const_nhds (x := μ) using 1
  ext1 g
  apply ProbabilityMeasure.toMeasure_injective
  change ((μ : Measure _).map (physical k g)).map (fun y => y i) = _
  rw [Measure.map_map (continuous_apply i).measurable (continuous_physical k g).measurable]
  exact (hi (prefixMap i g)).map_eq

/-- A finite seed presentation and a compatible diagonal witness. The
agreement is on each *joint* collection of seeds used by one row. -/
def SeedModel (μ : ProbabilityMeasure (ShiftSpace k)) (p : Ultrafilter Gamma) : Prop :=
  ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (J : Type) (_ : Fintype J)
      (m : J → MeasurableSpace Ω) (ρ ω : ProbabilityMeasure Ω)
      (S : Fin (k + 1) → Set J) (f : Ω → Rows k),
    (∀ j, m j ≤ m₀) ∧ (∀ j, @CountablyGenerated Ω (m j)) ∧
    iIndep m (ρ : Measure Ω) ∧
    (∀ i D, MeasurableSet[localField m (S i)] D → (ω : Measure Ω) D = (ρ : Measure Ω) D) ∧
    (∀ i, Measurable[localField m (S i)] (fun x => f x i)) ∧
    ρ.map f = tupleLimit μ p ∧ ω.map f = μ.map (diagonal k)

/-- Any open set whose diagonal section has positive mass has positive
mass for the ultrafilter joining, given the seed presentation. -/
theorem SeedModel.positive_open {μ : ProbabilityMeasure (ShiftSpace k)} {p : Ultrafilter Gamma}
    (h : SeedModel μ p) {U : Set (Rows k)} (ho : IsOpen U)
    (hU : 0 < (μ : Measure _) (diagonal k ⁻¹' U)) :
    0 < (tupleLimit μ p : Measure _) U := by
  obtain ⟨Ω, m₀, J, fin, m, ρ, ω, S, f, hm, cg, hρ, heq, hf, hr, hw⟩ := h
  have hf' : Measurable f :=
    Measurable.of_eval fun i => (hf i).mono (localField_le m hm _) le_rfl
  rw [← hr, ProbabilityMeasure.map_apply' ρ hf'.aemeasurable ho.measurableSet]
  rw [← ProbabilityMeasure.map_apply' μ (continuous_diagonal k).measurable.aemeasurable
    ho.measurableSet, ← hw, ProbabilityMeasure.map_apply' ω hf'.aemeasurable ho.measurableSet] at hU
  apply pos_iff_ne_zero.mpr
  intro hz
  have ha : ∀ᵐ x ∂(ρ : Measure Ω), f x ∈ Uᶜ := by
    rw [ae_iff]
    simp only [mem_compl_iff, not_not]
    exact hz
  have hb := transfer_closed m cg hm hρ S heq (Y := fun _ => ShiftSpace k)
    (fun i x => f x i) hf ho.isClosed_compl ha
  apply hU.ne'
  rw [ae_iff] at hb
  simp only [mem_compl_iff, not_not] at hb
  exact hb

def allMain (k : ℕ) : Set (Rows k) := {y | ∀ i, y i ∈ mainEvent k}

theorem isClopen_allMain (k : ℕ) : IsClopen (allMain k) := by
  rw [allMain, ofPred_forall]
  exact isClopen_iInter_of_finite fun i => (isClopen_mainEvent k).preimage (continuous_apply i)

theorem diagonal_preimage (k : ℕ) : diagonal k ⁻¹' allMain k = mainEvent k := by
  ext x
  simp [diagonal, allMain]

theorem physical_preimage (k : ℕ) (g : Gamma) :
    physical k g ⁻¹' allMain k = cornerEvent k g := by
  ext x
  simp [physical, symShift, allMain, mainEvent, cornerEvent]

theorem tendsto_corner (μ : ProbabilityMeasure (ShiftSpace k)) (p : Ultrafilter Gamma) :
    Tendsto (fun g => (μ : Measure _).real (cornerEvent k g)) p
      (𝓝 ((tupleLimit μ p : Measure _).real (allMain k))) := by
  simp only [ProbabilityMeasure.measureReal_eq_coe_coeFn]
  have ht := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto
    (tendsto_tupleLaw μ p) (isClopen_allMain k)
  apply (NNReal.continuous_coe.continuousAt.tendsto.comp ht).congr'
  exact Eventually.of_forall fun g => congrArg (fun a : NNReal => (a : ℝ)) (by
    change tupleLaw μ g (allMain k) = μ (cornerEvent k g)
    rw [tupleLaw, ProbabilityMeasure.map_apply μ (continuous_physical k g).measurable.aemeasurable
      (isClopen_allMain k).isOpen.measurableSet, physical_preimage])

/-- The remaining representation statement on the fixed symbolic system. -/
def Realizable (k : ℕ) : Prop :=
  ∀ μ : ProbabilityMeasure (ShiftSpace k), ShiftInvariant μ →
    ∀ p : Ultrafilter Gamma, p * p = p → SeedModel μ p

theorem Realizable.idempotent (h : Realizable k) : IdempotentRecurrence k := by
  intro μ hi hA p hp
  refine ⟨_, ?_, tendsto_corner μ p⟩
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  apply ((h μ hi p hp).positive_open (isClopen_allMain k).isOpen _).ne'
  rw [diagonal_preimage]
  exact pos_iff_ne_zero.mpr (fun hz => hA.ne' (by simp [Measure.real, hz]))

end Szemeredi.Seeds
