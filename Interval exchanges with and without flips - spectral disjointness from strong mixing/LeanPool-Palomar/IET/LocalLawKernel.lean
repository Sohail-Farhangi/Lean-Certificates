module

public import IET.LocalSpace
public import IET.ClockTransition

/-! # The exact clock kernel is visible in the phase law

Realizing sequences are never selected measurably. Atomlessness
in every nonzero full-lattice direction implies that the exact
kernel consists precisely of indices annihilated by almost all
characters. Hence it is measurable from the stored law alone.
-/

@[expose] public section
noncomputable section
namespace IET.Clock

open IET.Boundary IET.Hierarchy Filter MeasureTheory Set Mixing QuotientAddGroup
open scoped Topology

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

def annihilator (ν : Measure (Phase G)) : AddSubgroup G where
  carrier := {a | ∀ᵐ χ ∂ν, wave a χ = 1}
  zero_mem' := by
    change ∀ᵐ χ ∂ν, wave 0 χ = 1
    exact .of_forall wave_zero
  add_mem' := by
    intro a b ha hb
    simp only [mem_ofPred_eq] at ha hb ⊢
    filter_upwards [ha,hb] with χ hχ hχ'
    rw [wave_add,hχ,hχ',one_mul]
  neg_mem' := by
    intro a ha
    simp only [mem_ofPred_eq] at ha ⊢
    filter_upwards [ha] with χ hχ
    have he := wave_add (-a) a χ
    simpa [hχ,wave_zero] using he.symm

variable {ν : Measure (Phase G)} {μ : Measure (Phase H)} {π : G →+ H}

theorem mem_annihilator (a : G) : a ∈ annihilator ν ↔ ∀ᵐ χ ∂ν, wave a χ = 1 := Iff.rfl

theorem measurable_annihilator {X : Type*} [MeasurableSpace X] {v : X → Measure (Phase G)}
    (hv : Measurable v) (a : G) : Measurable (fun x => a ∈ annihilator (v x)) := by
  simp only [mem_annihilator, ae_iff]
  exact ((Measure.measurable_coe (isClosed_eq (wave a).continuous continuous_const).measurableSet.compl).comp
    hv).eq_const 0

theorem pull_annihilator (hp : MeasurePreserving (pull π) μ ν) (a : G) :
    a ∈ annihilator ν ↔ π a ∈ annihilator μ := by
  rw [← hp.map_eq, mem_annihilator, mem_annihilator,
    ae_map_iff hp.measurable.aemeasurable (isClosed_eq (wave a).continuous continuous_const).measurableSet]
  rfl

variable [MeasurableSpace Circle] [BorelSpace Circle] {r : G →+ ℝ}

structure Witness (r : G →+ ℝ) (ν : Measure (Phase G)) where
  σ : Measure Frequency
  h : ℕ → G →+ ℤ
  decay : Rajchman σ
  model : Model σ h r
  projects : MeasurePreserving (pull (fullMap h)) model.ν ν

theorem Witness.kernel (W : Witness r ν) : annihilator ν = exactRel W.h := by
  ext a
  rw [pull_annihilator W.projects, ← eq_zero_iff a, mem_annihilator]
  constructor
  · intro ha
    by_contra hn
    let _ := W.model.moments.coordinate_atomless W.model.d W.decay (fullMap W.h a) hn
    have he : coordinateLaw W.model.ν (fullMap W.h a) {1} = 0 := measure_singleton _
    rw [coordinateLaw,Measure.map_apply (dualEvaluation _).continuous.measurable
      (measurableSet_singleton _)] at he
    have hc : ∀ᵐ χ ∂W.model.ν, χ ∉ (dualEvaluation (.ofAdd (fullMap W.h a))) ⁻¹' {1} :=
      by
        rw [ae_iff]
        simp only [not_not]
        exact he
    obtain ⟨χ,hχ,hχ'⟩ := (ha.and hc).exists
    exact hχ' (show dualEvaluation (.ofAdd (fullMap W.h a)) χ = (1 : Circle) from
      Subtype.ext hχ)
  intro h
  change fullMap W.h a = 0 at h
  simp [h,wave_zero]

omit [BorelSpace Circle] in
theorem Witness.zero_off (W : Witness r ν) (a : G) (ha : r a ≠ 0) :
    (∫ χ, wave a χ ∂ν) = 0 := by
  rw [← W.projects.map_eq, integral_map W.projects.measurable.aemeasurable
    (wave a).continuous.aestronglyMeasurable]
  exact W.model.moments.escaping_moment W.model.d W.decay a
    (fun h => ha (W.model.s.stable_le h))

end IET.Clock

namespace IET.Chart

open IET.Boundary IET.Clock Filter MeasureTheory Mixing

variable {T : ℝ → ℝ} {ι : Type} [Fintype ι]
  [MeasurableSpace Circle] [BorelSpace Circle] {σ : Measure Frequency} [IsProbabilityMeasure σ]
  {ν : Measure (Phase (ι → ℤ))} [IsProbabilityMeasure ν] {r : ι → ℝ} {L : Layout ι}

theorem HasLaw.witness (hm : HasLaw T L r σ ν) (hr : ∀ i, 0 < r i)
    (hd : Rajchman σ) : Nonempty (Clock.Witness (roof r) ν) := by
  obtain ⟨P,hP⟩ := hm.track hr
  obtain ⟨α,hα,⟨M⟩⟩ := extract_model hd P.scales
  refine ⟨⟨σ,_,hd,M,pull_measurable _,?_⟩⟩
  apply moment_ext
  intro a
  rw [integral_map (pull_measurable _).aemeasurable (wave a).continuous.aestronglyMeasurable]
  exact tendsto_nhds_unique (M.moments a) ((hP a).comp hα.tendsto_atTop)

end IET.Chart
end
