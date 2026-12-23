module
public import Witness.Kronecker
@[expose] public section
noncomputable section
namespace Witness
open MeasureTheory Filter Set
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {T : Dyn X} {R : Dyn Y} {π : X → Y}

theorem fixed_indicator {A : Set X} (ha : MeasurableSet A)
    (he : T.act step ⁻¹' A = A) :
    Eigen T.koopmanRep (indicatorConstLp 2 ha (measure_ne_top T.measure A) (1 : ℂ)) := by
  let f := indicatorConstLp 2 ha (measure_ne_top T.measure A) (1 : ℂ)
  have hg : ⇑f =ᵐ[T.measure] A.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  refine ⟨1,norm_one,?_⟩
  rw [one_smul]
  apply Lp.ext
  filter_upwards [koop_ae T step f,(T.preserves step).quasiMeasurePreserving.ae_eq_comp hg,hg]
    with x hx hy hz
  have hi : T.act step x ∈ A ↔ x ∈ A := Set.ext_iff.mp he x
  apply (hx.trans hy).trans
  apply Eq.trans _ hz.symm
  by_cases hx : x ∈ A
  · simp [hx,hi.mpr hx]
  · simp [hx,mt hi.mp hx]

theorem Kronecker.ergodic (h : Kronecker T R π) (hr : Ergodic (R.act step) R.measure) :
    Ergodic (T.act step) T.measure := by
  refine Ergodic.of_preimage_eq (T.preserves _) ?_
  intro A ha hi
  obtain ⟨g,hg,he⟩ := h.maximal _ (fixed_indicator ha hi)
  let B := {y | g y = 1}
  have hb : MeasurableSet B := measurableSet_eq_fun hg measurable_const
  have h₁ : ∀ᵐ x ∂T.measure, x ∈ A ↔ π x ∈ B := by
    have hh : A.indicator (fun _ => (1 : ℂ)) =ᵐ[T.measure] g ∘ π :=
      (indicatorConstLp_coeFn.symm.trans he)
    filter_upwards [hh] with x hx
    change x ∈ A ↔ (g ∘ π) x = 1
    rw [← hx]
    by_cases hx : x ∈ A <;> simp [hx]
  have h₂ : ∀ᵐ y ∂R.measure, R.act step y ∈ B ↔ y ∈ B := by
    rw [← h.law.map_eq]
    refine (ae_map_iff h.law.measurable.aemeasurable ?_).mpr ?_
    · have h1 := hb.preimage (R.preserves step).measurable
      change MeasurableSet {y | y ∈ R.act step ⁻¹' B ↔ y ∈ B}
      simp only [iff_iff_and_or_not_and_not]
      exact (h1.inter hb).union (h1.compl.inter hb.compl)
    · filter_upwards [h.intertwines,h₁,(T.preserves step).quasiMeasurePreserving.ae h₁]
        with x hx h2 h3
      rw [← hx,← h3,← h2]
      exact Set.ext_iff.mp hi x
  have heq : R.act step ⁻¹' B =ᵐ[R.measure] B := h₂.mono fun _ e => propext e
  rw [eventuallyEmptyOrUniv_iff]
  rcases hr.ae_mem_or_ae_notMem hb.nullMeasurableSet heq with hu|hu
  · left
    filter_upwards [h₁,h.law.quasiMeasurePreserving.ae hu] with x hx h' using hx.mpr h'
  · right
    filter_upwards [h₁,h.law.quasiMeasurePreserving.ae hu] with x hx h' using mt hx.mp h'
end Witness
