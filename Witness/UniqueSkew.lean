module
public import Witness.DenseRotations
public import Witness.Absolute
public import Witness.FullFactor
public import Mathlib.Dynamics.Ergodic.Extreme
/-! Uniqueness upstairs via ergodicity, not via uniform rigidity. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

theorem pushed_unique {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {ν : Measure X}
    [IsProbabilityMeasure ν] {π : X → Y} (hm : Measurable π) {T : X → X}
    (hT : MeasurePreserving T ν ν) {R : Dyn Y} (hR : UniqueLaw R)
    (he : ∀ᵐ x ∂ν, π (T x) = R.act step (π x)) : MeasurePreserving π ν R.measure := by
  have h : IsProbabilityMeasure (ν.map π) := ⟨by rw [Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ]⟩
  refine ⟨hm,hR _ h ⟨(R.preserves step).measurable,?_⟩⟩
  rw [Measure.map_map (R.preserves step).measurable hm,
    Measure.map_congr (show R.act step ∘ π =ᵐ[ν] π ∘ T from he.mono fun _ h => h.symm),
    ← Measure.map_map hm hT.measurable,hT.map_eq]

theorem unique_skew {a b : C1} {g : C(C1,ℝ)} {θ : C1 → C1} {P : ℕ → ℕ}
    (h : HitsBoxes P a b) (hm : Measurable θ)
    (he : ∀ᵐ x ∂m, θ (x+a) - θ x = (2:ℕ) • wrap (g x))
    (hk : Kronecker (rotor a b g) (bottom a b) (quotient θ)) :
    UniqueLaw (rotor a b g) := by
  intro ν hν hf
  have hp : MeasurePreserving Prod.fst ν m := by
    refine pushed_unique measurable_fst hf (first_unique h) (.of_forall fun p => ?_)
    rw [rotor_step,rotate]
    exact add_comm _ _
  have hq : MeasurePreserving (quotient θ) ν area :=
    pushed_unique (quotient_meas hm) hf (bottom_unique h) (intertwine he hp)
  exact (hk.ergodic (bottom_unique h).ergodic).eq_of_absolutelyContinuous hf (lift_ac hm hq)
end Witness.Torus
