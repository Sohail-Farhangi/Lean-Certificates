module
public import Katznelson.Lift
public import Mathlib.Dynamics.Ergodic.Extreme

/-! The boundary of the simplex of invariant laws uses precisely Mathlib's
measure-theoretic definition of ergodicity of the generator. -/
@[expose] public section
noncomputable section
namespace Katznelson.System
open MeasureTheory Set Function Filter TopologicalSpace
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {T : System X} {μ : ProbabilityMeasure X}

omit [MeasurableSpace X] in
theorem invariant_set {A : Set X} (h : T 1 ⁻¹' A = A) (i : ℤ) : T i ⁻¹' A = A := by
  have hnat (n : ℕ) : T n ⁻¹' A = A := by
    induction n with
    | zero =>
      rw [Nat.cast_zero,show T 0 = id from funext T.zero,preimage_id]
    | succ n ih =>
      rw [Nat.cast_succ,add_comm,show T (1+n) = T 1 ∘ T n from funext (T.add _ _),
        preimage_comp,h,ih]
  rcases le_total 0 i with hi | hi
  · lift i to ℕ using hi
    exact hnat i
  have h' := hnat (-i).toNat
  rw [Int.toNat_of_nonneg (by omega)] at h'
  calc
    _ = T i ⁻¹' (T (-i) ⁻¹' A) := by rw [h']
    _ = _ := by rw [← preimage_comp,show T (-i) ∘ T i = id from funext (T.cancel i),preimage_id]

theorem ErgodicLaw.generator (h : T.ErgodicLaw μ) : Ergodic (T 1) (μ : Measure X) := by
  refine ⟨h.1 1,PreErgodic.of_preimage_eq (h.1 1).quasiMeasurePreserving ?_⟩
  intro A ha hi
  have ht := h.2 A ha (fun i => by rw [invariant_set hi i])
  rw [eventuallyEmptyOrUniv_iff']
  simpa using ht

theorem ergodic_iff [BorelSpace X] : T.ErgodicLaw μ ↔ Ergodic (T 1) (μ : Measure X) := by
  refine ⟨ErgodicLaw.generator,fun h => ⟨T.orbit_invariant
    (ProbabilityMeasure.toMeasure_injective h.toMeasurePreserving.map_eq),?_⟩⟩
  exact fun A ha hi => h.measure_self_or_compl_eq_zero ha.nullMeasurableSet (hi 1)

theorem ErgodicLaw.eq_of_ac {ν : ProbabilityMeasure X}
    (he : T.ErgodicLaw μ) (hi : T.InvariantLaw ν) (hac : (ν : Measure X) ≪ (μ : Measure X)) :
    ν = μ := by
  obtain ⟨c,hc⟩ := he.generator.eq_smul_of_absolutelyContinuous (hi 1) hac
  have h : (1 : ENNReal) = c := by
    simpa using congrArg (fun m : Measure X => m univ) hc
  rw [← h,one_smul] at hc
  exact ProbabilityMeasure.toMeasure_injective hc

end Katznelson.System
end
