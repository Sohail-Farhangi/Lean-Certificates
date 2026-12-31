module

public import PMix.OrbitPowered
public import PMix.CutComparison
public import PMix.ObservationRational

/-! # Bootstrapping almost invariance of pair quotients to concentration on the surface -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


variable [IsProbabilityMeasure m] [IsProbabilityMeasure ν]

theorem Separated.ratio (h : Separated m ν)
    (hm : ∀ t, MeasurePreserving (T.together.move t) ν ν)
    (he : ErgodicLaw (fun t ↦ ⇑(T.together.move t)) ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ d > 0, ∀ f : X → ℂ, Measurable f → (∀ x, ‖f x‖ = 1) →
      (∀ t, variation ν T.together (pairPhase f) t ≤ d) →
      ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ diff (m.prod m) (fun x ↦ f x ^ k) < ε := by
  obtain ⟨b,hb,ht⟩ := h.compare hε
  obtain ⟨N,d,hd,hp⟩ := powered_constant (T:=T.together) hm he hb
  refine ⟨N,d,hd,?_⟩
  intro f hf hu hv
  obtain ⟨k,hk,hkn,hw⟩ := hp _ (mpairPhase hf) (pair_unit hu) hv
  refine ⟨k,hk,hkn,ht _ (hf.pow_const k) (fun x ↦ ?_) ?_⟩
  · rw [norm_pow,hu,one_pow]
  rwa [diff_power ν hu]

end PMix.Twist
