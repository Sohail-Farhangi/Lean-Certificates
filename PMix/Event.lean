module

public import PMix.Pull
public import PMix.Consequences

/-! # Indicators in the probability Hilbert space -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Classical InnerProductSpace
namespace PMix.Motion

def event (S : Set ℝ) : V :=
  if h : MeasurableSet S then indicatorConstLp 2 h (measure_ne_top μ S) (1:ℂ) else 0

variable {S T : Set ℝ}

theorem event_ae (hs : MeasurableSet S) :
    (event S : ℝ → ℂ) =ᵐ[μ] S.indicator (fun _ ↦ (1:ℂ)) := by
  rw [event,dite_eq_left hs]
  exact indicatorConstLp_coeFn

theorem event_pair (hs : MeasurableSet S) (ht : MeasurableSet T) :
    ⟪event S,event T⟫_ℂ = μ.real (S ∩ T) := by
  rw [event,event,dite_eq_left hs,dite_eq_left ht,L2.inner_indicatorConstLp_one_indicatorConstLp_one]
  rfl

theorem event_energy (hs : MeasurableSet S) : ‖event S‖^2 = μ.real S := by
  have he := event_pair hs hs
  rw [inter_self,inner_self_eq_norm_sq_to_K] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  exact he

theorem transport {k : ℕ} (π : Equiv.Perm (Fin k)) {x : Fin k → ℝ} (hx : Normalized x)
    (j : ℕ) (hs : MeasurableSet S) (ht : MeasurableSet T) (hh : S ⊆ Ico 0 1)
    (he : (exchange π x)^[j] '' S = T) :
    rep π hx (up j) (event S) = event T := by
  apply up_eq
  apply Lp.ext
  have hb := exchange_bijOn π hx
  have hi := hb.injOn.iterate hb.mapsTo j
  have hp := (exchange_preserves π hx).iterate j
  filter_upwards [rep_apply π hx j (event T),event_ae hs,
    hp.quasiMeasurePreserving.ae (event_ae ht),
    show ∀ᵐ t ∂μ, t ∈ Ico (0:ℝ) 1 from ae_restrict_mem measurableSet_Ico] with t h₁ h₂ h₃ h₄
  have hm : (exchange π x)^[j] t ∈ T ↔ t ∈ S := by
    rw [← he]
    constructor
    · rintro ⟨s,hs',he'⟩
      exact hi (hh hs') h₄ he' ▸ hs'
    exact fun h ↦ ⟨_,h,rfl⟩
  rw [h₁,Function.comp_apply,h₃,h₂]
  simp only [indicator,hm]

end PMix.Motion
