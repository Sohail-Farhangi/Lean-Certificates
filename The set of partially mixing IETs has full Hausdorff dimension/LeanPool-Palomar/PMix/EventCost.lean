module

public import PMix.Turn
public import PMix.Mismatch
public import PMix.Event

/-! # The spectral cost of disagreement for an indicator -/
@[expose] public section
noncomputable section
open Finset PMix.Tower MeasureTheory Mixing
open scoped Classical InnerProductSpace
namespace PMix.Motion


open PMix.Cuts

def flag (E : Set ℝ) := E.indicator (fun _ ↦ (1:ℝ))

variable {k : ℕ} (π : Equiv.Perm (Fin k)) {x : Fin k → ℝ} (hx : Normalized x)
    {E : Set ℝ}

theorem pull_event (he : MeasurableSet E) (j : ℕ) :
    rep π hx (step j) (event E) = event ((exchange π x)^[j] ⁻¹' E) := by
  apply Lp.ext
  have hp := (exchange_preserves π hx).iterate j
  filter_upwards [rep_apply π hx j (event E),hp.quasiMeasurePreserving.ae (event_ae he),
    event_ae (he.preimage hp.measurable)] with t h₁ h₂ h₃
  rw [h₁,Function.comp_apply,h₂,h₃]
  simp [Set.indicator]

theorem fail_eq (T : ℝ → ℝ) (j : ℕ) :
    failAt T (flag E) j = (T^[j] ⁻¹' E \ E) ∪ (E \ T^[j] ⁻¹' E) := by
  ext z
  by_cases h : z ∈ E <;> by_cases h' : T^[j] z ∈ E <;> simp [failAt,flag,h,h']

theorem fail_cost (he : MeasurableSet E) (j : ℕ) :
    ‖rep π hx (up j) (event E) - event E‖^2 =
      μ.real (failAt (exchange π x) (flag E) j) := by
  let T := (exchange π x)^[j]
  have ht : MeasurableSet (T ⁻¹' E) := he.preimage ((exchange_preserves π hx).iterate j).measurable
  have hd : Disjoint (T ⁻¹' E \ E) (E \ T ⁻¹' E) := Set.disjoint_left.mpr fun _ hy hz ↦ hy.2 hz.1
  rw [fail_eq,measureReal_union hd (he.diff ht),← (rep π hx (step j)).norm_map
    (rep π hx (up j) (event E) - event E),map_sub,up,map_inv]
  change ‖rep π hx (step j) ((rep π hx (step j)).symm (event E)) -
    rep π hx (step j) (event E)‖^2 = _
  rw [LinearIsometryEquiv.apply_symm_apply,pull_event π hx he,norm_sub_sq (𝕜:=ℂ),
    event_pair he ht,event_energy he,event_energy ht,RCLike.re_to_complex,Complex.ofReal_re]
  have h₁ := measureReal_inter_add_sdiff (μ:=μ) (s:=T ⁻¹' E) he
  have h₂ := measureReal_inter_add_sdiff (μ:=μ) (s:=E) ht
  rw [Set.inter_comm] at h₁
  unfold T at *
  linarith only [h₁,h₂]

end PMix.Motion
