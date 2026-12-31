module

public import PMix.Pull
public import PMix.PulseLaw
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! # A measurable coordinate in turns for the forward-time representation -/
@[expose] public section
noncomputable section
open PMix.Tower Mixing MeasureTheory Real
namespace PMix.Motion

theorem phase_fract (x : ℝ) : phase (Int.fract x) = phase x := by
  calc
    _ = phase (Int.fract x) * phase ⌊x⌋ := by simp
    _ = _ := by rw [← phase_add,Int.fract_add_floor]

theorem phase_arg {z : ℂ} (hz : ‖z‖ = 1) :
    phase (Int.fract (z.arg / (2*π))) = z := by
  have he := Complex.norm_mul_exp_arg_mul_I z
  rw [hz,Complex.ofReal_one,one_mul] at he
  rw [phase_fract,phase,mul_div_cancel₀ _ (by positivity),mul_comm,he]

theorem up_pow (j : ℕ) : up j = up 1 ^ j := by
  simp [up,step]
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.cast_succ,ofAdd_add,ih,pow_succ]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : IET.Time →* (H ≃ₗᵢ[ℂ] H))

def turn (z : RepresentationSpectrum U) :=
  Int.fract ((spectralCoefficient U (up 1) z).arg / (2*π))

theorem turn_mem (z : RepresentationSpectrum U) : turn U z ∈ Set.Ico 0 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem turn_meas : Measurable (turn U) :=
  measurable_fract.comp (((spectralCoefficient U (up 1)).continuous.measurable.carg).div_const _)

theorem turn_time (z : RepresentationSpectrum U) (j : ℕ) :
    spectralCoefficient U (up j) z = phase (turn U z * j) := by
  have h : phase (turn U z) = spectralCoefficient U (up 1) z := by
    apply phase_arg
    rw [spectralCoefficient_apply]
    exact Circle.norm_coe _
  rw [mul_comm (turn U z),← phase_pow,h,up_pow j,spectralCoefficient_apply,
    spectralCoefficient_apply,map_pow,Circle.coe_pow]

def law (f : H) := (vectorSpectralMeasure U f).map (turn U)

instance law_finite (f : H) : IsFiniteMeasure (law U f) := by
  unfold law
  infer_instance

theorem law_ae (f : H) : ∀ᵐ t ∂law U f, t ∈ Set.Ico (0:ℝ) 1 :=
  (ae_map_iff (turn_meas U).aemeasurable measurableSet_Ico).mpr
    (Filter.Eventually.of_forall (turn_mem U))

end PMix.Motion
