module

public import Sharp.BooleanDual
public import Sharp.BooleanLaw
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The probability-preserving sign extension -/

@[expose] public section

noncomputable section
open Finset MeasureTheory

namespace Sharp

theorem flatBit_shift (a : Bit) (U : Set Bit) :
    flatLaw Bit ((fun b => b + a) ⁻¹' U) = flatLaw Bit U := by
  have hf : Function.Bijective (fun b => b + a) :=
    (Equiv.addRight a).bijective
  unfold flatLaw
  rw [Measure.smul_apply,Measure.smul_apply,Measure.count_apply (Set.toFinite _).measurableSet,
    Measure.count_apply (Set.toFinite _).measurableSet, Set.encard_preimage_of_bijective hf]

abbrev SignSpace := BoolDual × Bit

def signStep (g : BoolGroup) (z : SignSpace) : SignSpace :=
  (z.1, z.2 + pairBit g z.1)

theorem signStep_meas (g : BoolGroup) : Measurable (signStep g) :=
  measurable_fst.prodMk ((Measurable.of_discrete (f := fun b : Bit × Bit => b.1 + b.2)).comp
    (measurable_snd.prodMk ((pairBit_meas g).comp measurable_fst)))

def signLaw (ν : Measure BoolDual) : Measure SignSpace := ν.prod (flatLaw Bit)

variable (ν : Measure BoolDual)

instance signLaw_prob [IsProbabilityMeasure ν] : IsProbabilityMeasure (signLaw ν) := by
  unfold signLaw; infer_instance

theorem signStep_mp (g : BoolGroup) : MeasurePreserving (signStep g) (signLaw ν) (signLaw ν) := by
  refine ⟨signStep_meas g, ?_⟩
  ext U hU
  rw [Measure.map_apply (signStep_meas g) hU,signLaw,
    Measure.prod_apply (hU.preimage (signStep_meas g)), Measure.prod_apply hU]
  exact congrArg (fun f => ∫⁻ ω, f ω ∂ν)
    (funext fun ω => flatBit_shift (pairBit g ω) (Prod.mk ω ⁻¹' U))

def signAction : Action BoolGroup (signLaw ν) where
  T := signStep
  zero := fun x => by simp [signStep]
  add := fun g h x => by
    simp only [signStep,pairBit_add,Prod.mk.injEq,true_and]
    abel
  mp := signStep_mp ν

def spin (z : SignSpace) := sgn z.2

theorem spin_meas : Measurable spin :=
  (Measurable.of_discrete (f := sgn)).comp measurable_snd

theorem spin_square (x : SignSpace) : spin x * spin x = 1 := by
  rw [spin,← sgn_add,bit_double,sgn_zero]

theorem spin_product (g : BoolGroup) (x : SignSpace) :
    spin (signStep g x) * spin x = chi g x.1 := by
  have step : spin (signStep g x) = spin x * chi g x.1 := sgn_add _ _
  rw [step,mul_right_comm,spin_square,one_mul]

variable [IsProbabilityMeasure ν]

theorem spin_mean : (∫ z, spin z ∂signLaw ν) = 0 := by
  unfold signLaw spin
  rw [integral_fun_snd,flatLaw_integral,sum_bit]
  simp

theorem spin_corr (g : BoolGroup) :
    (∫ z, spin (signStep g z) * spin z ∂signLaw ν) = ∫ ω, chi g ω ∂ν := by
  simp only [spin_product,signLaw]
  rw [integral_fun_fst]
  simp

end Sharp
