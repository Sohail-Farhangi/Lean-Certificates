module

public import PMix.SuspensionMotion

/-! # Measurability of the return index and the strip projection -/
@[expose] public section
noncomputable section
namespace PMix.RoofMap
open Set MeasureTheory
variable {A : Type*} [MeasurableSpace A] {R : RoofMap A}

structure Regular (R : RoofMap A) : Prop where
  fwd : Measurable R.base
  inv : Measurable R.base.symm
  height : Measurable R.roof

namespace Regular
variable (h : R.Regular)
include h

theorem strip : MeasurableSet R.strip :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (h.height.comp measurable_fst))

theorem step : Measurable R.deck :=
  (h.fwd.comp measurable_fst).prodMk (measurable_snd.sub (h.height.comp measurable_fst))

theorem back : Measurable R.deck.symm :=
  (h.inv.comp measurable_fst).prodMk
    (measurable_snd.add (h.height.comp (h.inv.comp measurable_fst)))

theorem apply (n : ℤ) : Measurable (R.deck ^ n : Equiv.Perm (A × ℝ)) := by
  induction n using intSteps with
  | zero => rw [zpow_zero]; exact measurable_id
  | succ n ih =>
    rw [← show R.deck ∘ ⇑(R.deck^n) = ⇑(R.deck ^ (n+1)) from
      funext fun x ↦ (R.deck_succ x n).symm]
    exact h.step.comp ih
  | pred n ih =>
    rw [← show R.deck.symm ∘ ⇑(R.deck^n) = ⇑(R.deck ^ (n-1)) from
      funext fun x ↦ (R.deck_sub x _).symm]
    exact h.back.comp ih

theorem exponent : Measurable R.exponent := by
  refine measurable_to_countable' fun n ↦ ?_
  have hh : R.exponent ⁻¹' {n} = (R.deck ^ n) ⁻¹' R.strip := by
    ext p
    exact ⟨fun he ↦ (show R.exponent p = n from he) ▸ R.exp_spec p,fun hn ↦ R.exp_eq p hn⟩
  rw [hh]
  exact h.strip.preimage (h.apply _)

theorem project : Measurable R.project := by
  have hm : Measurable (fun w : (A × ℝ) × ℤ ↦ (R.deck ^ w.2) w.1) :=
    measurable_from_prod_countable_left fun n ↦ h.apply n
  exact (hm.comp (measurable_id.prodMk h.exponent)).subtype_mk

theorem move (s : ℝ) : Measurable (R.move s) := by
  have ht : Measurable (translate s : A × ℝ → A × ℝ) :=
    measurable_fst.prodMk (measurable_snd.add measurable_const)
  exact h.project.comp (ht.comp measurable_subtype_coe)

end Regular
end PMix.RoofMap
