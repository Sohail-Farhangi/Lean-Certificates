module

public import PMix.CutIntegral
public import PMix.CutComplex
public import PMix.OrbitOuter

/-! # From concentration of independent samples to all measure-preserving shifts -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


variable {f : X → ℂ} [IsProbabilityMeasure m]

theorem center (hf : Measurable f) (hb : ∀ x, ‖f x‖ = 1) {ε : ℝ}
    (h : diff (m.prod m) f < ε) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (∫ x, ‖f x-c‖ ∂m) < ε := by
  have hi := (delta_int (ν:=m.prod m) hf (fun x ↦ (hb x).le)).norm
  have hh : (∫ y, ∫ x, ‖f x-f y‖ ∂m ∂m) < ε := (integral_prod_symm _ hi).symm.trans_lt h
  by_contra hn
  have hc : (∫ _ : X, ε ∂m) ≤ ∫ y, ∫ x, ‖f x-f y‖ ∂m ∂m :=
    integral_mono (integrable_const _) hi.integral_prod_right (fun y ↦
      le_of_not_gt fun h' ↦ hn ⟨f y,hb y,h'⟩)
  rw [integral_const,probReal_univ,one_smul] at hc
  exact hh.not_ge hc

theorem shift_bound (hf : Measurable f) (hb : ∀ x, ‖f x‖ = 1) {ε : ℝ}
    (h : diff (m.prod m) f < ε) (hm : ∀ t, MeasurePreserving (T.move t) m m) (t : ℝ) :
    variation m T f t < 2*ε := by
  obtain ⟨c,_,hc⟩ := center hf hb h
  have hi : Integrable f m := test_int hf (fun x ↦ (hb x).le)
  have hj : Integrable (fun x ↦ f (T.move t x)) m :=
    test_int (hf.comp (hm t).measurable) (fun x ↦ (hb _).le)
  have ht : (∫ x, ‖f (T.move t x)-c‖ ∂m) = ∫ x, ‖f x-c‖ ∂m := by
    have hu : Measurable (fun x ↦ ‖f x-c‖) := (hf.sub measurable_const).norm
    rw [← integral_map (hm t).measurable.aemeasurable hu.aestronglyMeasurable,(hm t).map_eq]
  have h₁ : Integrable (fun x ↦ ‖f (T.move t x)-c‖) m := (hj.sub (integrable_const c)).norm
  have h₂ : Integrable (fun x ↦ ‖f x-c‖) m := (hi.sub (integrable_const c)).norm
  have hl : variation m T f t ≤ ∫ x, ‖f (T.move t x)-c‖ + ‖f x-c‖ ∂m :=
    integral_mono (hj.sub hi).norm (h₁.add h₂) (fun x ↦ by
      simpa only [norm_sub_rev c (f x)] using
        norm_sub_le_norm_sub_add_norm_sub (f (T.move t x)) c (f x))
  rw [integral_add h₁ h₂,ht] at hl
  linarith

end PMix.Twist
