module

public import PMix.HullDichotomy

/-! # Normalizing a nonzero twisted invariant on an ergodic component -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


namespace Hull

variable {I : Type*} {S : I → X → X} {W : I → X → ℂ} {u f g : X → ℂ}




theorem unit_fixed (he : ErgodicLaw S m) (hm : ∀ i, MeasurePreserving (S i) m m)
    (hw : ∀ i, IsPhase (W i)) (hf : Measurable f)
    (h : Fixed m S W f) (hn : ¬ (∀ᵐ x ∂m, f x = 0)) :
    ∃ g, IsPhase g ∧ Fixed m S W g := by
  have hi (i : I) : (fun x ↦ ‖f x‖) ∘ S i =ᵐ[m] fun x ↦ ‖f x‖ := by
    filter_upwards [h i] with x hx
    have ht := congrArg norm hx
    rw [act,norm_mul,(hw i).2,one_mul] at ht
    exact ht
  obtain ⟨c,hc⟩ := he.const_ae hf.norm hi
  have hp : 0 < c := by
    by_contra ho
    apply hn
    filter_upwards [hc] with x hx
    exact norm_le_zero_iff.mp (hx.le.trans (le_of_not_gt ho))
  let g : X → ℂ := fun x ↦ if ‖f x‖ = c then f x / (c:ℂ) else 1
  refine ⟨g,⟨Measurable.ite (measurableSet_eq_fun hf.norm measurable_const)
    (hf.div_const _) measurable_const,?_⟩,?_⟩
  · intro x
    unfold g
    split
    · rename_i hx
      rw [norm_div,hx,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_self hp.ne']
    exact norm_one
  intro i
  filter_upwards [hc,(hm i).quasiMeasurePreserving.ae hc,h i] with x hx hy hz
  change W i x * f (S i x) = f x at hz
  rw [act]
  unfold g
  rw [ite_eq_left hx,ite_eq_left hy,← mul_div_assoc,hz]

end Hull
end PMix.Twist
