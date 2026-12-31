module

public import PMix.TwistTests

/-! # Comparing two twisted equations in mean -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


open scoped ComplexConjugate

theorem unit_twist {a b f g u v : ℂ} (ha : ‖a‖ = 1) (hv : ‖v‖ = 1)
    (hf : a*u = f) (hg : b*v = g) :
    ‖a-b‖ ≤ ‖u-v‖+‖f-g‖ := by
  have he : (a-b)*v = a*(v-u)+(f-g) := by rw [← hf,← hg]; ring
  calc
    _ = ‖(a-b)*v‖ := by rw [norm_mul,hv,mul_one]
    _ ≤ ‖a*(v-u)‖+‖f-g‖ := by rw [he]; exact norm_add_le _ _
    _ = _ := by rw [norm_mul,ha,one_mul,norm_sub_rev v]

theorem twist_gap [IsFiniteMeasure m] {f g a b : X → ℂ}
    {S : X → X} (hs : MeasurePreserving S m m) (ha : IsPhase a) (hb : IsPhase b)
    (hf : IsPhase f) (hg : IsPhase g) (hi : ∀ᵐ x ∂m, a x * f (S x) = f x)
    (hj : ∀ᵐ x ∂m, b x * g (S x) = g x) :
    (∫ x, ‖a x-b x‖ ∂m) ≤ 2 * ∫ x, ‖f x-g x‖ ∂m := by
  have hl := ((hf.int (m:=m)).sub hg.int).norm
  have hh : Measurable (fun x ↦ ‖f x-g x‖) := (hf.1.sub hg.1).norm
  calc
    _ ≤ ∫ x, ‖f (S x)-g (S x)‖+‖f x-g x‖ ∂m := by
      refine integral_mono_ae (ha.int.sub hb.int).norm
        ((((hf.comp hs.measurable).int.sub (hg.comp hs.measurable).int).norm).add hl) ?_
      filter_upwards [hi,hj] with x hx hy
      exact unit_twist (ha.2 _) (hg.2 _) hx hy
    _ = _ := by
      have hk : Integrable (fun x ↦ ‖f (S x)-g (S x)‖) m :=
        ((hf.comp hs.measurable).int.sub (hg.comp hs.measurable).int).norm
      rw [integral_add hk (show Integrable (fun x ↦ ‖f x-g x‖) m from hl),
        ← integral_map hs.measurable.aemeasurable hh.aestronglyMeasurable,hs.map_eq,two_mul]

end PMix.Twist
