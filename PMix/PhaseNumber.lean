module

public import PMix.PhaseBook

/-! # Measurable recovery of a count vector from the roof value -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}

open Tower Period
open scoped ComplexConjugate Classical Matrix
variable {d : ℕ}


def number (r : Fin d → ℝ) := Function.invFun (coord r)

theorem number_eq {r : Fin d → ℝ} (h : Function.Injective (coord r)) (c : Count d) :
    number r (coord r c) = c := Function.leftInverse_invFun h c

theorem number_spec {r : Fin d → ℝ} {y : ℝ} (h : ∃ c, coord r c = y) :
    coord r (number r y) = y := Function.invFun_eq h

theorem number_zero {r : Fin d → ℝ} (h : Function.Injective (coord r)) :
    number r 0 = 0 := by simpa only [map_zero] using number_eq h 0

theorem mcoord {r : X → Fin d → ℝ} (hr : Measurable r) (c : Count d) :
    Measurable (fun x ↦ coord (r x) c) := by
  change Measurable (fun x ↦ ∑ i, c i • r x i)
  simp only [zsmul_eq_mul]
  exact Finset.measurable_fun_sum _ fun i _ ↦
    measurable_const.mul ((measurable_pi_apply i).comp hr)

theorem mnumber {r : X → Fin d → ℝ} {y : X → ℝ}
    (hr : Measurable r) (hy : Measurable y)
    (hu : ∀ x, Function.Injective (coord (r x)))
    (hi : ∀ x, ∃ c, coord (r x) c = y x) :
    Measurable (fun x ↦ number (r x) (y x)) := by
  refine measurable_to_countable' fun c ↦ ?_
  have he : (fun x ↦ number (r x) (y x)) ⁻¹' {c} = {x | coord (r x) c = y x} := by
    ext x
    change number (r x) (y x) = c ↔ coord (r x) c = y x
    rw [← (hu x).eq_iff,number_spec (hi x)]
    exact eq_comm
  rw [he]
  exact measurableSet_eq_fun (mcoord hr _) hy

theorem mread {z : X → Book d} {c : X → Count d} (hz : Measurable z) (hc : Measurable c) :
    Measurable (fun x ↦ z x (c x)) := by
  have h : Measurable (fun p : Book d × Count d ↦ p.1 p.2) :=
    measurable_from_prod_countable_left (fun i ↦ measurable_pi_apply i)
  exact h.comp (hz.prodMk hc)

end PMix.Twist
