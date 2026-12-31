module

public import PMix.HullEnergy

/-! # Near-minimizing twisted averages are close in mean -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


namespace Hull

variable {I : Type*} {S : I → X → X} {W : I → X → ℂ} {u f g : X → ℂ}


variable [IsProbabilityMeasure m] {n : ℕ} (a : Admissible m S W u)
include a

theorem Near.gap (hf : Near m S W u n f) (hg : Near m S W u n g) :
    ∫ x, ‖f x - g x‖ ∂m ≤ 3 * toll n := by
  let d := toll n
  have hd : 0 < d := toll_pos n
  have h := hf.avg.half hg.avg
  have hp (x) : (2*d)*‖f x-g x‖ + 4*‖(f x+g x)/2‖^2 ≤
      2*‖f x‖^2 + 2*‖g x‖^2 + d^2 := by
    rw [norm_div,Complex.norm_ofNat]
    nlinarith only [sq_nonneg (d - ‖f x-g x‖),parallelogram_law_with_norm ℂ (f x) (g x)]
  have hi := (((hf.avg.integrable a).sub (hg.avg.integrable a)).norm.const_mul (2*d))
  have hj := (h.square a).const_mul 4
  have hk := (hf.avg.square a).const_mul 2
  have hl := (hg.avg.square a).const_mul 2
  have he := integral_mono (hi.add hj) ((hk.add hl).add (integrable_const (d^2))) hp
  rw [integral_add' hi hj,integral_add' (hk.add hl) (integrable_const _),integral_add' hk hl,
    integral_const,probReal_univ,one_smul] at he
  simp only [integral_const_mul,Pi.sub_apply] at he
  have hb := above (m := m) h
  have hx := hf.low
  have hy := hg.low
  unfold energy at hx hy hb
  change _ ≤ 3 * d
  change _ ≤ _ + d^2 at hx hy
  apply le_of_mul_le_mul_left _ hd
  nlinarith only [he,hb,hx,hy,sq_nonneg d]


end Hull
end PMix.Twist
