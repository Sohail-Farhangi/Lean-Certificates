module

public import PCoeff.ShellRadius

/-! # A separated polar integral for the radial window -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Shell
open Radial Sector MeasureTheory.Measure Module
open scoped Matrix Classical
variable {k : ℕ} {s t : ℝ} {x y : Space k}
  {G F : Set (Space k × Space k)} {P Q : Space k × Space k → ℝ}
  {L M : Space k →ₗ[ℝ] ℝ} {H : Space k →ₗ[ℝ] Space k}
  {U V X Y : Set (Space k)} {m : ℝ}


theorem separate (hL : Patch L X) (hk : k ≠ 0) {f : Space k → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in Sector.cut L X 2, kernel (power L x) * f (dir L x)) =
      factor k * ∫⁻ x, f x ∂rays L X := by
  let _ := hL.small
  let g : Space k × ℝ → ℝ≥0∞ := fun z ↦ kernel z.2 * f z.1
  have hg : Measurable g :=
    (kernel_meas.comp measurable_snd).mul (hf.comp measurable_fst)
  change (∫⁻ x in Sector.cut L X 2, g (polar L x)) = _
  rw [← lintegral_map hg (polar_meas L),polar_law L hL.finite (by norm_num : (0:ℝ)<2) hk,
    lintegral_prod _ hg.aemeasurable,← lintegral_const_mul _ hf]
  apply lintegral_congr
  intro x
  exact lintegral_mul_const (μ:=bar ((2:ℝ)^k)) (f x) kernel_meas

end Shell
end PMix.Fixed
