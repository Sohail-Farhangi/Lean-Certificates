module

public import PCoeff.ShellFibre
public import PCoeff.ShellLift

/-! # Radial change in the vertical density -/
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


theorem at_height (Q : Patch M Y) (h : Positive X Y H m) (hk : k ≠ 0)
    (hg : MeasurableSet G) (hx : dir L x ∈ X) (hl : 1 < L x) :
    volume (shade M (sliceAt G (dir L x) ∩ Y) (east H x)) =
      kernel (power L x) * price M H Y G (dir L x) := by
  have hc := zero_lt_one.trans hl
  let U := sliceAt G (dir L x) ∩ Y
  have hU : MeasurableSet U := (slice_meas hg _).inter Q.meas
  have hp (y : Space k) : east H x y = L x * pairing H (dir L x) y :=
    (z_identity L (west H y) hc.ne').symm
  have hb (y) (hy : y ∈ U) : 0 < east H x y ∧ (east H x y)⁻¹ ≤ m⁻¹ := by
    have hh := h.bound _ hx _ hy.2
    have hm : m ≤ east H x y := (hp y).symm ▸
      hh.trans (le_mul_of_one_le_left (h.pos.le.trans hh) hl.le)
    exact ⟨h.pos.trans_le hm,inv_anti₀ h.pos hm⟩
  rw [shade_volume M (east H x) hk hU (Q.sub inter_subset_right hU).finite
    (inv_pos.mpr h.pos) hb,kernel,indicator_of_mem (show power L x ∈ Ioi (1:ℝ)
      from one_lt_pow₀ hl hk),price,← lintegral_const_mul _ (by unfold weight pairing; fun_prop)]
  apply lintegral_congr
  intro y
  rw [hp,mul_pow,mul_inv,ENNReal.ofReal_mul (by positivity)]
  rfl

end Shell
end PMix.Fixed
