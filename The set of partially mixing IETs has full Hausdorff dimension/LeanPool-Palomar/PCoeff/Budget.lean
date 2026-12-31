module

public import PCoeff.Data

/-! # Eventually the section satisfies the distortion squeeze -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

namespace Data
variable {ι X : Type*} {G : Gauge ι} {W : ℝ → Window ι X} (D : Data G W) {p q r u : ℝ}
include D


theorem budget :
    ∀ᶠ u in 𝓝[>] (0:ℝ), G.Affordable (W u).safe (W u).bad := by
  let r := (D.decay + 1)/2
  obtain ⟨ha,hb⟩ := D.decay_mem
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := by unfold r; linarith
  have hx : D.decay < r^2 := by
    unfold r
    nlinarith only [sq_pos_of_pos (sub_pos.mpr hb)]
  let t := D.decay/r^2
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := (div_lt_one (by positivity : 0 < r^2)).mpr hx
  have he : 0 < (1-t)/2 * (D.volume*r) :=
    mul_pos (half_pos (sub_pos.mpr ht')) (mul_pos D.vpos hr)
  filter_upwards [D.lower hr hr',D.band _ he] with u hl hu
  apply G.affordable_of_geometric hr D.vpos ht.le ht' hl
  have heq : r^2*t = D.decay := mul_div_cancel₀ _ (pow_ne_zero 2 hr.ne')
  simpa only [heq] using hu

theorem estimates : ∀ᶠ u in 𝓝[>] (0:ℝ),
    Strip (G.Z (W u).safe) (G.highZ (W u).allow) (2*G.K) G.a G.b G.z :=
  D.budget.mono fun u h ↦ G.strip (W u).test h

end Data
end Pressure
end PMix.Fixed
