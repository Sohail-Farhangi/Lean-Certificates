module
public import Covers.Radix

/-! Changing the low phase modulo its period; at most one unit of phase error from below. -/
@[expose] public section
noncomputable section
namespace Katznelson.FourCopies

def phase (m w : ℤ) : UnitAddCircle := (((w:ℝ)/m:ℝ) : UnitAddCircle)

theorem low_phase {v w w' a m k c : ℤ} (hm : 0 < m) (hd : m ∣ v)
    (hw : w' = w + (a+c) - v*k) (hc : -1 ≤ c ∧ c ≤ 1) :
    dist (phase m w') (phase m w + phase m a) ≤ 1/(m:ℝ) := by
  obtain ⟨u,rfl⟩ := hd
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hr : |(c:ℝ)| ≤ 1 := abs_le.mpr (by exact_mod_cast hc)
  unfold phase
  rw [dist_eq_norm,← AddCircle.coe_add,← AddCircle.coe_sub,UnitAddCircle.norm_eq]
  refine (round_le _ (-(u*k))).trans ?_
  rw [hw]
  push_cast
  have e : ((w:ℝ)+(a+c)-m*u*k)/m-(w/m+a/m)- -(u*k) = (c:ℝ)/m := by
    field_simp
    ring
  rw [e,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right hr hp.le

end Katznelson.FourCopies
end
