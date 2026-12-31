module

public import PMix.FlagMoment

/-! # Affine lines: an exact transverse height in the wedge norm -/
@[expose] public section
noncomputable section
open Matrix PMix.Wedge PMix.Tree
open scoped Matrix
namespace PMix.Window

variable {k : ℕ} {h z : Row k} {δ θ : ℝ} {M : Square k}

structure Direction (δ : ℝ) (h : Row k) : Prop where
  nonneg : ∀ i, 0 ≤ h i
  pos : 0 < total h
  spread : Spread h δ

def altitude (h z : Row k) : ℝ := ‖cross h z‖ / total h

def cost (θ : ℝ) (h z : Row k) := altitude h z ^ (-θ)

theorem Direction.image (hh : Direction δ h) (hm : Admissible δ M) :
    Direction δ (h ᵥ* M) :=
  ⟨hm.nonneg.vec hh.nonneg,hh.pos.trans_le (hm.inc hh.nonneg),hm.inside _ hh.nonneg hh.spread⟩

theorem Direction.alt_nonneg (hh : Direction δ h) (z : Row k) : 0 ≤ altitude h z :=
  div_nonneg (norm_nonneg _) hh.pos.le

theorem Direction.cost_nonneg (hh : Direction δ h) (θ : ℝ) (z : Row k) : 0 ≤ cost θ h z :=
  Real.rpow_nonneg (hh.alt_nonneg z) _

theorem Direction.center_bound (hh : Direction δ h) (z : Row k) :
    ‖center h z‖ ≤ k * altitude h z := by
  rw [altitude,← mul_div_assoc]
  exact bound_center hh.pos _

theorem Direction.at_most (hh : Direction δ h) (t : ℝ) (z : Row k) :
    altitude h z ≤ 2 * ‖z - t • h‖ := by
  rw [altitude,div_le_iff₀ hh.pos,← cross_sub_smul h z t]
  refine (bound_cross _ _).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left (norm_total hh.nonneg) (by positivity)

theorem Direction.scale (hh : Direction δ h) (z : Row k) :
    (total h)⁻¹ * (altitude h z)⁻¹ = ‖cross h z‖⁻¹ := by
  have ht := hh.pos
  unfold altitude
  rw [inv_div,← mul_div_assoc,inv_mul_cancel₀ ht.ne',one_div]

def lineFlag (hh : Direction δ h) (hz : 0 < altitude h z) : Flag k δ := by
  have ht := hh.pos
  refine ⟨⟨(total h)⁻¹ • h,(altitude h z)⁻¹ • center h z⟩,⟨?_,?_,?_,?_⟩,?_⟩
  · exact fun i ↦ mul_nonneg (inv_pos.mpr ht).le (hh.nonneg i)
  · rw [total_smul,inv_mul_cancel₀ ht.ne']
  · intro i
    rw [total_smul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hh.spread i) (inv_pos.mpr ht).le
  · have hn : 0 < ‖cross h z‖ := (div_pos_iff_of_pos_right ht).mp hz
    rw [center,cross_scale,hh.scale z,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  · rw [total_smul,center_zero ht,mul_zero]

end PMix.Window
