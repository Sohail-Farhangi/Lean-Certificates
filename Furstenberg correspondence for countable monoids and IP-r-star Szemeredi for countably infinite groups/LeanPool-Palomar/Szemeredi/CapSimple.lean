module

public import Szemeredi.CapRotations

/-!
# Simplicity of the rotation group

In fact no closedness is needed. From an element of a normal subgroup
moving the pole through angle t, one obtains a rotation of angle 2t by
conjugating by a half turn and cancelling a residual axial rotation.
Products of conjugates give all sufficiently small angles.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace Szemeredi.Cap

local notation "X" => rot 0
local notation "Z" => rot 1

/-- The cyclic change of axes which takes the positive z-axis to the positive x-axis. -/
def cycle : Lin where
  toFun p := (p.2.2,p.1,p.2.1)
  invFun p := (p.2.1,p.2.2,p.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem cycle_proper : Proper cycle := by
  constructor
  · intro p q
    change dot (p.2.2,p.1,p.2.1) (q.2.2,q.1,q.2.1) = _
    unfold dot
    ring
  · intro p q r
    change triple (p.2.2,p.1,p.2.1) (q.2.2,q.1,q.2.1) (r.2.2,r.1,r.2.1) = _
    unfold triple
    ring

theorem cycle_conj (t : ℝ) : cycle * Z t * cycle⁻¹ = X t := rfl

theorem cycle_conj' (t : ℝ) : cycle⁻¹ * X t * (cycle⁻¹)⁻¹ = Z t := rfl

theorem x_half_turn (t u : ℝ) (hs : Real.sin t = 0) (hc : Real.cos t = -1) :
    X t * Z u = Z (-u) * X t := by
  apply ContinuousLinearEquiv.ext
  funext p
  change spin 0 t (spin 1 u p) = spin 1 (-u) (spin 0 t p)
  simp [spin,hs,hc]
  ring

theorem z_half_turn (t : ℝ) : Z Real.pi * X t = X (-t) * Z Real.pi := by
  apply ContinuousLinearEquiv.ext
  funext p
  change spin 1 Real.pi (spin 0 t p) = spin 0 (-t) (spin 1 Real.pi p)
  simp [spin]
  ring

theorem z_commute (u v : ℝ) : Z u * Z v = Z v * Z u := by
  rw [← rot_add,add_comm,rot_add]

theorem north_formula (t : ℝ) : X t north.val = (Real.cos t,0,-Real.sin t) := by
  change spin 0 t north.val = _
  simp [spin,north]

theorem z_north (t : ℝ) : Z t north.val = north.val :=
  congrArg Subtype.val (turn_z_north t)

/-- Normality relative to the ambient rotation group. -/
def NormalInRotations (K : Subgroup Lin) : Prop :=
  ∀ T ∈ K, ∀ R, Proper R → R * T * R⁻¹ ∈ K

variable {K : Subgroup Lin}

theorem moving_pole (hproper : ∀ T ∈ K, Proper T) (h : NormalInRotations K)
    (hne : K ≠ ⊥) : ∃ T ∈ K, T north.val ≠ north.val := by
  obtain ⟨U,hu⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hne
  by_cases he : U.val north.val = north.val
  · obtain ⟨t,ht⟩ := stabilizer (hproper _ U.property) he
    have hm := h _ U.property cycle cycle_proper
    rw [ht,cycle_conj] at hm
    refine ⟨X t,hm,fun hx => hu (Subtype.ext ?_)⟩
    rw [north_formula] at hx
    simp [north] at hx
    change U.val = 1
    rw [ht]
    apply basis_fixed (rot_proper 1 t) (z_north t)
    change spin 1 t east = east
    simp [east,spin,hx.1,hx.2]
  · exact ⟨_,U.property,he⟩

/-- The polar displacement can be put into the x-axis factor without
changing the normal subgroup. -/
theorem polar_factor (hproper : ∀ T ∈ K, Proper T) (h : NormalInRotations K)
    {T : Lin} (ht : T ∈ K) {t : ℝ} (hz : (T north.val).1 = Real.cos t) :
    ∃ v : ℝ, X t * Z v ∈ K := by
  let p : S := ⟨T north.val,((hproper T ht).norm _).trans north.property⟩
  have hp : height p = height (turn 0 t north) := by
    change (T north.val).1 = (X t north.val).1
    rw [hz,north_formula]
  obtain ⟨u,hu⟩ := same_height hp
  let U := Z u * T * (Z u)⁻¹
  have hm : U ∈ K := h _ ht _ (rot_proper _ _)
  have he : U north.val = X t north.val := by
    rw [show U = Z u * T * (Z u)⁻¹ from rfl,lin_mul,← rot_neg,z_north]
    exact congrArg Subtype.val hu
  have hf : ((X t)⁻¹ * U) north.val = north.val := by
    rw [lin_mul,he,← lin_mul,inv_mul_cancel,lin_one]
  obtain ⟨v,hv⟩ := stabilizer ((rot_proper 0 t).inv.mul (hproper _ hm)) hf
  exact ⟨v,by rw [← hv,mul_inv_cancel_left]; exact hm⟩

theorem double_displacement (h : NormalInRotations K) {t v : ℝ}
    (hm : X t * Z v ∈ K) : X (t+t) ∈ K := by
  have hu := h _ hm _ (rot_proper 1 Real.pi)
  rw [← mul_assoc (Z Real.pi) (X t),z_half_turn,mul_assoc (X (-t)) _ (Z v),
    z_commute,← mul_assoc,mul_inv_cancel_right] at hu
  have hh := K.mul_mem hm (K.inv_mem hu)
  rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right,← rot_neg,neg_neg,← rot_add] at hh
  exact hh

theorem flip_generates (h : NormalInRotations K) {t v : ℝ} (hm : X t * Z v ∈ K)
    (hs : Real.sin t = 0) (hc : Real.cos t = -1) (u : ℝ) : X u ∈ K := by
  let r := u/2
  have hu := h _ hm _ (rot_proper 1 r)
  rw [mul_assoc,← rot_neg,mul_assoc,z_commute,← mul_assoc (X t),
    x_half_turn _ _ hs hc,neg_neg,mul_assoc (Z r) (X t),← mul_assoc] at hu
  have hh := K.mul_mem hu (K.inv_mem hm)
  rw [mul_inv_cancel_right,← rot_add,show r+r = u by unfold r; ring] at hh
  have := h _ hh cycle cycle_proper
  rwa [cycle_conj] at this

theorem displacement_product (t v r : ℝ) :
    (((X t * Z v) * (Z r * (X t * Z v) * (Z r)⁻¹)) north.val).1 =
      Real.cos t ^ 2 - Real.cos (v+r) * Real.sin t ^ 2 := by
  simp only [lin_mul,← rot_neg,z_north]
  rw [← lin_mul (Z v),← rot_add,north_formula]
  change (spin 0 t (spin 1 (v+r) (Real.cos t,0,-Real.sin t))).1 = _
  simp [spin]
  ring

theorem nearby_displacement (hproper : ∀ T ∈ K, Proper T) (h : NormalInRotations K)
    {t v : ℝ} (hm : X t * Z v ∈ K) (hs : Real.sin t ≠ 0)
    (u : ℝ) (hu : 1-2*Real.sin t^2 < Real.cos u) : X (u+u) ∈ K := by
  have hpos : 0 < Real.sin t ^ 2 := sq_pos_of_ne_zero hs
  let a := (Real.cos t ^ 2 - Real.cos u) / Real.sin t ^ 2
  have ha : -1 ≤ a := by
    unfold a
    rw [le_div_iff₀ hpos]
    linarith [Real.cos_sq_add_sin_sq t,Real.cos_le_one u]
  have hb : a ≤ 1 := by
    unfold a
    rw [div_le_iff₀ hpos]
    linarith [Real.cos_sq_add_sin_sq t]
  let r := Real.arccos a - v
  have hy := K.mul_mem hm (h _ hm _ (rot_proper 1 r))
  have hz : (((X t * Z v) * (Z r * (X t * Z v) * (Z r)⁻¹)) north.val).1 = Real.cos u := by
    rw [displacement_product,show v+r = Real.arccos a by unfold r; ring,
      Real.cos_arccos ha hb]
    unfold a
    rw [div_mul_cancel₀ _ hpos.ne',sub_sub_cancel]
  obtain ⟨w,hw⟩ := polar_factor hproper h hy hz
  exact double_displacement h hw

theorem near_generates (hproper : ∀ T ∈ K, Proper T) (h : NormalInRotations K)
    {t v : ℝ} (hm : X t * Z v ∈ K) (hs : Real.sin t ≠ 0) (u : ℝ) : X u ∈ K := by
  have ht : Tendsto (fun n : ℕ => (u / 2) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hpos : 1-2*Real.sin t^2 < Real.cos 0 := by
    rw [Real.cos_zero]
    linarith [sq_pos_of_ne_zero hs]
  obtain ⟨n,hn,hcos⟩ := ((eventually_gt_atTop 0).and
    (((Real.continuous_cos.tendsto _).comp ht).eventually (lt_mem_nhds hpos))).exists
  let d := (u/2) / (n : ℝ)
  have hx := nearby_displacement hproper h hm hs d hcos
  have hy := K.pow_mem hx n
  rw [← zpow_natCast,← rot_zsmul,zsmul_eq_mul,Int.cast_natCast,
    mul_add,show (n : ℝ)*d = u/2 from mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),
    show u/2+u/2=u by ring] at hy
  exact hy

/-- Any nontrivial subgroup of rotations invariant under all rotation
conjugacies is the entire rotation group. -/
theorem simplicity (hproper : ∀ T ∈ K, Proper T) (h : NormalInRotations K)
    (hne : K ≠ ⊥) {U : Lin} (hu : Proper U) : U ∈ K := by
  obtain ⟨T,ht,hmove⟩ := moving_pole hproper h hne
  obtain ⟨a,t,b,he⟩ := euler (hproper _ ht)
  have hz : (T north.val).1 = Real.cos t := by
    rw [he,lin_mul,lin_mul,z_north,north_formula]
    rfl
  obtain ⟨v,hv⟩ := polar_factor hproper h ht hz
  have hx : ∀ u, X u ∈ K := by
    by_cases hs : Real.sin t = 0
    · have hc : Real.cos t ^ 2 = 1 := by simpa [hs] using Real.cos_sq_add_sin_sq t
      rcases sq_eq_one_iff.mp hc with hc|hc
      · exfalso
        apply hmove
        rw [he,lin_mul,lin_mul,z_north,north_formula,hc,hs,neg_zero]
        exact z_north a
      exact flip_generates h hv hs hc
    exact near_generates hproper h hv hs
  have hZ (u : ℝ) : Z u ∈ K := by
    have hh := h _ (hx u) _ cycle_proper.inv
    rwa [cycle_conj'] at hh
  obtain ⟨u,r,w,hw⟩ := euler hu
  rw [hw]
  exact K.mul_mem (hZ u) (K.mul_mem (hx r) (hZ w))

end Szemeredi.Cap
