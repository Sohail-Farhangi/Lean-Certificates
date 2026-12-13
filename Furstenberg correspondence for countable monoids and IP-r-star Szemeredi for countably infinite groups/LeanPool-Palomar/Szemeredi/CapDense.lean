module

public import Szemeredi.CapFaithful
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! # Dense rotations about each axis and a dense orbit on the sphere -/
@[expose] public section
noncomputable section
open Set
namespace Szemeredi.Cap

theorem rot_period (i : Fin 2) : rot i (2 * Real.pi) = 1 := by
  apply ContinuousLinearEquiv.ext
  funext p
  change spin i _ p = p
  by_cases h : i = 0 <;> simp [spin,h]

/-- Faithfulness gives the needed irrationality directly. -/
theorem irrational_angle : Irrational (gamma / (2 * Real.pi)) := by
  rintro ⟨r,hr⟩
  rw [Rat.cast_def] at hr
  have hn : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have he := (div_eq_div_iff hn (show 2 * Real.pi ≠ 0 by positivity)).mp hr
  have hh : (r.den : ℤ) • gamma = r.num • (2 * Real.pi) := by
    simp only [zsmul_eq_mul,Int.cast_natCast]
    exact (mul_comm _ _).trans he.symm
  have h : rho (FreeGroup.of 0 ^ r.den) = rho 1 := by
    rw [map_pow,rho_of,← zpow_natCast,← rot_zsmul,hh,rot_zsmul,rot_period,one_zpow,map_one]
  have h' := congrArg FreeGroup.norm (faithful h)
  rw [FreeGroup.norm_of_pow,FreeGroup.norm_one] at h'
  exact r.den_nz h'

def reachable (i : Fin 2) : AddSubgroup ℝ where
  carrier := {t | ∃ g, rho g = rot i t}
  zero_mem' := ⟨1,by rw [map_one,rot_zero]⟩
  add_mem' := by
    rintro t u ⟨g,hg⟩ ⟨h,hh⟩
    exact ⟨g*h,by rw [map_mul,hg,hh,rot_add]⟩
  neg_mem' := by
    rintro t ⟨g,hg⟩
    exact ⟨g⁻¹,by rw [map_inv,hg,rot_neg]⟩

theorem dense_axis (i : Fin 2) : Dense (reachable i : Set ℝ) := by
  refine (dense_addSubgroupClosure_pair_iff.mpr irrational_angle).mono ?_
  rw [SetLike.coe_subset_coe,AddSubgroup.closure_le,Set.pair_subset_iff]
  exact ⟨⟨FreeGroup.of i,rho_of i⟩,⟨1,by rw [map_one,rot_period]⟩⟩

theorem rot_sqN (i : Fin 2) (t : ℝ) (p : Vec) : sqN (rot i t p) = sqN p := by
  rw [← dot_self,rot_dot,dot_self]

def turn (i : Fin 2) (t : ℝ) (p : S) : S :=
  ⟨rot i t p.val,(rot_sqN _ _ _).trans p.property⟩

theorem turn_cont (i : Fin 2) (t : ℝ) : Continuous (turn i t) :=
  ((rot i t).continuous.comp continuous_subtype_val).subtype_mk _

theorem turn_angle (i : Fin 2) (p : S) : Continuous (fun t => turn i t p) :=
  (spin_angle i p.val).subtype_mk _

theorem turn_add (i : Fin 2) (t u : ℝ) (p : S) :
    turn i (t+u) p = turn i t (turn i u p) := by
  apply Subtype.ext
  exact spin_add _ _ _ _

theorem turn_z_height (t : ℝ) (p : S) : height (turn 1 t p) = height p := rfl

theorem turn_z_north (t : ℝ) : turn 1 t north = north := by
  apply Subtype.ext
  change spin 1 t north.val = north.val
  simp [spin,north]

/-- Resolve a pair of coordinates into an angle and a prescribed radius. -/
theorem angle (x y r : ℝ) (hr : 0 ≤ r) (he : x^2+y^2 = r^2) :
    ∃ t : ℝ, Real.cos t * r = x ∧ Real.sin t * r = y := by
  rcases hr.eq_or_lt with h|h
  · have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    exact ⟨0,by simp [← h,hx,hy]⟩
  have h₁ : (x/r)^2 + (y/r)^2 = 1 := by
    rw [div_pow,div_pow,← add_div,he,div_self (by positivity)]
  have h₂ := bounds (z := x/r) (by nlinarith [sq_nonneg (y/r)])
  have hc := Real.cos_arccos h₂.1 h₂.2
  have hs : Real.sin (Real.arccos (x/r)) = |y/r| := by
    rw [Real.sin_arccos,show 1-(x/r)^2 = (y/r)^2 from by linarith,Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 y with hy|hy
  · exact ⟨Real.arccos (x/r),by rw [hc,div_mul_cancel₀ _ h.ne'],
      by rw [hs,abs_of_nonneg (div_nonneg hy hr),div_mul_cancel₀ _ h.ne']⟩
  · exact ⟨-Real.arccos (x/r),by rw [Real.cos_neg,hc,div_mul_cancel₀ _ h.ne'],
      by rw [Real.sin_neg,hs,abs_of_neg (div_neg_of_neg_of_pos hy h),neg_neg,div_mul_cancel₀ _ h.ne']⟩

theorem polar (p : S) : ∃ u, turn 1 u (turn 0 (Real.arccos (height p)) north) = p := by
  let z := height p
  have h := height_bounds p
  have hc := Real.cos_arccos h.1 h.2
  have hn : 0 ≤ 1-z^2 := sub_nonneg.mpr (square_coords p.property.le).1
  have he : (-p.val.2.2)^2 + (p.val.2.1)^2 = (Real.sqrt (1-z^2))^2 := by
    rw [Real.sq_sqrt hn]
    have hs := p.property
    unfold sqN at hs
    unfold z height
    linarith
  obtain ⟨u,hu,hv⟩ := angle _ _ _ (Real.sqrt_nonneg _) he
  refine ⟨u,Subtype.ext ?_⟩
  change spin 1 u (spin 0 (Real.arccos (height p)) north.val) = p.val
  unfold z at hu hv
  unfold height at hc hu hv ⊢
  simp [spin,north,hc,Real.sin_arccos,mul_neg,hu,hv]

theorem same_height {p q : S} (h : height p = height q) : ∃ t, turn 1 t p = q := by
  obtain ⟨u,hu⟩ := polar p
  obtain ⟨v,hv⟩ := polar q
  rw [h] at hu
  exact ⟨v-u,by rw [← hu,← turn_add,sub_add_cancel,hv]⟩

theorem dense_orbit : DenseRange (fun g => act g north) := by
  let K := closure (range (fun g => act g north))
  have inv (g : F) (p : S) (hp : p ∈ K) : act g p ∈ K := by
    have hs : range (fun g => act g north) ⊆ act g ⁻¹' K := by
      rintro _ ⟨h,rfl⟩
      exact subset_closure ⟨g*h,act_mul g h north⟩
    exact closure_minimal hs (isClosed_closure.preimage (act_cont g)) hp
  have full (i : Fin 2) (t : ℝ) (p : S) (hp : p ∈ K) : turn i t p ∈ K := by
    have hs : (reachable i : Set ℝ) ⊆ (fun u => turn i u p) ⁻¹' K := by
      rintro u ⟨g,hg⟩
      have he : turn i u p = act g p := Subtype.ext (congrArg (fun T : Lin => T p.val) hg.symm)
      change turn i u p ∈ K
      rw [he]
      exact inv g p hp
    exact closure_minimal hs (isClosed_closure.preimage (turn_angle i p)) (dense_axis i t)
  intro p
  obtain ⟨u,hu⟩ := polar p
  have hn : north ∈ K := subset_closure ⟨1,act_one north⟩
  exact hu ▸ full 1 u _ (full 0 _ _ hn)

end Szemeredi.Cap
