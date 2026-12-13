module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Data.ZMod.Basic

/-! # The rotations and the unit sphere

Coordinates are stored in the order (z,x,y) to make horizontal slices
ordinary product-measure sections. Every matrix formula below is written
in terms of the usual Cartesian coordinates.
-/
@[expose] public section
noncomputable section
open Set
open FreeGroup (of)
namespace Szemeredi.Cap

abbrev F := FreeGroup (Fin 2)
abbrev Plane := ℝ × ℝ
abbrev Vec := ℝ × Plane
abbrev Lin := Vec ≃L[ℝ] Vec

def dot (p q : Vec) := p.2.1 * q.2.1 + p.2.2 * q.2.2 + p.1 * q.1
def sqN (p : Vec) := p.2.1^2 + p.2.2^2 + p.1^2
def rad (p : Vec) := Real.sqrt (sqN p)

theorem dot_self (p : Vec) : dot p p = sqN p := by simp [dot,sqN,sq]
theorem dot_symm (p q : Vec) : dot p q = dot q p := by unfold dot; ring

theorem sqN_nonneg (p : Vec) : 0 ≤ sqN p := by unfold sqN; positivity
theorem rad_sq (p : Vec) : rad p ^ 2 = sqN p := Real.sq_sqrt (sqN_nonneg _)

theorem sqN_cont : Continuous sqN := by unfold sqN; fun_prop
theorem rad_cont : Continuous rad := sqN_cont.sqrt

theorem square_coords {p : Vec} (h : sqN p ≤ 1) :
    p.1^2 ≤ 1 ∧ p.2.1^2 ≤ 1 ∧ p.2.2^2 ≤ 1 := by
  unfold sqN at h
  exact ⟨by nlinarith [sq_nonneg p.2.1,sq_nonneg p.2.2],
    by nlinarith [sq_nonneg p.1,sq_nonneg p.2.2],
    by nlinarith [sq_nonneg p.1,sq_nonneg p.2.1]⟩

theorem bounds {z : ℝ} (h : z^2 ≤ 1) : -1 ≤ z ∧ z ≤ 1 :=
  ⟨by nlinarith [sq_nonneg (z+1)],by nlinarith [sq_nonneg (z-1)]⟩

theorem box {p : Vec} (h : sqN p ≤ 1) :
    p ∈ Set.Icc ((-1,-1,-1) : Vec) (1,1,1) := by
  obtain ⟨hz,hx,hy⟩ := square_coords h
  exact ⟨⟨(bounds hz).1,(bounds hx).1,(bounds hy).1⟩,
    ⟨(bounds hz).2,(bounds hx).2,(bounds hy).2⟩⟩

abbrev S := {p : Vec // sqN p = 1}

instance compactSphere : CompactSpace S := isCompact_iff_compactSpace.mp
  (isCompact_Icc.of_isClosed_subset (isClosed_eq sqN_cont continuous_const)
    (fun _ h => box (le_of_eq h)))

def north : S := ⟨(1,0,0),by norm_num [sqN]⟩
def height (p : S) := p.val.1
def cap (c : ℝ) : Set S := {p | c < height p}

theorem height_cont : Continuous height := continuous_fst.comp continuous_subtype_val
theorem cap_open (c : ℝ) : IsOpen (cap c) := isOpen_lt continuous_const height_cont
theorem height_bounds (p : S) : height p ∈ Icc (-1 : ℝ) 1 :=
  bounds (square_coords p.property.le).1

theorem dot_north (p : S) : dot north.val p.val = height p := by
  simp [dot,north,height]

def spin (i : Fin 2) (t : ℝ) (p : Vec) : Vec :=
  if i = 0 then
    (Real.sin t * p.2.2 + Real.cos t * p.1,
      p.2.1, Real.cos t * p.2.2 - Real.sin t * p.1)
  else
    (p.1, Real.cos t * p.2.1 - Real.sin t * p.2.2,
      Real.sin t * p.2.1 + Real.cos t * p.2.2)

theorem spin_zero (i : Fin 2) (p : Vec) : spin i 0 p = p := by
  unfold spin
  split <;> simp

theorem spin_add (i : Fin 2) (t u : ℝ) (p : Vec) :
    spin i (t+u) p = spin i t (spin i u p) := by
  by_cases h : i = 0 <;>
    simp [spin,h,Real.cos_add,Real.sin_add,Prod.ext_iff] <;> constructor <;> ring

theorem spin_cont (i : Fin 2) (t : ℝ) : Continuous (spin i t) := by
  unfold spin
  by_cases h : i = 0 <;> simp only [h,↓reduceIte] <;> fun_prop

theorem spin_angle (i : Fin 2) (p : Vec) : Continuous (fun t => spin i t p) := by
  by_cases h : i = 0 <;> simp only [spin,h,↓reduceIte] <;> fun_prop

def rot (i : Fin 2) (t : ℝ) : Lin where
  toFun := spin i t
  invFun := spin i (-t)
  map_add' := by
    intro p q
    by_cases h : i = 0 <;> simp [spin,h,Prod.ext_iff] <;> constructor <;> ring
  map_smul' := by
    intro r p
    by_cases h : i = 0 <;> simp [spin,h,Prod.ext_iff] <;> constructor <;> ring
  left_inv := fun p => by rw [← spin_add,neg_add_cancel,spin_zero]
  right_inv := fun p => by rw [← spin_add,add_neg_cancel,spin_zero]
  continuous_toFun := spin_cont _ _
  continuous_invFun := spin_cont _ _

theorem lin_mul (T U : Lin) (p : Vec) : (T * U) p = T (U p) := rfl
theorem lin_one (p : Vec) : (1 : Lin) p = p := rfl

theorem rot_zero (i : Fin 2) : rot i 0 = 1 :=
  ContinuousLinearEquiv.ext (funext (spin_zero i))

theorem rot_add (i : Fin 2) (t u : ℝ) : rot i (t+u) = rot i t * rot i u :=
  ContinuousLinearEquiv.ext (funext (spin_add i t u))

theorem rot_neg (i : Fin 2) (t : ℝ) : rot i (-t) = (rot i t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← rot_add,neg_add_cancel,rot_zero]

theorem rot_zsmul (i : Fin 2) (t : ℝ) (n : ℤ) : rot i (n • t) = rot i t ^ n := by
  induction n using Int.induction_on with
  | zero => simp [rot_zero]
  | succ n ih => rw [add_smul,one_smul,rot_add,ih,zpow_add,zpow_one]
  | pred n ih => rw [sub_smul,one_smul,sub_eq_add_neg,rot_add,ih,rot_neg,
    zpow_sub,zpow_one]

theorem rot_dot (i : Fin 2) (t : ℝ) (p q : Vec) :
    dot (rot i t p) (rot i t q) = dot p q := by
  change dot (spin i t p) (spin i t q) = _
  by_cases h : i = 0
  · calc
      _ = p.2.1*q.2.1 + (Real.cos t^2 + Real.sin t^2)*(p.2.2*q.2.2 + p.1*q.1) := by
        simp only [spin,dot,h,↓reduceIte]
        ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq]; unfold dot; ring
  · calc
      _ = (Real.cos t^2 + Real.sin t^2)*(p.2.1*q.2.1 + p.2.2*q.2.2) + p.1*q.1 := by
        simp only [spin,dot,h,↓reduceIte]
        ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq]; unfold dot; ring

def gamma := Real.arccos (3/5)

theorem cos_gamma : Real.cos gamma = 3/5 := Real.cos_arccos (by norm_num) (by norm_num)
theorem sin_gamma : Real.sin gamma = 4/5 := by
  rw [gamma,Real.sin_arccos,Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
  norm_num

def rho : F →* Lin := FreeGroup.lift (fun i => rot i gamma)

theorem rho_of (i : Fin 2) : rho (of i) = rot i gamma := FreeGroup.lift_apply_of

theorem rho_a (x y z : ℝ) :
    rho (of 0) (z,x,y) = (4/5*y + 3/5*z, x, 3/5*y - 4/5*z) := by
  rw [rho_of]
  change spin 0 gamma (z,x,y) = _
  simp [spin,cos_gamma,sin_gamma]

theorem rho_b (x y z : ℝ) :
    rho (of 1) (z,x,y) = (z, 3/5*x - 4/5*y, 4/5*x + 3/5*y) := by
  rw [rho_of]
  change spin 1 gamma (z,x,y) = _
  simp [spin,cos_gamma,sin_gamma]

theorem rho_dot (g : F) (p q : Vec) : dot (rho g p) (rho g q) = dot p q := by
  induction g using FreeGroup.induction_on generalizing p q with
  | one => rw [map_one,lin_one,lin_one]
  | of i => rw [rho_of]; exact rot_dot _ _ _ _
  | inv_of i _ => rw [map_inv,rho_of,← rot_neg]; exact rot_dot _ _ _ _
  | mul g h hg hh => rw [map_mul,lin_mul,lin_mul,hg,hh]

theorem rho_sqN (g : F) (p : Vec) : sqN (rho g p) = sqN p := by
  rw [← dot_self,rho_dot,dot_self]

def act (g : F) (p : S) : S := ⟨rho g p.val,(rho_sqN _ _).trans p.property⟩

theorem act_cont (g : F) : Continuous (act g) :=
  ((rho g).continuous.comp continuous_subtype_val).subtype_mk _

theorem act_one (p : S) : act 1 p = p :=
  Subtype.ext (by simp [act,lin_one])

theorem act_mul (g h : F) (p : S) : act (g*h) p = act g (act h p) :=
  Subtype.ext (by simp [act,lin_mul])

theorem act_height (g : F) (p : S) :
    height (act g p) = dot (act g⁻¹ north).val p.val := by
  rw [← dot_north,← rho_dot g (act g⁻¹ north).val]
  change dot north.val (rho g p.val) = dot (rho g (rho g⁻¹ north.val)) _
  rw [← lin_mul,← map_mul,mul_inv_cancel,map_one,lin_one]

def B (c : ℝ) : Set F := {g | act g north ∈ cap c}

end Szemeredi.Cap
