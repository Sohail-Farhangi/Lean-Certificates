module

public import LightMixing.Disjointness
public import LightMixing.GaussianLaws
public import LightMixing.MildExample
public import LightMixing.ProperFactor
public import LightMixing.SharpExamples
public import LightMixing.SupportFactors
public import LightMixing.TwoPointExtensions
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Dynamics.Ergodic.AddCircleAdd
public import Mathlib.Dynamics.Ergodic.Function
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mixing.FMZSystems

@[expose] public section

/-! ## LightMixing.ExamplesInterval -/

/-! # The concrete interval and tower coordinates in Section 5 -/

section
noncomputable section

namespace LightMixing.Interval

open Set

/-- Translation formulas for the three-interval reversal on lengths a,b,c. -/
def reverseThree (a b c x : ℝ) : ℝ :=
  if x < a then x + (b+c) else if x < a+b then x + (c-a) else x - (a+b)

def rotate (L d x : ℝ) : ℝ := if x+d < L then x+d else x+d-L

/-- The first return to the interval of length b+c gives rotation by c-a
with the stated integer roof. -/
theorem reverseThree_induced (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hac : a < c)
    {x : ℝ} (hx : x ∈ Ico 0 (b+c)) :
    let T := reverseThree a b c
    let R := rotate (b+c) (c-a)
    R x ∈ Ico 0 (b+c) ∧
      (x < a → T x ∈ Ico (b+c) (a+b+c) ∧ T (T x) = R x) ∧
      (a ≤ x → T x = R x) := by
  rcases hx with ⟨hx,hy⟩
  dsimp [rotate, reverseThree]
  constructor
  · rw [mem_Ico]
    split <;> constructor <;> linarith
  constructor
  · intro h
    rw [ite_eq_left h, mem_Ico, ite_eq_right (show ¬ x+(b+c) < a by linarith),
      ite_eq_right (show ¬ x+(b+c) < a+b by linarith),
      ite_eq_left (show x+(c-a) < b+c by linarith)]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · intro h
    rw [ite_eq_right h.not_gt]
    split_ifs <;> linarith

theorem reverseThree_tail (a b c : ℝ) :
    reverseThree a b c '' (Ico 0 a) = Ico (b+c) (a+b+c) := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
    rw [reverseThree, ite_eq_left hx', mem_Ico]
    constructor <;> linarith
  · rintro ⟨hy,hy'⟩
    have hu : y - (b+c) < a := by linarith
    exact ⟨y-(b+c),⟨by linarith,hu⟩, by rw [reverseThree, ite_eq_left hu, sub_add_cancel]⟩

theorem reverseThree_equal (a b : ℝ) (hb : 0 < b)
    {x : ℝ} (hx : x ∈ Ico 0 (a+b+a)) :
    reverseThree a b a (reverseThree a b a x) = x := by
  rcases hx with ⟨hx,hy⟩
  unfold reverseThree
  split_ifs <;> linarith

/-- The circle of length a+2b+c, with rotation by b+c, also induces
the reversal itself, with successive return times 1,2,1. -/
theorem reverseThree_inducing_rotation (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) {x : ℝ} (hx : x ∈ Ico 0 (a+b+c)) :
    let R := rotate (a+2*b+c) (b+c)
    let T := reverseThree a b c
    T x ∈ Ico 0 (a+b+c) ∧
      (x ∈ Ico a (a+b) → R x ∈ Ico (a+b+c) (a+2*b+c) ∧ R (R x) = T x) ∧
      (x ∉ Ico a (a+b) → R x = T x) := by
  rcases hx with ⟨hx,hy⟩
  dsimp [rotate, reverseThree]
  constructor
  · rw [mem_Ico]
    split_ifs <;> constructor <;> linarith
  constructor
  · rintro ⟨h,h'⟩
    rw [ite_eq_left (show x+(b+c) < a+2*b+c by linarith), mem_Ico,
      ite_eq_right (show ¬ x+(b+c)+(b+c) < a+2*b+c by linarith),
      ite_eq_right h.not_gt, ite_eq_left h']
    exact ⟨⟨by linarith,by linarith⟩, by linarith⟩
  · intro h
    rw [mem_Ico] at h
    by_cases hx' : x < a
    · split_ifs <;> linarith
    · have hu : ¬ x < a+b := fun k ↦ h ⟨le_of_not_gt hx', k⟩
      split_ifs <;> linarith

/-- The five-interval exchange, written as five translations. -/
def exchange (α y : ℝ) : ℝ :=
  if y < 1/3 then y+α else if y < 4/3 then y+2/3 else
  if y < 5/3 then y+α-5/3 else if y < 7/3-α then y+α-4/3 else y+α-7/3

/-- The roof takes values 1,3,2 on successive thirds. -/
def roof (x : ℝ) : ℕ := if x < 1/3 then 1 else if x < 2/3 then 3 else 2

def tower : Set (ℝ × ℕ) := {z | z.1 ∈ Ico 0 1 ∧ z.2 < roof z.1}

def step (α : ℝ) (z : ℝ × ℕ) : ℝ × ℕ :=
  if z.2+1 < roof z.1 then (z.1,z.2+1) else (rotate 1 α z.1,0)

def coord (z : ℝ × ℕ) : ℝ := z.1 + 2*z.2/3

theorem tower_levels {x : ℝ} {i : ℕ} :
    (x,i) ∈ tower ↔ (i = 0 ∧ x ∈ Ico 0 1) ∨ (i = 1 ∧ x ∈ Ico (1/3) 1) ∨
      (i = 2 ∧ x ∈ Ico (1/3) (2/3)) := by
  simp only [tower, mem_ofPred_eq, mem_Ico, roof]
  split_ifs <;> constructor
  all_goals try
    rintro ⟨⟨hx,hy⟩,hi⟩
    interval_cases i <;> simp <;> constructor <;> linarith
  all_goals
    rintro (⟨rfl,hx,hy⟩ | ⟨rfl,hx,hy⟩ | ⟨rfl,hx,hy⟩) <;>
      norm_num <;> first | linarith | constructor <;> linarith

def decode (y : ℝ) : ℝ × ℕ :=
  if y < 1 then (y,0) else if y < 5/3 then (y-2/3,1) else (y-4/3,2)

theorem coord_bijective : BijOn coord tower (Ico 0 2) := by
  have hi : LeftInvOn decode coord tower := by
    rintro ⟨x,i⟩ h
    rcases tower_levels.mp h with (⟨rfl,hx,hy⟩ | ⟨rfl,hx,hy⟩ | ⟨rfl,hx,hy⟩) <;>
      norm_num [decode,coord] <;> split_ifs <;> first | rfl | linarith | (simp; linarith)
  refine ⟨?_,hi.injOn,?_⟩
  · rintro ⟨x,i⟩ h
    rcases tower_levels.mp h with (⟨rfl,hx,hy⟩ | ⟨rfl,hx,hy⟩ | ⟨rfl,hx,hy⟩) <;>
      norm_num [coord,mem_Ico] <;> constructor <;> linarith
  · rintro y ⟨hy,hy'⟩
    refine ⟨decode y,?_,?_⟩
    · unfold decode
      split_ifs <;> norm_num [tower_levels,mem_Ico] <;> constructor <;> linarith
    · unfold decode
      split_ifs <;> norm_num [coord]

set_option maxHeartbeats 650000 in
theorem coord_step {α : ℝ} (hα : 1/3 < α) (hα' : α < 2/3)
    {z : ℝ × ℕ} (hz : z ∈ tower) :
    coord (step α z) = exchange α (coord z) := by
  rcases z with ⟨x,i⟩
  rcases tower_levels.mp hz with (⟨rfl,hx,hy⟩ | ⟨rfl,hx,hy⟩ | ⟨rfl,hx,hy⟩)
  · by_cases h : x < 1/3
    · norm_num [step,roof,rotate,exchange,coord,h,show x+α < 1 by linarith]
    · by_cases h' : x < 2/3 <;>
        norm_num [step,roof,rotate,exchange,coord,h,h',show x < 4/3 by linarith]
  · have h : ¬ x < 1/3 := hx.not_gt
    have h' : ¬ x+2/3 < 1/3 := by linarith
    by_cases hl : x < 2/3
    · norm_num [step,roof,rotate,exchange,coord,h,h',hl,show x+2/3 < 4/3 by linarith]
      linarith
    · norm_num [step,roof,rotate,exchange,coord,h,h',hl,
        show ¬ x+2/3 < 4/3 by linarith,show x+2/3 < 5/3 by linarith,
        show ¬ x+α < 1 by linarith]
      linarith
  · have h : ¬ x < 1/3 := hx.not_gt
    by_cases hl : x+α < 1
    · norm_num [step,roof,rotate,exchange,coord,h,hy,hl]
      split_ifs <;> linarith
    · norm_num [step,roof,rotate,exchange,coord,h,hy,hl]
      split_ifs <;> linarith

end LightMixing.Interval
end
end

/-! ## LightMixing.ExamplesAngle -/

/-! # The quadratic rotation parameter of the five-interval exchange -/

section
noncomputable section

namespace LightMixing.Interval

open Real

def alpha : ℝ := (19 - √53) / 22
def beta : ℝ := (19 + √53) / 22

theorem sqrt_bounds : 7 < √53 ∧ √53 < 8 := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 53 by norm_num)
  have hp := Real.sqrt_nonneg 53
  constructor <;> nlinarith

/-- The positive continued-fraction tail after the two initial ones
satisfies t = 1/(7+t). -/
theorem alpha_continued_fraction :
    let t := (√53 - 7)/2
    0 < t ∧ t = 1/(7+t) ∧ alpha = 1/(1+1/(1+t)) := by
  dsimp [alpha]
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 53 by norm_num)
  have ht : 0 < (√53 - 7)/2 := by linarith [sqrt_bounds.1]
  refine ⟨ht, ?_, ?_⟩
  · rw [eq_div_iff (by linarith : 7 + (√53 - 7)/2 ≠ 0)]
    nlinarith
  · have hp : 0 < 1 + (√53 - 7)/2 := by linarith
    have hq : 0 < 1 + 1/(1 + (√53 - 7)/2) := add_pos one_pos (one_div_pos.mpr hp)
    rw [eq_div_iff hq.ne']
    have hd : 0 < 2 + (√53 - 7) := by linarith
    field_simp [hd.ne']
    nlinarith

theorem alpha_bounds : 1/3 < alpha ∧ alpha < 2/3 := by
  unfold alpha
  constructor <;> linarith [sqrt_bounds.1,sqrt_bounds.2]

theorem sqrt_irrational : Irrational (√53 : ℝ) := by
  simpa using (show Nat.Prime 53 by decide).irrational_sqrt

theorem alpha_irrational : Irrational alpha := by
  simpa [alpha] using (sqrt_irrational.natCast_sub 19).div_natCast (by decide : (22:ℕ) ≠ 0)

theorem beta_irrational : Irrational beta := by
  simpa [beta] using (sqrt_irrational.natCast_add 19).div_natCast (by decide : (22:ℕ) ≠ 0)

private theorem integer_product (k m : ℤ) (hm : m ≠ 0) :
    (1:ℝ) ≤ |(m*alpha - k) * (11*(m*beta - k))| := by
  have h₁ := sub_ne_zero.mpr ((alpha_irrational.intCast_mul hm).ne_int k)
  have h₂ := sub_ne_zero.mpr ((beta_irrational.intCast_mul hm).ne_int k)
  let z : ℤ := 7*m^2 - 19*m*k + 11*k^2
  have he : (m*alpha - k) * (11*(m*beta-k)) = (z : ℝ) := by
    dsimp [alpha,beta,z]
    push_cast
    linear_combination -(m:ℝ)^2 / 44 * Real.sq_sqrt (show (0:ℝ) ≤ 53 by norm_num)
  have hn : z ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero] at he
    exact (mul_ne_zero h₁ (mul_ne_zero (by norm_num) h₂)) he
  rw [he]
  exact_mod_cast (show 1 ≤ |z| from Int.add_one_le_of_lt (abs_pos.mpr hn))

/-- A uniform Diophantine estimate, including negative indices and all
integer choices for the nearest translate. -/
theorem alpha_separation (k m : ℤ) (hm : m ≠ 0) :
    (1:ℝ) ≤ 19 * |(m:ℝ)| * |m*alpha - k| := by
  have hm' : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast (show 1 ≤ |m| from Int.add_one_le_of_lt (abs_pos.mpr hm))
  by_cases hd : |m*alpha - k| ≤ 1
  · have hb : |11*(m*beta - k)| ≤ 19 * |(m:ℝ)| := by
      have eq : 11*(m*beta - k) = 11*(m*alpha - k) + m*√53 := by
        unfold beta alpha
        ring
      rw [eq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 11),abs_of_nonneg (Real.sqrt_nonneg 53)]
      linarith [mul_le_mul_of_nonneg_left sqrt_bounds.2.le (abs_nonneg (m:ℝ))]
    have hi := integer_product k m hm
    rw [abs_mul,mul_comm] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  · exact one_le_mul_of_one_le_of_one_le (by linarith) (le_of_not_ge hd)

/-- Separation modulo one of distinct translates of the third-grid
cuts with different time indices. -/
theorem thirds_separation (k b i : ℤ) (hi : i ≠ 0) :
    (1:ℝ) ≤ 171 * |(i:ℝ)| * |i*alpha - (b:ℝ)/3 - k| := by
  have h := alpha_separation (b+3*k) (3*i) (mul_ne_zero (by decide) hi)
  push_cast at h
  rw [show (3:ℝ) * i * alpha - (b + 3*k) = 3*(i*alpha - (b:ℝ)/3 - k) by ring,
    abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)] at h
  linarith

theorem exact_five_tower {z : ℝ × ℕ} (hz : z ∈ tower) :
    coord (step alpha z) = exchange alpha (coord z) :=
  coord_step alpha_bounds.1 alpha_bounds.2 hz

end LightMixing.Interval
end
end

/-! ## LightMixing.ExchangeGrid -/

/-! # Visit counts for rational grids -/

section

open Finset

namespace LightMixing.Exchange

noncomputable section

def phase (x a : ℝ) (i : ℕ) := Int.fract (x + i*a)

def slot (x a : ℝ) (q i : ℕ) := ⌊(q : ℝ) * phase x a i⌋.toNat

theorem slot_eq (x a : ℝ) (q i : ℕ) :
    (slot x a q i : ℤ) = ⌊(q : ℝ) * phase x a i⌋ :=
  Int.toNat_of_nonneg (Int.floor_nonneg.mpr
    (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)))

theorem slot_lt (x a : ℝ) {q : ℕ} (hq : 0 < q) (i : ℕ) : slot x a q i < q := by
  have : (slot x a q i : ℤ) < q := by
    rw [slot_eq,Int.floor_lt]
    push_cast
    exact mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _)
  exact_mod_cast this

theorem slot_formula (x : ℝ) (p : ℤ) (q : ℕ) (hq : 0 < q) (i : ℕ) :
    (slot x (p/q) q i : ℤ) =
      ⌊(q : ℝ)*x⌋ + i*p - q*⌊x + i*(p/q : ℝ)⌋ := by
  rw [slot_eq,phase,Int.fract]
  have h : (q : ℝ) * (x + i*(p/q : ℝ) - ↑⌊x + i*(p/q : ℝ)⌋) =
      (q : ℝ)*x + ((i*p : ℤ) : ℝ) - ((q*⌊x + i*(p/q : ℝ)⌋ : ℤ) : ℝ) := by
    push_cast
    field_simp
  rw [h,Int.floor_sub_intCast,Int.floor_add_intCast]

theorem residue_injective (p : ℤ) (q : ℕ) (hc : p.natAbs.Coprime q)
    (i j : ℕ) (hi : i < q) (hj : j < q)
    (hd : (q : ℤ) ∣ (i - j : ℤ) * p) : i = j := by
  have h : q ∣ (i - j : ℤ).natAbs * p.natAbs := by
    obtain ⟨z,hz⟩ := hd
    refine ⟨z.natAbs,?_⟩
    rw [← Int.natAbs_mul,hz,Int.natAbs_mul,Int.natAbs_natCast]
  have hd' := hc.symm.dvd_of_dvd_mul_right h
  by_contra hne
  have hpos : 0 < (i-j : ℤ).natAbs := by omega
  have := Nat.le_of_dvd hpos hd'
  omega

theorem slot_sum (x : ℝ) (p : ℤ) (q : ℕ) (hq : 0 < q) (hc : p.natAbs.Coprime q) :
    (∑ i ∈ range q, (slot x (p/q) q i : ℝ)) * 2 = (q : ℝ) * (q - 1) := by
  have hmap : Set.MapsTo (slot x (p/q) q) ↑(range q) ↑(range q) :=
    fun i _ ↦ mem_range.mpr (slot_lt _ _ hq i)
  have hinj : Set.InjOn (slot x (p/q) q) ↑(range q) := by
    intro i hi j hj he
    have hf := congrArg (Nat.cast : ℕ → ℤ) he
    rw [slot_formula x p q hq,slot_formula x p q hq] at hf
    apply residue_injective p q hc i j (mem_range.mp hi) (mem_range.mp hj)
    refine ⟨⌊x + i*(p/q : ℝ)⌋ - ⌊x + j*(p/q : ℝ)⌋,?_⟩
    linarith
  have he : ∑ i ∈ range q, (slot x (p/q) q i : ℝ) = ∑ i ∈ range q, (i : ℝ) := by
    refine sum_bij (fun i _ ↦ slot x (p/q) q i) (fun _ hi ↦ hmap hi)
      (fun _ hi _ hj h ↦ hinj hi hj h) ?_ (fun _ _ ↦ rfl)
    intro i hi
    obtain ⟨j,hj,h⟩ := surjOn_of_injOn_of_card_le _ hmap hinj le_rfl hi
    exact ⟨j,hj,h⟩
  rw [he]
  have h := congrArg (Nat.cast : ℕ → ℝ) (sum_range_id_mul_two q)
  push_cast [Nat.cast_sub hq] at h
  exact h

theorem grid_bound (x : ℝ) (p : ℤ) (q : ℕ) (hq : 0 < q) (hc : p.natAbs.Coprime q) :
    |∑ i ∈ range q, phase x (p/q) i - (q : ℝ) / 2| ≤ 1/2 := by
  have hl (i : ℕ) : (slot x (p/q) q i : ℝ) ≤ q * phase x (p/q) i := by
    rw [← Int.cast_natCast (slot x (p/q) q i),slot_eq]
    exact Int.floor_le _
  have hu (i : ℕ) : (q : ℝ) * phase x (p/q) i ≤ slot x (p/q) q i + 1 := by
    rw [← Int.cast_natCast (slot x (p/q) q i),slot_eq]
    exact (Int.lt_floor_add_one _).le
  have h₁ := sum_le_sum (s := range q) fun i _ ↦ hl i
  have h₂ := sum_le_sum (s := range q) fun i _ ↦ hu i
  rw [← mul_sum] at h₁
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at h₂
  have hh := slot_sum x p q hq hc
  have hp : (0:ℝ) < q := by positivity
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hp <;> linarith

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeSaw -/

/-! # Uniform discrepancy of the sawtooth and interval indicators -/

section

open Finset

namespace LightMixing.Exchange

noncomputable section

structure Approx (a : ℝ) where
  p : ℤ
  q : ℕ
  pos : 0 < q
  coprime : p.natAbs.Coprime q
  error : |a - p / q| ≤ 1 / (q : ℝ)^2

variable {a : ℝ}

namespace Approx

variable (r : Approx a)

theorem pos' : (0 : ℝ) < r.q := by exact_mod_cast r.pos

theorem offset (i : ℕ) (hi : i < r.q) :
    |i*a - i*(r.p/r.q)| ≤ 1/(r.q : ℝ) := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg i)]
  have hq := r.pos'
  have hle : (i:ℝ) ≤ r.q := by exact_mod_cast hi.le
  refine (mul_le_mul hle r.error (abs_nonneg _) hq.le).trans ?_
  field_simp
  exact le_rfl

theorem drift : |r.q*a-r.p| ≤ 1/(r.q : ℝ) := by
  have h := r.pos'
  have he : r.q*a - r.p = r.q*(a-r.p/r.q) := by field_simp
  rw [he,abs_mul,abs_of_pos h]
  refine (mul_le_mul_of_nonneg_left r.error h.le).trans ?_
  field_simp
  exact le_rfl

theorem sawtooth (x : ℝ) :
    |∑ i ∈ range r.q, phase x a i - (r.q : ℝ)/2| ≤ 5/2 := by
  let ε : ℝ := 1/r.q
  let b : ℝ := r.p/r.q
  have hε : (r.q : ℝ)*ε = 1 := by
    rw [show ε = 1/(r.q : ℝ) from rfl,mul_one_div,div_self r.pos'.ne']
  have step (y z : ℝ) (hy : y ≤ z) (hz : z ≤ y + 2*ε) :
      Int.fract z ≤ Int.fract y + 2*ε := by
    have h : (⌊y⌋:ℝ) ≤ ⌊z⌋ := by exact_mod_cast Int.floor_mono hy
    unfold Int.fract
    linarith
  have upper (i : ℕ) (hi : i ∈ range r.q) :
      phase x a i ≤ phase (x-ε) b i + 2*ε := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (r.offset i (mem_range.mp hi))
    change -ε ≤ i*a - i*b at h₁
    change i*a - i*b ≤ ε at h₂
    apply step <;> linarith
  have lower (i : ℕ) (hi : i ∈ range r.q) :
      phase (x+ε) b i ≤ phase x a i + 2*ε := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (r.offset i (mem_range.mp hi))
    change -ε ≤ i*a - i*b at h₁
    change i*a - i*b ≤ ε at h₂
    apply step <;> linarith
  have hu := sum_le_sum upper
  have hl := sum_le_sum lower
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hu hl
  have h₁ := (abs_le.mp (grid_bound (x+ε) r.p r.q r.pos r.coprime)).1
  have h₂ := (abs_le.mp (grid_bound (x-ε) r.p r.q r.pos r.coprime)).2
  dsimp only [b] at hu hl
  rw [abs_le]
  constructor <;> linarith

end Approx

def before (b t : ℝ) : ℝ := if Int.fract t < b then 1 else 0

theorem before_eq (t : ℝ) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    before b t = Int.fract (t-b) - Int.fract t + b := by
  have h0 := Int.fract_nonneg t
  have h1 := Int.fract_lt_one t
  unfold before
  split
  next h =>
    have hf : ⌊t-b⌋ = ⌊t⌋ - 1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      unfold Int.fract at h0 h
      constructor <;> linarith
    rw [Int.fract,Int.fract,hf]
    push_cast
    ring
  next h =>
    have hf : ⌊t-b⌋ = ⌊t⌋ := by
      apply Int.floor_eq_iff.mpr
      unfold Int.fract at h1 h
      constructor <;> linarith
    rw [Int.fract,Int.fract,hf]
    ring

theorem Approx.before_bound (r : Approx a) (x : ℝ) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    |∑ i ∈ range r.q, before b (x+i*a) - r.q*b| ≤ 5 := by
  have h (i : ℕ) : before b (x+i*a) = phase (x-b) a i - phase x a i + b := by
    rw [before_eq _ hb hb',add_sub_right_comm]
    rfl
  simp only [h,sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  have hx := abs_le.mp (r.sawtooth x)
  have hy := abs_le.mp (r.sawtooth (x-b))
  rw [abs_le]
  constructor <;> linarith

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeDenominators -/

/-! # Irrational rotations admit escaping returns with uniform discrepancy -/

section

open Filter Set
open scoped Topology

namespace LightMixing.Exchange

noncomputable section

variable {a : ℝ}

theorem unbounded_approx (ha : Irrational a) (n : ℕ) : ∃ r : Approx a, n ≤ r.q := by
  classical
  by_contra! h
  let s := {r : ℚ | |a - r| < 1/(r.den : ℝ)^2}
  let f (r : ℚ) := (r.num,r.den)
  have hf : Function.Injective f := by
    intro b c he
    have h : b.num = c.num ∧ b.den = c.den := Prod.mk.inj he
    rw [← Rat.num_div_den b,← Rat.num_div_den c,h.1,h.2]
  have H : f '' s ⊆ ⋃ m ∈ Iio n,
      Icc (⌈m*a⌉-1) (⌊m*a⌋+1) ×ˢ {m} := by
    rintro _ ⟨r,hr,rfl⟩
    change |a - r| < 1/(r.den : ℝ)^2 at hr
    rw [Rat.cast_def] at hr
    let u : Approx a := ⟨r.num,r.den,r.pos,r.reduced,hr.le⟩
    refine mem_iUnion₂.mpr ⟨r.den,h u,⟨?_,rfl⟩⟩
    have he : |r.den*a-r.num| ≤ 1 :=
      u.drift.trans (one_div_le_one_div_of_le (by norm_num) (show (1 : ℝ) ≤ u.q by
        exact_mod_cast u.pos) |>.trans (by norm_num))
    obtain ⟨h₁,h₂⟩ := abs_le.mp he
    change ⌈r.den*a⌉-1 ≤ r.num ∧ r.num ≤ ⌊r.den*a⌋+1
    rw [sub_le_iff_le_add,Int.ceil_le,← sub_le_iff_le_add,Int.le_floor]
    push_cast
    constructor <;> linarith
  apply Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational ha
  refine (Set.Finite.subset ?_ H).of_finite_image hf.injOn
  exact Set.Finite.biUnion (finite_Iio _) fun _ _ ↦
    Set.Finite.prod (finite_Icc _ _) (finite_singleton _)

theorem good_returns (ha : Irrational a) :
    ∃ r : ℕ → Approx a, Tendsto (fun n ↦ (r n).q) atTop atTop := by
  choose r hr using unbounded_approx ha
  exact ⟨r,tendsto_atTop_mono hr tendsto_id⟩

theorem drift_tendsto {ι : Type*} {l : Filter ι} (r : ι → Approx a)
    (hr : Tendsto (fun n ↦ (r n).q) l atTop) :
    Tendsto (fun n ↦ (r n).q*a - (r n).p) l (𝓝 0) := by
  apply squeeze_zero_norm (fun n ↦ (r n).drift)
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hr)

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeCircle -/

/-! # The normalized circle in half-open coordinates -/

section

open MeasureTheory Filter Set
open scoped Topology

namespace LightMixing.Exchange

noncomputable section

abbrev T := UnitAddCircle

def rep (x : T) : ℝ := (AddCircle.measurableEquivIco 1 0 x).val

theorem rep_measurable : Measurable rep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

theorem rep_mem (x : T) : rep x ∈ Ico 0 1 := by
  simpa only [zero_add] using! (AddCircle.measurableEquivIco 1 0 x).property

theorem coe_rep (x : T) : (rep x : T) = x :=
  (AddCircle.measurableEquivIco 1 0).symm_apply_apply x

theorem rep_of_mem {x : ℝ} (hx : x ∈ Ico 0 1) : rep (x : T) = x :=
  congrArg Subtype.val ((AddCircle.measurableEquivIco 1 0).apply_symm_apply
    ⟨x,by simpa only [zero_add] using hx⟩)

theorem rep_coe (x : ℝ) : rep (x : T) = Int.fract x := by
  rw [← AddCircle.coe_fract x]
  exact rep_of_mem ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩

theorem coe_preserves : MeasurePreserving (fun x : ℝ ↦ (x : T))
    (volume.restrict (Ico 0 1)) volume := by
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  simpa only [zero_add] using UnitAddCircle.measurePreserving_mk 0

theorem rep_preserves : MeasurePreserving rep volume (volume.restrict (Ico 0 1)) := by
  have h : MeasurePreserving (fun x : ℝ ↦ rep (x : T)) (volume.restrict (Ico 0 1))
      (volume.restrict (Ico 0 1)) :=
    (MeasurePreserving.id _).congr (rep_measurable.comp coe_preserves.measurable)
      (ae_restrict_of_forall_mem measurableSet_Ico fun _ hx ↦ (rep_of_mem hx).symm)
  refine ⟨rep_measurable,?_⟩
  rw [← coe_preserves.map_eq, Measure.map_map rep_measurable coe_preserves.measurable]
  exact h.map_eq

variable {a : ℝ}

theorem infinite_order_iff : addOrderOf (a : T) = 0 ↔ Irrational a := by
  rw [← AddCircle.denseRange_zsmul_iff,AddCircle.denseRange_zsmul_coe_iff,div_one]

theorem rot_ergodic (ha : Irrational a) : Ergodic (fun x : T ↦ x + (a : T)) volume :=
  AddCircle.ergodic_add_right.mpr (infinite_order_iff.mpr ha)

theorem rot_preserving (t : T) :
    MeasurePreserving (fun x : T ↦ x + t) volume volume :=
  measurePreserving_add_right _ _

theorem coe_int (p : ℤ) : ((p : ℝ) : T) = 0 :=
  (AddCircle.coe_eq_zero_iff _).mpr ⟨p,by simp⟩

theorem rep_add (x : T) (i : ℕ) :
    rep (x + i • (a : T)) = phase (rep x) a i := by
  rw [phase,← rep_coe,AddCircle.coe_add,coe_rep,
    ← nsmul_eq_mul,AddCircle.coe_nsmul]

theorem return_tendsto {ι : Type*} {l : Filter ι} (r : ι → Approx a)
    (hr : Tendsto (fun n ↦ (r n).q) l atTop) :
    Tendsto (fun n ↦ (r n).q • (a : T)) l (𝓝 0) := by
  have h : Tendsto (fun n ↦ (((r n).q*a - (r n).p : ℝ) : T)) l (𝓝 ((0:ℝ) : T)) :=
    ((AddCircle.continuous_mk' 1).tendsto _).comp (drift_tendsto r hr)
  simpa only [AddCircle.coe_sub,coe_int,sub_zero,← nsmul_eq_mul,AddCircle.coe_nsmul,
    AddCircle.coe_zero] using h

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeChart -/

/-! # Affine interval charts on the circle -/

section

open MeasureTheory Filter Set

namespace LightMixing.Exchange

noncomputable section

def chart (u L : ℝ) (x : T) := u + L * rep x

theorem chart_meas (u L : ℝ) : Measurable (chart u L) :=
  measurable_const.add (measurable_const.mul rep_measurable)

theorem chart_inj (u : ℝ) {L : ℝ} (hl : 0 < L) : Function.Injective (chart u L) := by
  intro x y h
  have he : rep x = rep y := mul_left_cancel₀ hl.ne' (add_left_cancel h)
  exact (coe_rep x).symm.trans ((congrArg (fun r : ℝ ↦ (r:T)) he).trans (coe_rep y))

theorem chart_mem (u : ℝ) {L : ℝ} (hl : 0 < L) (x : T) :
    chart u L x ∈ Ico u (u+L) := by
  rw [chart,mem_Ico]
  exact ⟨le_add_of_nonneg_right (mul_nonneg hl.le (rep_mem x).1),
    add_lt_add_right (mul_lt_of_lt_one_right hl (rep_mem x).2) _⟩

theorem chart_zero_mem {L : ℝ} (hl : 0 < L) (x : T) : chart 0 L x ∈ Ico 0 L := by
  simpa only [zero_add] using chart_mem 0 hl x

theorem translate_volume (u : ℝ) (A : Set ℝ) (ha : MeasurableSet A) :
    volume.real ((fun t ↦ u+t) ⁻¹' A) = volume.real A :=
  (measurePreserving_add_left volume u).measureReal_preimage ha.nullMeasurableSet

theorem chart_volume (u : ℝ) {L : ℝ} (hl : 0 < L)
    {A : Set ℝ} (ha : MeasurableSet A) :
    L * volume.real (chart u L ⁻¹' A) = volume.real (Ico u (u+L) ∩ A) := by
  let D := Ico u (u+L) ∩ A
  let F (t : ℝ) := u+L*t
  have hf : Measurable F := measurable_const.add (measurable_const.mul measurable_id)
  have he : Ico 0 1 ∩ F ⁻¹' A = (L * ·) ⁻¹' ((u + ·) ⁻¹' D) := by
    ext t
    simp only [mem_inter_iff,mem_Ico,mem_preimage,D,F,le_add_iff_nonneg_right,
      add_lt_add_iff_left]
    have h₀ : 0 ≤ L*t ↔ 0 ≤ t := by rw [mul_nonneg_iff_of_pos_left hl]
    have h₁ : L*t < L ↔ t < 1 := by
      simpa only [mul_one] using (show L*t < L*1 ↔ t < 1 from mul_lt_mul_iff_right₀ hl)
    rw [h₀,h₁]
  have hr : chart u L ⁻¹' A = rep ⁻¹' (F ⁻¹' A) := rfl
  rw [hr,rep_preserves.measureReal_preimage (hf ha).nullMeasurableSet,
    Measure.real,Measure.restrict_apply (hf ha),inter_comm,he,Real.volume_preimage_mul_left hl.ne',
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),abs_of_pos (inv_pos.mpr hl),
    ← mul_assoc,mul_inv_cancel₀ hl.ne',one_mul]
  exact translate_volume u D (measurableSet_Ico.inter ha)

theorem chart_rotate (u : ℝ) {L d : ℝ} (hl : 0 < L)
    (hd : 0 ≤ d) (hd' : d < L) (x : T) :
    chart u L (x + ((d/L:ℝ):T)) =
      u + Interval.rotate L d (chart 0 L x) := by
  have he : rep (x + ((d/L:ℝ):T)) = Int.fract (rep x+d/L) := by
    rw [← rep_coe,AddCircle.coe_add,coe_rep]
  have h0 : 0 ≤ rep x + d/L := add_nonneg (rep_mem _).1 (div_nonneg hd hl.le)
  have h1 : rep x + d/L < 2 := by linarith [(rep_mem x).2,(div_lt_one hl).mpr hd']
  simp only [chart,he,Interval.rotate,zero_add]
  have h : L*(rep x+d/L) = L*rep x + d := by field_simp
  split
  next hx =>
    rw [Int.fract_eq_self.mpr ⟨h0,by nlinarith⟩,h]
  next hx =>
    have ht : ⌊rep x+d/L⌋ = 1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor
      · nlinarith
      exact h1.trans_eq (by norm_num)
    rw [Int.fract,ht,Int.cast_one,mul_sub,h,mul_one]

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeEvents -/

/-! # Translated events and asymptotically invariant sets -/

section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace symmDiff

namespace LightMixing.Exchange

noncomputable section

scoped instance circleProbability : IsProbabilityMeasure (volume : Measure T) :=
  ⟨UnitAddCircle.measure_univ⟩

variable {I X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def ev (μ : Measure X) [IsProbabilityMeasure μ] {A : Set X} (ha : MeasurableSet A) :
    Lp ℝ 2 μ := indicatorConstLp 2 ha (measure_ne_top μ A) (1 : ℝ)

theorem ev_sq {A : Set X} (ha : MeasurableSet A) :
    ‖ev μ ha‖ ^ 2 = μ.real A := by
  rw [← real_inner_self_eq_norm_sq,ev,L2.real_inner_indicatorConstLp_one_indicatorConstLp_one,
    inter_self]

theorem ev_diff {A B : Set X} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    ‖ev μ ha - ev μ hb‖ ^ 2 = μ.real (A ∆ B) := by
  rw [norm_sub_sq_real,ev_sq,ev_sq,ev,ev,L2.real_inner_indicatorConstLp_one_indicatorConstLp_one,
    measureReal_symmDiff_eq ha hb]
  have h := measureReal_inter_add_sdiff (μ := μ) (s := B) ha
  rw [inter_comm] at h
  linarith [measureReal_inter_add_sdiff (μ := μ) (s := A) hb]

theorem ev_comp {A : Set X} (ha : MeasurableSet A) {f : X → X} (hf : MeasurePreserving f μ μ) :
    Lp.compMeasurePreserving f hf (ev μ ha) = ev μ (hf.measurable ha) := by
  rw [ev,Lp.indicatorConstLp_compMeasurePreserving,ev]

theorem translate_event {l : Filter I} {t : I → T} (ht : Tendsto t l (𝓝 0))
    {A : Set T} (ha : MeasurableSet A) :
    Tendsto (fun i ↦ volume.real (((fun x ↦ x+t i) ⁻¹' A) ∆ A)) l (𝓝 0) := by
  let R (u : T) := (⟨fun x ↦ x+u,continuous_id.add continuous_const⟩ : ContinuousMap T T)
  have hc : Continuous R :=
    ContinuousMap.continuous_of_continuous_uncurry _ (by
      change Continuous (fun z : T × T ↦ z.2+z.1)
      exact continuous_snd.add continuous_fst)
  have hir (i : I) := rot_preserving (t i)
  have ht' : Tendsto (fun i ↦ ev volume ((hir i).measurable ha)) l (𝓝 (ev volume ha)) := by
    have h := (tendsto_const_nhds (x := ev volume ha)).compMeasurePreservingLp
      ((hc.tendsto _).comp ht) hir (rot_preserving 0) (by norm_num)
    change Tendsto (fun i ↦ Lp.compMeasurePreserving _ (hir i) (ev volume ha)) l
      (𝓝 (Lp.compMeasurePreserving _ (rot_preserving 0) (ev volume ha))) at h
    have he : Lp.compMeasurePreserving _ (rot_preserving 0) (ev volume ha) = ev volume ha := by
      apply Lp.ext
      refine (Lp.coeFn_compMeasurePreserving _ _).trans ?_
      exact Eventually.of_forall fun x ↦ by simp
    rw [he] at h
    simp only [ev_comp] at h
    exact h
  have h := ((ht'.sub (tendsto_const_nhds (x := ev volume ha))).norm.pow 2)
  simpa only [ev_diff,sub_self,norm_zero,show (0:ℝ)^2 = 0 by norm_num] using h

theorem weak_events (p : Ultrafilter I) {f : X → X} (hf : Ergodic f μ) (E : I → Set X)
    (he : ∀ i, MeasurableSet (E i))
    (hs : Tendsto (fun i ↦ μ.real ((f ⁻¹' E i) ∆ E i)) (p : Filter I) (𝓝 0)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ A : Set X, MeasurableSet A →
      Tendsto (fun i ↦ μ.real (E i ∩ A)) (p : Filter I) (𝓝 (c * μ.real A)) := by
  let v (i : I) := ev μ (he i)
  have hb (i : I) : ‖v i‖ ≤ 1 := by
    have hh := ev_sq (μ := μ) (he i)
    have h := measureReal_le_one (μ := μ) (s := E i)
    dsimp [v]
    nlinarith
  obtain ⟨z,hz⟩ := Gaussian.exists_weak_limit p v 1 hb
  let U : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
    (Lp.compMeasurePreservingₗᵢ ℝ f hf.toMeasurePreserving).toContinuousLinearMap
  have heq (i : I) : μ.real ((f ⁻¹' E i) ∆ E i) = ‖U (v i) - v i‖ ^ 2 := by
    change _ = ‖Lp.compMeasurePreserving _ hf.toMeasurePreserving (ev μ (he i)) - ev μ (he i)‖ ^ 2
    rw [ev_comp,ev_diff]
  have ht : Tendsto (fun i ↦ U (v i) - v i) (p : Filter I) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [heq] at hs
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs.sqrt
  have hfixed : U z = z := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    let y := U z - z
    have h₁ := (hz (U.adjoint y)).sub (hz y)
    have h₂ := ht.inner (𝕜 := ℝ) (tendsto_const_nhds (x := y))
    simp only [inner_sub_left,inner_zero_left] at h₂
    simp only [ContinuousLinearMap.adjoint_inner_right] at h₁
    rw [inner_sub_left]
    exact tendsto_nhds_unique h₁ h₂
  have hcomp : z ∘ f =ᵐ[μ] z := by
    have h : Lp.compMeasurePreserving _ hf.toMeasurePreserving z = z := hfixed
    exact (Lp.coeFn_compMeasurePreserving z hf.toMeasurePreserving).symm.trans (by rw [h])
  obtain ⟨c,hc⟩ := hf.ae_eq_const_of_ae_eq_comp₀ (Lp.stronglyMeasurable z).measurable.nullMeasurable hcomp
  have test (A : Set X) (ha : MeasurableSet A) :
      Tendsto (fun i ↦ μ.real (E i ∩ A)) (p : Filter I) (𝓝 (c * μ.real A)) := by
    have h := hz (ev μ ha)
    simp only [v,ev,L2.real_inner_indicatorConstLp_one_indicatorConstLp_one] at h
    rw [real_inner_comm,L2.inner_indicatorConstLp_one,show (∫ x in A, z x ∂μ) =
      c * μ.real A by
        rw [integral_congr_ae (ae_restrict_of_ae hc)]
        change (∫ _ in A, c ∂μ) = _
        rw [setIntegral_const,smul_eq_mul,mul_comm]] at h
    exact h
  refine ⟨c,?_,test⟩
  have ht' := test univ MeasurableSet.univ
  rw [probReal_univ,mul_one] at ht'
  exact ge_of_tendsto ht' (Eventually.of_forall fun _ ↦ measureReal_nonneg)

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeRoof -/

/-! # Finite step roofs and their return-sum estimates -/

section

open MeasureTheory Filter Set Finset
open scoped Topology

namespace LightMixing.Exchange

noncomputable section

def visit (a : ℝ) (i : ℕ) (x : T) := x + i • (a : T)

theorem visit_zero (a : ℝ) (x : T) : visit a 0 x = x := by simp [visit]

theorem visit_add (a : ℝ) (m n : ℕ) (x : T) :
    visit a (m+n) x = visit a n (visit a m x) := by
  simp [visit,add_smul,add_assoc]

theorem visit_preserves (a : ℝ) (i : ℕ) : MeasurePreserving (visit a i) volume volume :=
  rot_preserving _

def height (a : ℝ) (f : T → ℕ) (q : ℕ) (x : T) :=
  ∑ i ∈ range q, f (visit a i x)

theorem height_succ (a : ℝ) (f : T → ℕ) (q : ℕ) (x : T) :
    height a f (q+1) x = height a f q x + f (visit a q x) := sum_range_succ _ _

theorem height_add (a : ℝ) (f : T → ℕ) (q r : ℕ) (x : T) :
    height a f (q+r) x = height a f q x + height a f r (visit a q x) := by
  simp only [height,sum_range_add,visit_add]

theorem height_measurable (a : ℝ) {f : T → ℕ} (hf : Measurable f) (q : ℕ) :
    Measurable (height a f q) :=
  Finset.measurable_fun_sum _ fun i _ ↦ hf.comp (visit_preserves a i).measurable

structure Step where
  l : ℝ
  u : ℝ
  level : ℕ
  hl : 0 ≤ l
  hu : u ≤ 1
  order : l ≤ u

namespace Step

def value (b : Step) (x : T) := if rep x ∈ Set.Ico b.l b.u then b.level else 0

theorem measurable (b : Step) : Measurable b.value :=
  Measurable.ite (rep_measurable measurableSet_Ico) measurable_const measurable_const

def mean (b : Step) := b.level * (b.u-b.l)

theorem estimate (b : Step) {a : ℝ} (r : Approx a) (x : T) :
    |(height a b.value r.q x : ℝ) - r.q*b.mean| ≤ 10*b.level := by
  have eq (i : ℕ) : (b.value (visit a i x) : ℝ) =
      b.level * (before b.u (rep x+i*a) - before b.l (rep x+i*a)) := by
    simp only [value,visit,rep_add,phase,before,Set.mem_Ico]
    let t := Int.fract (rep x+i*a)
    by_cases h : t < b.l
    · simp [show Int.fract (rep x+i*a) < b.l from h,
        show Int.fract (rep x+i*a) < b.u from h.trans_le b.order]
    have hh := le_of_not_gt h
    by_cases h' : t < b.u <;> simp [show b.l ≤ Int.fract (rep x+i*a) from hh,
      show ¬ Int.fract (rep x+i*a) < b.l from h, h',t]
  have h := abs_le.mp (r.before_bound (rep x) (b.hl.trans b.order) b.hu)
  have h' := abs_le.mp (r.before_bound (rep x) b.hl (b.order.trans b.hu))
  rw [height,Nat.cast_sum]
  simp only [eq,← mul_sum,sum_sub_distrib,mean]
  rw [show ∀ s t : ℝ, b.level * (s-t) - r.q * (b.level*(b.u-b.l)) =
    b.level * ((s-r.q*b.u)-(t-r.q*b.l)) by intros; ring,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg b.level),mul_comm (10:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [abs_le]
  constructor <;> linarith

end Step

def stepRoof {J : Type*} [Fintype J] (b : J → Step) (x : T) := ∑ j, (b j).value x

theorem step_measurable {J : Type*} [Fintype J] (b : J → Step) :
    Measurable (stepRoof b) :=
  Finset.measurable_fun_sum _ fun j _ ↦ (b j).measurable

theorem step_bounded {J : Type*} [Fintype J] (b : J → Step) (x : T) :
    stepRoof b x ≤ ∑ j, (b j).level :=
  sum_le_sum fun j _ ↦ by unfold Step.value; split <;> simp

theorem discrepancy {J : Type*} [Fintype J] (b : J → Step)
    {a : ℝ} (r : Approx a) (x : T) :
    |(height a (stepRoof b) r.q x : ℝ) - r.q*∑ j, (b j).mean| ≤
      ∑ j, 10*((b j).level : ℝ) := by
  rw [height]
  simp only [stepRoof]
  rw [sum_comm,Nat.cast_sum,mul_sum,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ (b j).estimate r x)

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeCode -/

/-! # Integer towers coded by returns to a measurable base -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology

namespace LightMixing.Exchange

noncomputable section

abbrev Z := Multiplicative ℤ
abbrev time (n : ℤ) : Z := Multiplicative.ofAdd n

local instance : Countable Z := Multiplicative.toAdd.injective.countable

variable {X : Type*} [MeasurableSpace X]

def atLevel (S : Mixing.System Z X) (d : ℤ) (z : T → X) (u : ℕ) (x : T) :=
  S.act (time (d*u)) (z x)

def slice (S : Mixing.System Z X) (d : ℤ) (z : T → X) (f : T → ℕ) (u : ℕ) (A : Set X) :=
  {x : T | u < f x} ∩ (atLevel S d z u ⁻¹' A)

/-- The direction d allows the return model for a reflected three-interval
exchange to be used for the original action by taking d = -1. -/
structure Tower (S : Mixing.System Z X) where
  a : ℝ
  f : T → ℕ
  z : T → X
  m : ℕ
  d : ℤ
  c : ℝ
  mf : Measurable f
  mz : Measurable z
  pos : ∀ x, 0 < f x
  le : ∀ x, f x ≤ m
  unit : d = 1 ∨ d = -1
  normal : 0 < c
  base : ∀ x, atLevel S d z (f x) x = z (x + (a : T))
  law : ∀ A : Set X, MeasurableSet A →
    S.measure.real A = c * ∑ u ∈ Finset.range m, volume.real (slice S d z f u A)

namespace Tower

variable {S : Mixing.System Z X} (D : Tower S)

abbrev level := atLevel S D.d D.z
abbrev cell := slice S D.d D.z D.f

theorem level_meas (u : ℕ) : Measurable (D.level u) :=
  (S.preserves _).measurable.comp D.mz

theorem cell_meas {A : Set X} (ha : MeasurableSet A) (u : ℕ) : MeasurableSet (D.cell u A) :=
  (D.mf (measurableSet_lt measurable_const measurable_id)).inter (D.level_meas _ ha)

theorem level_zero (x : T) : D.level 0 x = D.z x := by
  change S.act (time (D.d * ((0:ℕ) : ℤ))) _ = _
  rw [Nat.cast_zero,mul_zero,show time 0 = 1 from rfl,S.act_one,id_eq]

theorem act_add (i j : ℤ) (x : X) : S.act (time (i+j)) x = S.act (time i) (S.act (time j) x) :=
  congrFun (S.act_mul _ _) x

theorem level_add (u v : ℕ) (x : T) :
    D.level (u+v) x = S.act (time (D.d*u)) (D.level v x) := by
  unfold level atLevel
  rw [Nat.cast_add,mul_add,act_add]

theorem level_height (q : ℕ) (x : T) :
    D.level (height D.a D.f q x) x = D.z (visit D.a q x) := by
  induction q with
  | zero =>
    rw [visit_zero, height,Finset.range_zero,Finset.sum_empty,D.level_zero]
  | succ q ih =>
    rw [height_succ,add_comm,D.level_add,ih,visit_add]
    simpa only [visit,one_smul,atLevel] using D.base (visit D.a q x)

theorem along (q u : ℕ) (x : T) (n i : ℤ)
    (hi : (height D.a D.f q x : ℤ) = n+i) :
    S.act (time (D.d*n)) (D.level u x) =
      S.act (time (-(D.d*i))) (D.level u (visit D.a q x)) := by
  have h := D.level_height q x
  change S.act (time (D.d * (height D.a D.f q x : ℤ))) _ = _ at h
  unfold level atLevel
  rw [← h,← act_add,← act_add,← act_add,hi]
  congr 2
  ring

theorem level_le {A : Set X} (ha : MeasurableSet A) (u : ℕ) :
    D.c * volume.real (D.cell u A) ≤ S.measure.real A := by
  rw [D.law A ha]
  apply mul_le_mul_of_nonneg_left _ D.normal.le
  by_cases h : u < D.m
  · exact Finset.single_le_sum (f := fun k ↦ volume.real (D.cell k A))
      (fun _ _ ↦ measureReal_nonneg) (Finset.mem_range.mpr h)
  have he : D.cell u A = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
    h (hx.1.trans_le (D.le x))
  rw [he,measureReal_empty]
  exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

theorem base_le {A : Set X} (ha : MeasurableSet A) :
    D.c * volume.real (D.z ⁻¹' A) ≤ S.measure.real A := by
  have he : D.cell 0 A = D.z ⁻¹' A := by
    ext x
    exact show 0 < D.f x ∧ D.level 0 x ∈ A ↔ D.z x ∈ A by rw [D.level_zero,and_iff_right (D.pos x)]
  rw [← he]
  exact D.level_le ha _

end Tower
end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangePairs -/

/-! # Paired return-time errors are asymptotically invariant -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology symmDiff

namespace LightMixing.Exchange

noncomputable section

def diffEvent {X Y : Type*} (F H : X → Y) := {x | F x ≠ H x}

theorem diffEvent_meas {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableEq Y] {F H : X → Y} (hf : Measurable F) (hh : Measurable H) :
    MeasurableSet (diffEvent F H) := (measurableSet_eq_fun hf hh).compl

variable {I : Type*} {l : Filter I} {a : ℝ}

theorem return_event (r : I → Approx a) (hr : Tendsto (fun n ↦ (r n).q) l atTop)
    {A : Set T} (ha : MeasurableSet A) :
    Tendsto (fun n ↦ volume.real ((visit a (r n).q ⁻¹' A) ∆ A)) l (𝓝 0) :=
  translate_event (return_tendsto r hr) ha

theorem return_roof (r : I → Approx a) (hr : Tendsto (fun n ↦ (r n).q) l atTop)
    (f : T → ℕ) (hf : Measurable f) (m : ℕ) (hb : ∀ x, f x ≤ m) :
    Tendsto (fun n ↦ volume.real (diffEvent (f ∘ visit a (r n).q) f)) l (𝓝 0) := by
  let s := Finset.range (m+1)
  let E (i : ℕ) := f ⁻¹' {i}
  let D (n : I) (i : ℕ) := (visit a (r n).q ⁻¹' E i) ∆ E i
  have ht (i : ℕ) : Tendsto (fun n ↦ volume.real (D n i)) l (𝓝 0) :=
    return_event r hr (hf (measurableSet_singleton _))
  have ht' : Tendsto (fun n ↦ ∑ i ∈ s, volume.real (D n i)) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum s (fun i _ ↦ ht i)
  apply squeeze_zero (fun _ ↦ measureReal_nonneg) _ ht'
  intro n
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le s (D n))
  intro x hx
  refine mem_iUnion₂.mpr ⟨f x,Finset.mem_range.mpr (Nat.lt_succ_of_le (hb _)),?_⟩
  exact Set.mem_symmDiff.mpr (.inr ⟨rfl,hx⟩)

def errorPair (a : ℝ) (f : T → ℕ) (q : ℕ) (N : ℤ) (x : T) : ℤ × ℤ :=
  (height a f q x - N,height a f q (visit a q x) - N)

theorem pair_meas (f : T → ℕ) (hf : Measurable f) (q : ℕ) (N : ℤ) :
    Measurable (errorPair a f q N) :=
  let cast : Measurable (fun n : ℕ ↦ (n : ℤ)) := measurable_of_countable _
  ((cast.comp (height_measurable _ hf _)).sub measurable_const).prodMk
    ((cast.comp ((height_measurable _ hf _).comp (visit_preserves _ _).measurable)).sub measurable_const)

theorem height_step (f : T → ℕ) (q : ℕ) (x : T) (h : f (visit a q x) = f x) :
    height a f q (x + (a:T)) = height a f q x := by
  have he := height_add a f 1 q x
  rw [add_comm 1 q,height_succ,h] at he
  have h1 : height a f 1 x = f x := by simp [height,visit_zero]
  rw [h1,add_comm] at he
  have ht : visit a 1 x = x + (a:T) := by simp [visit]
  rw [ht] at he
  exact (Nat.add_left_cancel he).symm

theorem pair_stable (f : T → ℕ) (q : ℕ) (N : ℤ) (b : ℤ × ℤ) :
    let R (x : T) := x + (a:T)
    let P := errorPair a f q N ⁻¹' {b}
    let E := diffEvent (f ∘ visit a q) f
    ((R ⁻¹' P) ∆ P) ⊆ E ∪ (visit a q ⁻¹' E) := by
  intro R P E x hx
  by_contra hn
  obtain ⟨h₁,h₂⟩ := not_or.mp hn
  have h : errorPair a f q N (R x) = errorPair a f q N x := by
    have hv : visit a q (R x) = visit a q x + (a:T) := add_right_comm _ _ _
    rw [errorPair,errorPair,hv,height_step f q _ (not_not.mp h₂)]
    exact Prod.ext (congrArg (fun j : ℕ ↦ (j:ℤ)-N) (height_step _ _ _ (not_not.mp h₁))) rfl
  have h' : R x ∈ P ↔ x ∈ P := by
    change errorPair a f q N (R x) = b ↔ errorPair a f q N x = b
    rw [h]
  rcases Set.mem_symmDiff.mp hx with h|h
  · exact h.2 (h'.mp h.1)
  exact h.2 (h'.mpr h.1)

theorem pair_weak (ha : Irrational a) (p : Ultrafilter I) (r : I → Approx a)
    (hr : Tendsto (fun n ↦ (r n).q) (p : Filter I) atTop)
    (f : T → ℕ) (hf : Measurable f) (m : ℕ) (hb : ∀ x, f x ≤ m)
    (N : I → ℤ) (b : ℤ × ℤ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ A : Set T, MeasurableSet A →
      Tendsto (fun n ↦ volume.real ((errorPair a f (r n).q (N n) ⁻¹' {b}) ∩ A))
        (p : Filter I) (𝓝 (c * volume.real A)) := by
  apply weak_events p (rot_ergodic ha) _ (fun _ ↦ pair_meas _ hf _ _ (measurableSet_singleton _))
  have ht := return_roof r hr f hf m hb
  have hs := ht.add ht
  rw [zero_add] at hs
  apply squeeze_zero (fun _ ↦ measureReal_nonneg) _ hs
  intro n
  refine (measureReal_mono (pair_stable _ _ _ _)).trans ((measureReal_union_le _ _).trans ?_)
  rw [(visit_preserves _ _).measureReal_preimage (diffEvent_meas
    (hf.comp (visit_preserves _ _).measurable) hf).nullMeasurableSet]

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeTriple -/

/-! # Triple correlations on each fixed tower level -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology symmDiff

namespace LightMixing.Exchange

noncomputable section

variable {I X : Type*} [MeasurableSpace X] {S : Mixing.System Z X}

def trip (S : Mixing.System Z X) (m n : ℤ) (A B C : Set X) :=
  A ∩ (S.act (time m) ⁻¹' B) ∩ (S.act (time n) ⁻¹' C)

theorem trip_meas (m n : ℤ) {A B C : Set X}
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hc : MeasurableSet C) :
    MeasurableSet (trip S m n A B C) :=
  (ha.inter ((S.preserves _).measurable hb)).inter ((S.preserves _).measurable hc)

theorem tendsto_events {μ : Measure X} [IsProbabilityMeasure μ] {l : Filter I}
    {U V D : I → Set X} (hu : ∀ i, MeasurableSet (U i)) (hv : ∀ i, MeasurableSet (V i))
    (h : ∀ i, U i ∆ V i ⊆ D i) (hd : Tendsto (fun i ↦ μ.real (D i)) l (𝓝 0))
    {c : ℝ} (ht : Tendsto (fun i ↦ μ.real (V i)) l (𝓝 c)) :
    Tendsto (fun i ↦ μ.real (U i)) l (𝓝 c) := by
  have hs : Tendsto (fun i ↦ μ.real (U i) - μ.real (V i)) l (𝓝 0) := by
    apply squeeze_zero_norm _ hd
    intro i
    rw [Real.norm_eq_abs]
    exact (abs_measureReal_sub_le_measureReal_symmDiff
      (hu i).nullMeasurableSet (hv i).nullMeasurableSet).trans (measureReal_mono (h i))
  simpa only [sub_add_cancel,zero_add] using hs.add ht

theorem small_union {μ : Measure X} [IsProbabilityMeasure μ] {l : Filter I} {U V : I → Set X}
    (hu : Tendsto (fun i ↦ μ.real (U i)) l (𝓝 0))
    (hv : Tendsto (fun i ↦ μ.real (V i)) l (𝓝 0)) :
    Tendsto (fun i ↦ μ.real (U i ∪ V i)) l (𝓝 0) := by
  have h := hu.add hv
  rw [zero_add] at h
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_union_le _ _) h

namespace Tower

variable (D : Tower S)

def pair (q : ℕ) (N : ℤ) (b : ℤ × ℤ) : Set T := errorPair D.a D.f q N ⁻¹' {b}

theorem pair_set (q : ℕ) (N : ℤ) (b : ℤ × ℤ) : MeasurableSet (D.pair q N b) :=
  pair_meas _ D.mf _ _ (measurableSet_singleton _)

def first (b : ℤ × ℤ) := -(D.d*b.1)
def second (b : ℤ × ℤ) := -(D.d*(b.1+b.2))

theorem along_pair {q u : ℕ} {x : T} {N : ℤ} {b : ℤ × ℤ} (hx : x ∈ D.pair q N b) :
    S.act (time (D.d*N)) (D.level u x) =
      S.act (time (D.first b)) (D.level u (visit D.a q x)) ∧
    S.act (time (D.d*N+D.d*N)) (D.level u x) =
      S.act (time (D.second b)) (D.level u (visit D.a (q+q) x)) := by
  change errorPair D.a D.f q N x = b at hx
  subst b
  refine ⟨D.along _ _ _ _ _ ?_,?_⟩
  · simp only [errorPair]
    ring
  rw [← mul_add]
  apply D.along
  simp only [height_add, Nat.cast_add,errorPair]
  ring

theorem transfer {q u : ℕ} {N : ℤ} {b : ℤ × ℤ} (A B C : Set X) :
    let P := D.pair q N b
    let J := D.level u ⁻¹' (S.act (time (D.first b)) ⁻¹' B)
    let K := D.level u ⁻¹' (S.act (time (D.second b)) ⁻¹' C)
    ((P ∩ D.cell u (trip S (D.d*N) (D.d*N+D.d*N) A B C)) ∆
      (P ∩ D.cell u (trip S (D.first b) (D.second b) A B C))) ⊆
      ((visit D.a q ⁻¹' J) ∆ J) ∪ ((visit D.a (q+q) ⁻¹' K) ∆ K) := by
  intro P J K x hx
  by_contra hn
  have hp : x ∈ D.pair q N b := by
    rcases hx with h|h <;> exact h.1.1
  have he : (visit D.a q x ∈ J ↔ x ∈ J) ∧
      (visit D.a (q+q) x ∈ K ↔ x ∈ K) := by
    simp only [mem_union,mem_symmDiff,mem_preimage] at hn
    tauto
  obtain ⟨h₁,h₂⟩ := D.along_pair (u := u) hp
  have hJ : S.act (time (D.d*N)) (D.level u x) ∈ B ↔
      S.act (time (D.first b)) (D.level u x) ∈ B := by rw [h₁]; exact he.1
  have hK : S.act (time (D.d*N+D.d*N)) (D.level u x) ∈ C ↔
      S.act (time (D.second b)) (D.level u x) ∈ C := by rw [h₂]; exact he.2
  unfold level at hJ hK
  simp only [cell,slice,trip,mem_symmDiff,mem_inter_iff,mem_preimage,hJ,hK] at hx
  tauto

variable {l : Filter I} (r : I → Approx D.a) (N : I → ℤ)

theorem limit_level (hr : Tendsto (fun n ↦ (r n).q) l atTop)
    (b : ℤ × ℤ) (w : ℝ)
    (hw : ∀ A : Set T, MeasurableSet A →
      Tendsto (fun n ↦ volume.real (D.pair (r n).q (N n) b ∩ A)) l (𝓝 (w * volume.real A)))
    {A B C : Set X} (ha : MeasurableSet A) (hb : MeasurableSet B) (hc : MeasurableSet C)
    (u : ℕ) :
    Tendsto (fun n ↦ volume.real (D.pair (r n).q (N n) b ∩ D.cell u
      (trip S (D.d*N n) (D.d*N n+D.d*N n) A B C))) l
      (𝓝 (w * volume.real (D.cell u (trip S (D.first b) (D.second b) A B C)))) := by
  let J := D.level u ⁻¹' (S.act (time (D.first b)) ⁻¹' B)
  let K := D.level u ⁻¹' (S.act (time (D.second b)) ⁻¹' C)
  have hJ : MeasurableSet J := D.level_meas _ ((S.preserves _).measurable hb)
  have hK : MeasurableSet K := D.level_meas _ ((S.preserves _).measurable hc)
  have h2 : Tendsto (fun n ↦ ((r n).q+(r n).q) • (D.a : T)) l (𝓝 0) := by
    simpa only [add_smul,zero_add] using (return_tendsto r hr).add (return_tendsto r hr)
  refine tendsto_events
    (fun n ↦ (D.pair_set _ _ _).inter (D.cell_meas (trip_meas _ _ ha hb hc) u))
    (fun n ↦ (D.pair_set _ _ _).inter (D.cell_meas (trip_meas _ _ ha hb hc) u))
    (fun n ↦ D.transfer (q := (r n).q) (N := N n) (u := u) (b := b) A B C)
    (small_union (return_event r hr hJ) (translate_event h2 hK))
    (hw _ (D.cell_meas (trip_meas _ _ ha hb hc) u))

end Tower
end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeLimits -/

/-! # The finite graph limit for third-order correlations -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology

namespace LightMixing.Exchange

noncomputable section

variable {X I J : Type*} [MeasurableSpace X] {S : Mixing.System Z X}

theorem partition_sum {μ : Measure X} [IsFiniteMeasure μ]
    [MeasurableSpace J] [MeasurableSingletonClass J] (E : Finset J) (F : X → J)
    (hF : Measurable F) (he : ∀ x, F x ∈ E) (A : Set X) (ha : MeasurableSet A) :
    μ.real A = ∑ b ∈ E, μ.real ((F ⁻¹' {b}) ∩ A) := by
  let D (b : J) := (F ⁻¹' {b}) ∩ A
  have hu : (⋃ b ∈ E, D b) = A := by
    ext x
    simp [D,he]
  have hd : PairwiseDisjoint (↑E) D := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr fun x hx hy ↦ hij ?_
    exact (show F x = i from hx.1).symm.trans hy.1
  exact (congrArg μ.real hu).symm.trans
    (measureReal_biUnion_finset hd (fun b _ ↦ (hF (measurableSet_singleton b)).inter ha))

namespace Tower

variable (D : Tower S) (p : Ultrafilter I) (r : I → Approx D.a) (N : I → ℤ)
    (E : Finset (ℤ × ℤ))

def Limits (w : ℤ × ℤ → ℝ) : Prop :=
  ∀ A B C : Set X, MeasurableSet A → MeasurableSet B → MeasurableSet C →
    Tendsto (fun n ↦ S.measure.real (trip S (D.d*N n) (D.d*N n+D.d*N n) A B C))
      (p : Filter I)
      (𝓝 (∑ b ∈ E, w b * S.measure.real (trip S (D.first b) (D.second b) A B C)))

def Weights (w : ℤ × ℤ → ℝ) : Prop :=
  ∀ b, 0 ≤ w b ∧ ∀ A : Set T, MeasurableSet A →
    Tendsto (fun n ↦ volume.real (D.pair (r n).q (N n) b ∩ A)) (p : Filter I)
      (𝓝 (w b * volume.real A))

def RangeBound : Prop :=
  ∀ n x, errorPair D.a D.f (r n).q (N n) x ∈ E

-- The pair labels describe the entire rotating base, so their limits sum to one.
theorem sum_weights {w : ℤ × ℤ → ℝ} (he : D.RangeBound r N E)
    (hw : D.Weights p r N w) : ∑ b ∈ E, w b = 1 := by
  have ht := tendsto_finsetSum E fun b _ ↦ (hw b).2 univ MeasurableSet.univ
  simp only [inter_univ,probReal_univ,mul_one] at ht
  have hu (n : I) : (∑ b ∈ E, volume.real (D.pair (r n).q (N n) b)) = 1 := by
    have h := partition_sum (μ := volume) E _ (pair_meas _ D.mf _ _) (he n)
      univ MeasurableSet.univ
    simp only [inter_univ,probReal_univ] at h
    exact h.symm
  simp only [hu] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem triple_limit (hr : Tendsto (fun n ↦ (r n).q) (p : Filter I) atTop)
    (he : D.RangeBound r N E) {w : ℤ × ℤ → ℝ} (hw : D.Weights p r N w) :
    D.Limits p N E w := by
  intro A B C ha hb hc
  let R (n : I) := trip S (D.d*N n) (D.d*N n+D.d*N n) A B C
  let Q (b : ℤ × ℤ) := trip S (D.first b) (D.second b) A B C
  let F (n : I) (u : ℕ) (b : ℤ × ℤ) := volume.real (D.pair (r n).q (N n) b ∩ D.cell u (R n))
  let G (u : ℕ) (b : ℤ × ℤ) := w b * volume.real (D.cell u (Q b))
  have h (u : ℕ) (b : ℤ × ℤ) :
      Tendsto (fun n ↦ F n u b) (p : Filter I) (𝓝 (G u b)) :=
    D.limit_level r N hr b _ (hw b).2 ha hb hc u
  have H (n : I) : S.measure.real (R n) =
      D.c * ∑ u ∈ Finset.range D.m, ∑ b ∈ E, F n u b := by
    rw [D.law _ (trip_meas _ _ ha hb hc)]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    exact partition_sum E _ (pair_meas _ D.mf _ _) (he n) _
      (D.cell_meas (trip_meas _ _ ha hb hc) u)
  have H' : ∑ b ∈ E, w b * S.measure.real (Q b) =
      D.c * ∑ u ∈ Finset.range D.m, ∑ b ∈ E, G u b := by
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    unfold G
    rw [D.law _ (trip_meas _ _ ha hb hc),← Finset.mul_sum,mul_left_comm]
  change Tendsto (fun n ↦ S.measure.real (R n)) _ (𝓝 (∑ b ∈ E, w b * S.measure.real (Q b)))
  simp only [H,H']
  exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun u _ ↦
    tendsto_finsetSum _ fun b _ ↦ h u b)

theorem triple (ha : Irrational D.a)
    (hr : Tendsto (fun n ↦ (r n).q) (p : Filter I) atTop) (he : D.RangeBound r N E) :
    ∃ w, D.Weights p r N w ∧ (∑ b ∈ E, w b = 1) ∧ D.Limits p N E w := by
  choose w h using pair_weak ha p r hr D.f D.mf D.m D.le N
  exact ⟨w,h,D.sum_weights p r N E he h,D.triple_limit p r N E hr he h⟩

end Tower
end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangePolynomial -/

/-! # Projection of the triple law and the two class inclusions -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology

namespace LightMixing.Exchange

noncomputable section

local instance : Countable Z := Multiplicative.toAdd.injective.countable

variable {X I J : Type*} [MeasurableSpace X] {S : Mixing.System Z X}

/-- A positive finite sum of powers is a particular class C limit. -/
def PolynomialLimit (S : Mixing.System Z X) : Prop :=
  ∃ p ∈ freeUltrafilters Z, ∃ (E : Finset ℤ) (w : ℤ → ℝ),
    (∀ i ∈ E, 0 < w i) ∧ (∑ i ∈ E, w i = 1) ∧
    ∀ f, ultrafilterOperator S.koopmanRep p f = ∑ i ∈ E, w i • S.koopmanRep (time i) f

def Conclusions {X : Type} [MeasurableSpace X] (S : Mixing.System Z X) : Prop :=
  S.IsSupportGenerated (freeUltrafilters Z) ∧ PolynomialLimit S ∧ InLightComplementMultipliers S

theorem regroup (E : Finset J) (w : J → ℝ) (k : J → ℤ)
    (hw : ∀ j ∈ E, 0 ≤ w j) (hs : ∑ j ∈ E, w j = 1) :
    ∃ (F : Finset ℤ) (a : ℤ → ℝ), (∀ i ∈ F, 0 < a i) ∧ (∑ i ∈ F, a i = 1) ∧
      ∀ b : ℤ → ℝ, ∑ i ∈ F, a i*b i = ∑ j ∈ E, w j*b (k j) := by
  let a (i : ℤ) := ∑ j ∈ E with k j = i, w j
  let F := E.image k
  have ha (i : ℤ) : 0 ≤ a i := Finset.sum_nonneg fun j hj ↦ hw j (Finset.mem_filter.mp hj).1
  have hm : ∀ j ∈ E, k j ∈ F := fun j hj ↦ Finset.mem_image_of_mem k hj
  refine ⟨F.filter (fun i ↦ 0 < a i),a,fun _ hi ↦ (Finset.mem_filter.mp hi).2,?_,?_⟩
  · rw [Finset.sum_filter_of_ne (fun i _ h ↦ lt_of_le_of_ne (ha i) h.symm)]
    exact (Finset.sum_fiberwise_of_maps_to hm w).trans hs
  intro b
  rw [Finset.sum_filter_of_ne (f := fun i ↦ a i * b i) (fun i _ h ↦ lt_of_le_of_ne (ha i) (left_ne_zero_of_mul h).symm),
    ← Finset.sum_fiberwise_of_maps_to hm (fun j ↦ w j*b (k j))]
  apply Finset.sum_congr rfl
  intro i _
  unfold a
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]

theorem polynomial_of_rectangles (p : Ultrafilter Z) (hp : p ∈ freeUltrafilters Z)
    (E : Finset J) (w : J → ℝ) (k : J → ℤ)
    (hw : ∀ j ∈ E, 0 ≤ w j) (hs : ∑ j ∈ E, w j = 1)
    (h : ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto (fun g ↦ S.measure.real (A ∩ S.act g ⁻¹' B)) (p : Filter Z)
        (𝓝 (∑ j ∈ E, w j * S.measure.real (A ∩ S.act (time (k j)) ⁻¹' B)))) :
    PolynomialLimit S := by
  obtain ⟨F,a,ha,hf,hb⟩ := regroup E w k hw hs
  have hr : FiniteRectangleLimit S p (fun i : F ↦ a i) (fun i ↦ S.act (time i)) := by
    intro A B hA hB
    rw [Finset.sum_coe_sort F (fun i ↦ a i * S.measure.real (A ∩ S.act (time i) ⁻¹' B)),
      hb (fun i ↦ S.measure.real (A ∩ S.act (time i) ⁻¹' B))]
    exact h A B hA hB
  refine ⟨p,hp,F,a,ha,hf,?_⟩
  intro f
  rw [← Finset.sum_coe_sort F (fun i ↦ a i • S.koopmanRep (time i) f)]
  exact hr.operator (fun i ↦ S.preserves (time i)) f

theorem escape (d : ℤ) (hd : d ≠ 0) (p : Ultrafilter I) (N : I → ℤ)
    (h : Tendsto N (p : Filter I) atTop) :
    p.map (fun i ↦ time (d*N i)) ∈ freeUltrafilters Z := by
  have hi : Function.Injective (fun n : ℤ ↦ time (d*n)) :=
    fun _ _ he ↦ mul_left_cancel₀ hd (congrArg Multiplicative.toAdd he)
  change ((p.map (fun i ↦ time (d*N i)) : Ultrafilter Z) : Filter Z) ≤ cofinite
  rw [Ultrafilter.coe_map]
  exact hi.tendsto_cofinite.comp (h.mono_right atTop_le_cofinite)

theorem Tower.polynomial (D : Tower S) (p : Ultrafilter I) (r : I → Approx D.a) (N : I → ℤ)
    (E : Finset (ℤ × ℤ)) (ha : Irrational D.a)
    (hr : Tendsto (fun n ↦ (r n).q) (p : Filter I) atTop) (he : D.RangeBound r N E)
    (hn : Tendsto N (p : Filter I) atTop) :
    PolynomialLimit S := by
  obtain ⟨w,hw,hs,ht⟩ := D.triple p r N E ha hr he
  have hu : D.d ≠ 0 := by rcases D.unit with h|h <;> rw [h] <;> norm_num
  apply polynomial_of_rectangles _ (escape D.d hu p N hn) E w D.first
    (fun i _ ↦ (hw i).1) hs
  intro A B hA hB
  rw [Ultrafilter.coe_map,tendsto_map'_iff]
  simpa only [trip,preimage_univ,inter_univ,Function.comp_def] using
    ht A B univ hA hB MeasurableSet.univ

variable {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] {U : Mixing.System Z Y}

theorem conclusions (hh : U.IsSupportGenerated (freeUltrafilters Z)) (hc : PolynomialLimit U) :
    Conclusions U :=
  ⟨hh,hc,(theoremA_inclusions U).2 ((theoremA_inclusions U).1
    (Mixing.System.inSupportClosure_of_generated hh))⟩

theorem PolynomialLimit.conclusions (hc : PolynomialLimit U)
    (hf : ∀ᵐ x ∂U.measure, ∀ n : ℤ, n ≠ 0 → U.act (time n) x ≠ x) :
    Conclusions U := by
  apply Exchange.conclusions _ hc
  obtain ⟨p,hp,F,a,ha,hs,h⟩ := hc
  have hne : F.Nonempty := Finset.nonempty_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  exact lemma5_1 U hf hp F hne a ha h

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeBounded -/

/-! # Uniformly bounded height errors give a finite limit of powers -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology

namespace LightMixing.Exchange

noncomputable section

variable {X I : Type*} [MeasurableSpace X] {S : Mixing.System Z X}

namespace Tower

variable (D : Tower S)

theorem height_bounds (q : ℕ) (x : T) :
    q ≤ height D.a D.f q x ∧ height D.a D.f q x ≤ q*D.m := by
  induction q with
  | zero => simp [height]
  | succ q ih =>
    rw [height_succ,Nat.succ_mul]
    exact ⟨Nat.add_le_add ih.1 (D.pos _),Nat.add_le_add ih.2 (D.le _)⟩

theorem range (r : I → Approx D.a) (N : I → ℤ) (K : ℤ)
    (h : ∀ n x, |(height D.a D.f (r n).q x : ℤ) - N n| ≤ K) :
    D.RangeBound r N ((Finset.Icc (-K) K) ×ˢ (Finset.Icc (-K) K)) := by
  intro n x
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp (h n x)),
    Finset.mem_Icc.mpr (abs_le.mp (h n _))⟩

theorem centered_escapes (r : I → Approx D.a) (N : I → ℤ) (K : ℤ)
    (h : ∀ n x, |(height D.a D.f (r n).q x : ℤ) - N n| ≤ K)
    {l : Filter I} (hr : Tendsto (fun n ↦ (r n).q) l atTop) :
    Tendsto N l atTop := by
  have hq : Tendsto (fun n ↦ ((r n).q:ℤ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hr
  refine tendsto_atTop_mono ?_ (tendsto_atTop_add_const_right l (-K) hq)
  intro n
  have h₁ := (abs_le.mp (h n 0)).2
  have h₂ := (D.height_bounds (r n).q 0).1
  omega

theorem polynomial_bounded (ha : Irrational D.a)
    (p : Ultrafilter I) (r : I → Approx D.a) (N : I → ℤ) (K : ℤ)
    (h : ∀ n x, |(height D.a D.f (r n).q x : ℤ) - N n| ≤ K)
    (hr : Tendsto (fun n ↦ (r n).q) (p : Filter I) atTop) :
    PolynomialLimit S :=
  D.polynomial p r N _ ha hr (D.range r N K h) (D.centered_escapes r N K h hr)

theorem polynomial_discrepancy (ha : Irrational D.a) (M C : ℝ)
    (h : ∀ (r : Approx D.a) x, |(height D.a D.f r.q x : ℝ) - r.q*M| ≤ C) :
    PolynomialLimit S := by
  obtain ⟨r,hr⟩ := good_returns ha
  let N (n : ℕ) := ⌊(r n).q*M⌋
  let K := ⌈C⌉+1
  let p : Ultrafilter ℕ := Ultrafilter.of atTop
  have hp : (p : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  refine D.polynomial_bounded ha p r N K ?_ (hr.mono_left hp)
  intro n x
  have he := abs_le.mp (h (r n) x)
  have hK := Int.le_ceil C
  have hlo := Int.floor_le ((r n).q*M)
  have hup := Int.lt_floor_add_one ((r n).q*M)
  have hu : |(height D.a D.f (r n).q x : ℝ) - (N n:ℝ)| ≤ (K:ℝ) := by
    rw [abs_le]
    dsimp only [K,N]
    push_cast
    constructor <;> linarith
  exact_mod_cast hu

theorem polynomial_step (ha : Irrational D.a) {J : Type*} [Fintype J] (b : J → Step)
    (h : D.f = stepRoof b) : PolynomialLimit S := by
  apply D.polynomial_discrepancy ha (∑ j, (b j).mean) (∑ j, 10*((b j).level : ℝ))
  rw [h]
  exact discrepancy b

end Tower
end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangePeriodic -/

/-! # Rigidity and periodic tower codes -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology

namespace LightMixing.Exchange

noncomputable section

variable {X : Type} [MeasurableSpace X] {S : Mixing.System Z X}

theorem act_zero (x : X) : S.act (time 0) x = x := congrFun S.act_one x

theorem act_comm (i j : ℤ) (x : X) :
    S.act (time i) (S.act (time j) x) = S.act (time j) (S.act (time i) x) := by
  rw [← Tower.act_add,← Tower.act_add,add_comm]

theorem fixed_nat {x : X} {d : ℤ} (h : S.act (time d) x = x) (n : ℕ) :
    S.act (time (d*n)) x = x := by
  induction n with
  | zero => rw [Nat.cast_zero,mul_zero,act_zero]
  | succ n ih => rw [Nat.cast_succ,mul_add,mul_one,Tower.act_add,h,ih]

theorem fixed_int {x : X} {d : ℤ} (h : S.act (time d) x = x) (n : ℤ) :
    S.act (time (d*n)) x = x := by
  rcases Int.eq_nat_or_neg n with ⟨m,rfl|rfl⟩
  · exact fixed_nat h _
  have h' : S.act (time (-d)) x = x := by
    calc
      _ = S.act (time (-d)) (S.act (time d) x) := by rw [h]
      _ = x := by rw [← Tower.act_add,neg_add_cancel,act_zero]
  rw [mul_neg,← neg_mul]
  exact fixed_nat h' _

theorem rigid_conclusions [StandardBorelSpace X] (p : Ultrafilter Z) (hp : p ∈ freeUltrafilters Z)
    (h : ∀ A B : Set X, MeasurableSet A → MeasurableSet B →
      Tendsto (fun g ↦ S.measure.real (A ∩ S.act g ⁻¹' B)) (p : Filter Z)
        (𝓝 (S.measure.real (A ∩ B)))) : Conclusions S := by
  have hr : FiniteRectangleLimit S p (fun _ : Unit ↦ 1) (fun _ ↦ id) := by
    intro A B hA hB
    simpa using h A B hA hB
  have hi (f) : ultrafilterOperator S.koopmanRep p f = f := by
    rw [hr.operator (fun _ ↦ MeasurePreserving.id _),Fintype.sum_unique,one_smul]
    rw [Lp.compMeasurePreserving_id]
    rfl
  apply conclusions (S.supportGenerated_of_identity hp (ContinuousLinearMap.ext hi))
  refine ⟨p,hp,{0},fun _ ↦ 1,fun _ _ ↦ one_pos,by simp,?_⟩
  intro f
  rw [hi,Finset.sum_singleton,one_smul,show time 0 = 1 from rfl,map_one]
  rfl

theorem periodic_conclusions [StandardBorelSpace X] (d : ℤ) (hd : d ≠ 0)
    (hf : ∀ᵐ x ∂S.measure, S.act (time d) x = x) : Conclusions S := by
  let p : Ultrafilter ℕ := Ultrafilter.of atTop
  have hp : (p : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  apply rigid_conclusions _ (escape d hd p (fun n ↦ (n : ℤ))
    (tendsto_natCast_atTop_atTop.mono_left hp))
  intro A B _ _
  rw [Ultrafilter.coe_map,tendsto_map'_iff]
  refine (tendsto_const_nhds (x := S.measure.real (A ∩ B))).congr (fun n ↦ ?_)
  apply measureReal_congr
  filter_upwards [hf] with x hx
  exact propext (show x ∈ A ∩ B ↔ x ∈ A ∩ S.act (time (d*n)) ⁻¹' B by
    rw [mem_inter_iff,mem_inter_iff,mem_preimage,fixed_nat hx n])

namespace Tower

variable (D : Tower S)

theorem ae_lift {P : X → Prop} (hm : MeasurableSet {x | P x})
    (h : ∀ u, ∀ᵐ x ∂(volume : Measure T), u < D.f x → P (D.level u x)) :
    ∀ᵐ y ∂S.measure, P y := by
  apply ae_iff.mpr
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  rw [D.law {x | ¬ P x} hm.compl]
  suffices ∀ u, volume.real (D.cell u {x | ¬ P x}) = 0 by
    simp only [this,Finset.sum_const_zero,mul_zero]
  intro u
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
  apply measure_mono_null (t := {x | ¬ (u < D.f x → P (D.level u x))}) _ (ae_iff.mp (h u))
  exact fun _ hx hh ↦ hx.2 (hh hx.1)

theorem direction_ne : D.d ≠ 0 := by rcases D.unit with h|h <;> rw [h] <;> norm_num

theorem period_of_rotation [StandardBorelSpace X] (q : ℕ) (hq : 0 < q) (he : q • (D.a : T) = 0) :
    ∀ᵐ x ∂S.measure, S.act (time (D.d * ((q*D.m).factorial : ℤ))) x = x := by
  apply D.ae_lift (measurableSet_eq_fun (S.preserves _).measurable measurable_id)
  intro u
  apply Eventually.of_forall
  intro x _
  have hb := D.height_bounds q x
  obtain ⟨k,hk⟩ := Nat.dvd_factorial (hq.trans_le hb.1) hb.2
  have hf : S.act (time (D.d * (height D.a D.f q x : ℤ))) (D.z x) = D.z x := by
    simpa only [visit,he,add_zero,level,atLevel] using D.level_height q x
  unfold level atLevel
  rw [act_comm,hk,Nat.cast_mul,← mul_assoc,fixed_nat hf k,id_eq]

theorem rational [StandardBorelSpace X] (ha : ¬ Irrational D.a) : Conclusions S := by
  have hq := Nat.pos_of_ne_zero (mt infinite_order_iff.mp ha)
  exact periodic_conclusions _ (mul_ne_zero D.direction_ne
    (Int.ofNat_ne_zero.mpr (Nat.factorial_pos _).ne'))
    (D.period_of_rotation _ hq (addOrderOf_nsmul_eq_zero _))

end Tower
end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeFree -/

/-! # Aperiodicity of an irrational tower with an injective base -/

section

open MeasureTheory Filter Set Mixing

namespace LightMixing.Exchange

noncomputable section

variable {X : Type} [MeasurableSpace X] {S : Mixing.System Z X}

theorem not_fixed_of_injective {x : X} (t : ℕ → ℤ)
    (hi : Function.Injective fun n ↦ S.act (time (t n)) x)
    {d : ℤ} (hd : d ≠ 0) : S.act (time d) x ≠ x := by
  intro h
  have : NeZero d.natAbs := ⟨Int.natAbs_ne_zero.mpr hd⟩
  let f (n : ℕ) := (t n : ZMod d.natAbs)
  have hfin : Function.Injective f := by
    intro i j hij
    apply hi
    have hm := (ZMod.intCast_eq_intCast_iff_dvd_sub (t i) (t j) d.natAbs).mp hij
    have hdiv : d ∣ (d.natAbs:ℤ) := by
      rw [Int.natCast_natAbs]
      rcases le_total 0 d with h|h
      · rw [abs_of_nonneg h]
      rw [abs_of_nonpos h,dvd_neg]
    obtain ⟨k,hk⟩ := hdiv.trans hm
    have he : t j = t i + d*k := by omega
    dsimp only
    rw [he,Tower.act_add,fixed_int h k]
  exact (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)
    (by let _ := Finite.of_injective f hfin; exact Set.finite_univ)

theorem visit_inj {a : ℝ} (ha : Irrational a) (x : T) :
    Function.Injective (fun n : ℕ ↦ visit a n x) := by
  intro m n h
  have hm : (m:ℤ) • (a:T) = (n:ℤ) • (a:T) := by
    rw [natCast_zsmul,natCast_zsmul]
    exact add_left_cancel h
  have hd := addOrderOf_dvd_sub_iff_zsmul_eq_zsmul.mpr hm
  rw [infinite_order_iff.mpr ha, Nat.cast_zero,zero_dvd_iff,sub_eq_zero] at hd
  exact Int.ofNat_inj.mp hd

namespace Tower

variable (D : Tower S)

theorem ae_free [StandardBorelSpace X] (ha : Irrational D.a)
    (hz : Function.Injective D.z) :
    ∀ᵐ x ∂S.measure, ∀ n : ℤ, n ≠ 0 → S.act (time n) x ≠ x := by
  refine D.ae_lift ?_ ?_
  · simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact (measurableSet_eq_fun (S.preserves _).measurable measurable_id).compl
  intro u
  refine Eventually.of_forall fun x _ n hn ↦
    not_fixed_of_injective (fun k ↦ D.d * height D.a D.f k x) ?_ hn
  intro i j he
  have h (k : ℕ) : S.act (time (D.d * height D.a D.f k x)) (D.level u x) =
      S.act (time (D.d*u)) (D.z (visit D.a k x)) := by
    rw [← D.level_height]
    exact act_comm _ _ _
  dsimp only at he
  rw [h i,h j] at he
  apply visit_inj ha x
  apply hz
  have hc := congrArg (S.act (time (-(D.d*u)))) he
  rw [← Tower.act_add,← Tower.act_add,neg_add_cancel,act_zero,act_zero] at hc
  exact hc

/-- Proposition 5.4 for integer towers, with any finite collection of
half-open steps. Their sum is the roof. -/
theorem step_conclusions [StandardBorelSpace X] (hz : Function.Injective D.z)
    {J : Type*} [Fintype J] (b : J → Step) (h : D.f = stepRoof b) :
    Conclusions S := by
  by_cases ha : Irrational D.a
  · exact (D.polynomial_step ha b h).conclusions (D.ae_free ha hz)
  exact D.rational ha

end Tower
end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeReversal -/

/-! # The three-interval reversal as a rotation tower -/

section

open MeasureTheory Filter Set Mixing

namespace LightMixing.Exchange

noncomputable section

variable {S : Mixing.System Z ℝ}

/-- Probability measure supported on the half-open interval [0,L). -/
def normalized (S : Mixing.System Z ℝ) (L : ℝ) : Prop :=
  ∀ A : Set ℝ, MeasurableSet A →
    S.measure.real A = (1/L)*volume.real (Ico 0 L ∩ A)

def reversal (S : Mixing.System Z ℝ) (d : ℤ) (a b c : ℝ) : Prop :=
  ∀ x ∈ Ico 0 (a+b+c), S.act (time d) x = Interval.reverseThree a b c x

def shortRoof (a L : ℝ) (x : T) : ℕ := if chart 0 L x < a then 2 else 1

theorem short_meas (a L : ℝ) : Measurable (shortRoof a L) :=
  Measurable.ite (measurableSet_lt (chart_meas _ _) measurable_const) measurable_const measurable_const

theorem short_step {a L : ℝ} (ha : 0 < a) (hl : a < L) :
    ∃ b : Bool → Step, shortRoof a L = stepRoof b := by
  have hL := ha.trans hl
  let b : Bool → Step
    | false => ⟨0,1,1,le_rfl,le_rfl,zero_le_one⟩
    | true => ⟨0,a/L,1,le_rfl,((div_lt_one hL).mpr hl).le,(div_pos ha hL).le⟩
  refine ⟨b,?_⟩
  funext x
  have hs : chart 0 L x < a ↔ rep x < a/L := by
    rw [chart,zero_add,mul_comm,lt_div_iff₀ hL]
  simp only [shortRoof,hs,stepRoof,Fintype.sum_bool,Step.value,b,Set.mem_Ico,
    (rep_mem x).1,(rep_mem x).2,true_and,ite_true]
  split <;> rfl

theorem inter_split {a b c : ℝ} (ha : a ≤ b) (hb : b ≤ c) {A : Set ℝ}
    (hA : MeasurableSet A) :
    volume.real (Ico a c ∩ A) = volume.real (Ico a b ∩ A) + volume.real (Ico b c ∩ A) := by
  rw [← Ico_union_Ico_eq_Ico ha hb,union_inter_distrib_right]
  apply measureReal_union
  · apply Set.disjoint_left.mpr
    exact fun _ hx hy ↦ hx.1.2.not_ge hy.1.1
  · exact measurableSet_Ico.inter hA
  · exact (lt_of_le_of_lt (measure_mono inter_subset_left) measure_Ico_lt_top).ne
  · exact (lt_of_le_of_lt (measure_mono inter_subset_left) measure_Ico_lt_top).ne

variable {a b c : ℝ} {d : ℤ}

theorem short_return (ha : 0 < a) (hb : 0 < b) (hac : a < c) (hr : reversal S d a b c)
    (x : T) :
    atLevel S d (chart 0 (b+c)) (shortRoof a (b+c) x) x =
      chart 0 (b+c) (x + (((c-a)/(b+c):ℝ) : T)) := by
  have hL : 0 < b+c := by linarith
  have hx := chart_zero_mem hL x
  have hy : chart 0 (b+c) x ∈ Ico 0 (a+b+c) := ⟨hx.1,by linarith [hx.2]⟩
  have hh := Interval.reverseThree_induced a b c ha hb hac hx
  rw [chart_rotate _ hL (by linarith : 0 ≤ c-a) (by linarith),zero_add]
  unfold shortRoof atLevel
  split
  next h =>
    rw [show d * ((2:ℕ):ℤ) = d+d by ring,Tower.act_add,hr _ hy,hr _ ⟨hL.le.trans (hh.2.1 h).1.1,(hh.2.1 h).1.2⟩]
    exact (hh.2.1 h).2
  next h =>
    rw [Nat.cast_one,mul_one,hr _ hy]
    exact hh.2.2 (le_of_not_gt h)

theorem short_law (ha : 0 < a) (hb : 0 < b) (hac : a < c) (hr : reversal S d a b c)
    (hn : normalized S (a+b+c)) (A : Set ℝ) (hA : MeasurableSet A) :
    S.measure.real A = ((b+c)/(a+b+c)) *
      ∑ u ∈ Finset.range 2, volume.real (slice S d (chart 0 (b+c)) (shortRoof a (b+c)) u A) := by
  let L := b+c
  have hL : 0 < L := by unfold L; linarith
  let F := chart 0 L
  let B := Ico 0 a ∩ (fun t : ℝ ↦ L+t) ⁻¹' A
  have hm : MeasurableSet B := measurableSet_Ico.inter ((measurable_const.add measurable_id) hA)
  have h₀ : slice S d F (shortRoof a L) 0 A = F ⁻¹' A := by
    ext x
    have hp : 0 < shortRoof a L x := by unfold shortRoof; split <;> decide
    simp only [slice,mem_inter_iff,mem_ofPred_eq,hp,true_and,atLevel,Nat.cast_zero,mul_zero,
      show time 0 = 1 from rfl,S.act_one,id_eq,mem_preimage]
  have h₁ : slice S d F (shortRoof a L) 1 A = F ⁻¹' B := by
    ext x
    have hx : F x ∈ Ico 0 L := chart_zero_mem hL x
    have hs : F x ∈ Ico 0 (a+b+c) := ⟨hx.1,by unfold L at hx; linarith [hx.2]⟩
    change 1 < (if F x < a then 2 else 1 : ℕ) ∧ S.act (time (d*↑(1:ℕ))) (F x) ∈ A ↔
      F x ∈ Ico 0 a ∧ L+F x ∈ A
    rw [Nat.cast_one,mul_one,hr _ hs,Interval.reverseThree,mem_Ico,and_iff_right hx.1]
    by_cases he : F x < a
    · simp [he,add_comm (F x),L]
    simp [he]
  have hB : volume.real (Ico 0 L ∩ B) = volume.real (Ico L (a+b+c) ∩ A) := by
    rw [← translate_volume L _ (measurableSet_Ico.inter hA)]
    congr 1
    ext x
    simp only [B,mem_inter_iff,mem_Ico,mem_preimage,L]
    constructor <;> rintro ⟨⟨h,h'⟩,h''⟩
    · exact ⟨⟨by linarith,by linarith [h''.1.2]⟩,h''.2⟩
    · exact ⟨⟨by linarith,by linarith⟩,⟨by constructor <;> linarith,h''⟩⟩
  have hF (D : Set ℝ) (hD : MeasurableSet D) :
      L * volume.real (F ⁻¹' D) = volume.real (Ico 0 L ∩ D) := by
    simpa only [zero_add] using chart_volume 0 hL hD
  rw [hn _ hA,inter_split hL.le (by unfold L; linarith) hA,← hB,← hF _ hm,← hF _ hA,
    Finset.sum_range_succ,Finset.sum_range_one,h₀,h₁]
  unfold L
  ring

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangePatch -/

/-! # Rotations, including a single rotating component of a reducible exchange -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology symmDiff

namespace LightMixing.Exchange

noncomputable section

variable {S : Mixing.System Z ℝ}

theorem returns (a : ℝ) :
    ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧
      Tendsto (fun n ↦ q n • (a : T)) atTop (𝓝 0) := by
  by_cases ha : Irrational a
  · obtain ⟨r,hr⟩ := good_returns ha
    exact ⟨_,hr,return_tendsto r hr⟩
  let m := addOrderOf (a : T)
  have hm : 0 < m := Nat.pos_of_ne_zero (mt infinite_order_iff.mp ha)
  refine ⟨fun n ↦ n*m,tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right n hm) tendsto_id,?_⟩
  simp only [mul_smul,m,addOrderOf_nsmul_eq_zero,smul_zero]
  exact tendsto_const_nhds

theorem normalized.ae {L : ℝ} (hn : normalized S L) :
    ∀ᵐ x ∂S.measure, x ∈ Ico 0 L := by
  apply ae_iff.mpr
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  change S.measure.real (Ico 0 L)ᶜ = 0
  rw [hn _ measurableSet_Ico.compl,inter_compl_self,measureReal_empty,mul_zero]

def patch (S : Mixing.System Z ℝ) (L u M d : ℝ) : Prop :=
  (∀ x ∈ Ico 0 L, x ∉ Ico u (u+M) → S.act (time 1) x = x) ∧
  (∀ x ∈ Ico u (u+M), S.act (time 1) x = u + Interval.rotate M d (x-u))

variable {L u M d : ℝ}

theorem patch.act_chart (h : patch S L u M d) (hm : 0 < M)
    (hd : 0 ≤ d) (hd' : d < M) (n : ℕ) (x : T) :
    S.act (time n) (chart u M x) = chart u M (x+n • ((d/M:ℝ):T)) := by
  induction n with
  | zero => rw [Nat.cast_zero,act_zero,zero_smul,add_zero]
  | succ n ih =>
    rw [Nat.cast_succ,add_comm _ (1:ℤ),Tower.act_add,ih,h.2 _ (chart_mem u hm _),
      succ_nsmul,← add_assoc,chart_rotate _ hm hd hd']
    simp only [chart,add_sub_cancel_left,zero_add]

theorem patch.symmDiff (h : patch S L u M d) (hn : normalized S L)
    (hl : 0 < L) (hm : 0 < M) (hd : 0 ≤ d) (hd' : d < M)
    {q : ℕ → ℕ} (hq : Tendsto (fun n ↦ q n • ((d/M:ℝ):T)) atTop (𝓝 0))
    {A : Set ℝ} (ha : MeasurableSet A) :
    Tendsto (fun n ↦ S.measure.real ((S.act (time (q n)) ⁻¹' A) ∆ A)) atTop (𝓝 0) := by
  let E (n : ℕ) := (S.act (time (q n)) ⁻¹' A) ∆ A
  have he (n : ℕ) : MeasurableSet (E n) := ((S.preserves _).measurable ha).symmDiff ha
  have htr := translate_event hq (chart_meas u M ha)
  have hh := (tendsto_const_nhds (x := 1/L)).mul ((tendsto_const_nhds (x := M)).mul htr)
  rw [mul_zero,mul_zero] at hh
  apply squeeze_zero (fun _ ↦ measureReal_nonneg) _ hh
  intro n
  rw [hn _ (he n)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have heq : chart u M ⁻¹' E n =
      ((fun x ↦ x + q n • ((d/M:ℝ):T)) ⁻¹' (chart u M ⁻¹' A)) ∆ (chart u M ⁻¹' A) := by
    ext x
    simp only [E,mem_preimage,mem_symmDiff,h.act_chart hm hd hd']
  rw [← heq,chart_volume u hm (he n)]
  apply measureReal_mono _ ((lt_of_le_of_lt (measure_mono inter_subset_left) measure_Ico_lt_top).ne)
  rintro x ⟨hx,hx'⟩
  refine ⟨?_,hx'⟩
  by_contra hnot
  have hf := fixed_nat (h.1 x hx hnot) (q n)
  rw [one_mul] at hf
  simp only [E,mem_symmDiff,mem_preimage,hf] at hx'
  tauto

theorem patch.conclusions (h : patch S L u M d) (hn : normalized S L)
    (hl : 0 < L) (hm : 0 < M) (hd : 0 ≤ d) (hd' : d < M) :
    Conclusions S := by
  obtain ⟨q,hq,ht⟩ := returns (d/M)
  let p : Ultrafilter ℕ := Ultrafilter.of atTop
  have hp : (p : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hq' : Tendsto (fun n ↦ (q n : ℤ)) (p : Filter ℕ) atTop :=
    tendsto_natCast_atTop_atTop.comp (hq.mono_left hp)
  apply rigid_conclusions _ (escape 1 one_ne_zero p _ hq')
  intro A B ha hb
  rw [Ultrafilter.coe_map,tendsto_map'_iff]
  simp only [one_mul,Function.comp_def]
  refine tendsto_events (fun _ ↦ ha.inter ((S.preserves _).measurable hb))
    (fun _ ↦ ha.inter hb) ?_ ((h.symmDiff hn hl hm hd hd' ht hb).mono_left hp)
    tendsto_const_nhds
  intro n x hx
  simp only [mem_symmDiff,mem_inter_iff] at hx ⊢
  tauto

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeThree -/

/-! # Proposition 5.4 for all three-interval exchanges -/

section

open MeasureTheory Filter Set Mixing

namespace LightMixing.Exchange

noncomputable section

variable {S : Mixing.System Z ℝ} {a b c : ℝ} {d : ℤ}

def shortTower (ha : 0 < a) (hb : 0 < b) (hac : a < c) (hd : d = 1 ∨ d = -1)
    (hr : reversal S d a b c) (hn : normalized S (a+b+c)) : Tower S where
  a := (c-a)/(b+c)
  f := shortRoof a (b+c)
  z := chart 0 (b+c)
  m := 2
  d := d
  c := (b+c)/(a+b+c)
  mf := short_meas _ _
  mz := chart_meas _ _
  pos := by intro x; unfold shortRoof; split <;> decide
  le := by intro x; unfold shortRoof; split <;> decide
  unit := hd
  normal := div_pos (by linarith) (by linarith)
  base := short_return ha hb hac hr
  law := short_law ha hb hac hr hn

theorem short_conclusions (ha : 0 < a) (hb : 0 < b) (hac : a < c) (hd : d = 1 ∨ d = -1)
    (hr : reversal S d a b c) (hn : normalized S (a+b+c)) : Conclusions S := by
  obtain ⟨u,hu⟩ := short_step ha (show a < b+c by linarith)
  exact (shortTower ha hb hac hd hr hn).step_conclusions
    (chart_inj 0 (show 0 < b+c by linarith)) u hu

theorem reverse_inverse (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hr : reversal S 1 a b c) : reversal S (-1) c b a := by
  intro x hx
  have hy := (Interval.reverseThree_inducing_rotation c b a hc hb ha hx).1
  rw [show c+b+a = a+b+c by ring] at hy
  have h : S.act (time 1) (Interval.reverseThree c b a x) = x := by
    rw [hr _ hy]
    rcases hx with ⟨hx,hx'⟩
    unfold Interval.reverseThree
    split_ifs <;> linarith
  have he := congrArg (S.act (time (-1))) h
  rw [← Tower.act_add,neg_add_cancel,act_zero] at he
  exact he.symm

theorem reversal_result (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hr : reversal S 1 a b c) (hn : normalized S (a+b+c)) : Conclusions S := by
  rcases lt_trichotomy a c with h|h|h
  · exact short_conclusions ha hb h (.inl rfl) hr hn
  · subst c
    refine periodic_conclusions 2 (by decide) ?_
    filter_upwards [hn.ae] with x hx
    have hy := (Interval.reverseThree_inducing_rotation _ _ _ ha hb ha hx).1
    rw [show (2:ℤ) = 1+1 by norm_num,Tower.act_add,hr _ hx,hr _ hy]
    exact Interval.reverseThree_equal _ _ hb hx
  · exact short_conclusions hc hb h (.inr rfl) (reverse_inverse ha hb hc hr)
      (by rw [show c+b+a = a+b+c by ring]; exact hn)

/-- The six possible image orders. Five are identity, a rotation of the entire
interval, or a rotation exchanging two adjacent pieces with the third fixed. -/
inductive Three (S : Mixing.System Z ℝ) : Prop
  | reversal (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
      (hn : normalized S (a+b+c)) (hr : Exchange.reversal S 1 a b c)
  | rotation (L u M d : ℝ) (hl : 0 < L) (hm : 0 < M) (hd : 0 ≤ d) (hd' : d < M)
      (hn : normalized S L) (hr : patch S L u M d)

theorem proposition5_4 (h : Three S) : Conclusions S := by
  cases h with
  | reversal a b c ha hb hc hn hr => exact reversal_result ha hb hc hr hn
  | rotation L u M d hl hm hd hd' hn hr => exact hr.conclusions hn hl hm hd hd'

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExamplesErgodicAverage -/

section
noncomputable section
namespace LightMixing.Components
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {G X : Type*} [CommGroup G] [MeasurableSpace X] (S : Mixing.System G X)

/-- The class of representatives for which averaging preserves the
integral under *every* finite invariant law. This universal condition
allows subsequent use on singular components. -/
def Averages (A : Set X) : Set (Lp ℝ 2 S.measure) :=
  {u | ∃ f : X → ℝ, Measurable f ∧ (∀ x, ‖f x‖ ≤ 1) ∧
    (fun x ↦ u x) =ᵐ[S.measure] f ∧
    ∀ (ν : Measure X) [IsFiniteMeasure ν], (∀ g, MeasurePreserving (S.act g) ν ν) →
      ∫ x, f x ∂ν = ν.real A}

theorem averages_nonempty {A : Set X} (hA : MeasurableSet A) :
    (Averages S A).Nonempty := by
  refine ⟨indicatorConstLp 2 hA (measure_ne_top _ _) (1 : ℝ),
    A.indicator (1 : X → ℝ),measurable_const.indicator hA,?_,indicatorConstLp_coeFn,?_⟩
  · intro x
    by_cases hx : x ∈ A <;> simp [hx]
  · intro ν _ _
    exact integral_indicator_one hA

theorem averages_convex (A : Set X) : Convex ℝ (Averages S A) := by
  rintro u ⟨f,hf,hb,he,hi⟩ v ⟨k,hk,hd,he',hi'⟩ a b ha hb' hab
  refine ⟨fun x ↦ a * f x + b * k x, (measurable_const.mul hf).add
    (measurable_const.mul hk),?_,?_,?_⟩
  · intro x
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,Real.norm_eq_abs,abs_of_nonneg ha,
      Real.norm_eq_abs b,abs_of_nonneg hb']
    exact (add_le_add (mul_le_mul_of_nonneg_left (hb x) ha)
      (mul_le_mul_of_nonneg_left (hd x) hb')).trans_eq (by rwa [mul_one,mul_one])
  · filter_upwards [Lp.coeFn_add (a • u) (b • v),Lp.coeFn_smul a u,Lp.coeFn_smul b v,
      he,he'] with x h h₁ h₂ h₃ h₄
    simp only [h,Pi.add_apply,h₁,h₂,Pi.smul_apply,smul_eq_mul,h₃,h₄]
  · intro ν _ hν
    have hfi : Integrable f ν :=
      Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hb)
    have hki : Integrable k ν :=
      Integrable.of_bound hk.aestronglyMeasurable 1 (Eventually.of_forall hd)
    rw [integral_add (hfi.const_mul a) (hki.const_mul b),integral_const_mul,
      integral_const_mul,hi ν hν,hi' ν hν,← add_mul,hab,one_mul]

theorem averages_invariant (A : Set X) (g : G) :
    MapsTo (Lp.compMeasurePreserving (S.act g) (S.preserves g))
      (Averages S A) (Averages S A) := by
  rintro u ⟨f,hf,hb,he,hi⟩
  refine ⟨f ∘ S.act g,hf.comp (S.preserves g).measurable,fun _ ↦ hb _,
    (Lp.coeFn_compMeasurePreserving _ _).trans
      ((S.preserves g).quasiMeasurePreserving.ae_eq_comp he),?_⟩
  intro ν _ hν
  simp only [Function.comp_apply]
  rw [← integral_map (hν g).measurable.aemeasurable hf.aestronglyMeasurable,
    (hν g).map_eq,hi ν hν]

private theorem unique_minimum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : Set E} (hc : Convex ℝ K)
    {u v : E} (hu : u ∈ K) (hv : v ∈ K)
    (he : ‖(0 : E) - u‖ = ⨅ w : K, ‖(0 : E) - w‖)
    (hn : ‖v‖ = ‖u‖) : u = v := by
  have he' : ‖(0 : E) - v‖ = ⨅ w : K, ‖(0 : E) - w‖ := by simpa [hn] using he
  have h1 := (norm_eq_iInf_iff_real_inner_le_zero hc hu).mp he v hv
  have h2 := (norm_eq_iInf_iff_real_inner_le_zero hc hv).mp he' u hu
  have h3 : inner ℝ (u-v) (u-v) ≤ 0 := by
    rw [zero_sub,inner_neg_left,← neg_sub u v,inner_neg_right] at h1
    rw [zero_sub,inner_neg_left] at h2
    rw [inner_sub_left]
    linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    (le_antisymm h3 real_inner_self_nonneg))

theorem invariant_average {A : Set X} (hA : MeasurableSet A) :
    ∃ u ∈ closure (Averages S A), ∀ g, (fun x ↦ u (S.act g x)) =ᵐ[S.measure]
      fun x ↦ u x := by
  have hc := (averages_convex S A).closure
  obtain ⟨u,hu,he⟩ := exists_norm_eq_iInf_of_complete_convex
    (averages_nonempty S hA).closure isClosed_closure.isComplete hc 0
  refine ⟨u,hu,fun g ↦ ?_⟩
  have hv := (averages_invariant S A g).closure
    (Lp.isometry_compMeasurePreserving (S.preserves g)).continuous hu
  have hx := unique_minimum hc hu hv he (Lp.norm_compMeasurePreserving u (S.preserves g))
  have ht := Lp.coeFn_compMeasurePreserving u (S.preserves g)
  rw [← hx] at ht
  exact ht.symm

end LightMixing.Components
end
end

/-! ## LightMixing.ExamplesErgodicStatistic -/

section
noncomputable section
namespace LightMixing.Components
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {G X : Type*} [CommGroup G] [Countable G] [MeasurableSpace X] (S : Mixing.System G X)

/-- An invariant observable coding the probability of A in every
invariant probability on a common conull domain on which the observable
is constant. -/
theorem invariant_statistic {A : Set X} (hA : MeasurableSet A) :
    ∃ (L : X → ℝ) (P : X → Prop), Measurable L ∧ (∀ g, L ∘ S.act g = L) ∧
      (∀ᵐ x ∂S.measure, P x) ∧
      ∀ (ν : Measure X) [IsFiniteMeasure ν], (∀ g, MeasurePreserving (S.act g) ν ν) →
        (∀ᵐ x ∂ν, P x) → ∀ c, (∀ᵐ x ∂ν, L x = c) → ν.real A = ν.real univ * c := by
  obtain ⟨u,hu,hg⟩ := invariant_average S hA
  let D := {x | ∀ g, u (S.act g x) = u x}
  have hd : MeasurableSet D := by
    simp only [D,ofPred_forall]
    exact MeasurableSet.iInter fun g ↦ measurableSet_eq_fun
      ((Lp.stronglyMeasurable u).measurable.comp (S.preserves g).measurable)
      (Lp.stronglyMeasurable u).measurable
  let L := D.indicator (fun x ↦ u x)
  have he : ∀ᵐ x ∂S.measure, L x = u x := by
    filter_upwards [ae_all_iff.mpr hg] with x hx
    exact indicator_of_mem (show x ∈ D from hx) _
  have hl (g : G) : L ∘ S.act g = L := by
    funext x
    have hx : S.act g x ∈ D ↔ x ∈ D := by
      constructor
      · intro h t
        have hh : S.act (t*g⁻¹) (S.act g x) = S.act t x := by
          change (S.act (t*g⁻¹) ∘ S.act g) x = _
          rw [← S.act_mul,inv_mul_cancel_right]
        have hh' : S.act g⁻¹ (S.act g x) = x := by
          change (S.act g⁻¹ ∘ S.act g) x = _
          rw [← S.act_mul,inv_mul_cancel,S.act_one]; rfl
        have ht := (h (t*g⁻¹)).trans (h g⁻¹).symm
        rwa [hh,hh'] at ht
      · intro h t
        have ht := (h (t*g)).trans (h g).symm
        rwa [S.act_mul,Function.comp_apply] at ht
    by_cases h : x ∈ D
    · simp [Function.comp_apply,L,hx.mpr h,h,h g]
    simp [Function.comp_apply,L,h,hx]
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp hu
  choose f hf hb he' hi using hv
  obtain ⟨j,_,hj⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  let P (x : X) := Tendsto (fun i ↦ f (j i) x) atTop (𝓝 (L x))
  refine ⟨L,P,(Lp.stronglyMeasurable u).measurable.indicator hd,hl,?_,?_⟩
  · filter_upwards [he,hj,ae_all_iff.mpr he'] with x hx hx' hx''
    unfold P
    rw [hx]
    exact hx'.congr' (Eventually.of_forall fun i ↦ hx'' (j i))
  · intro ν _ hν hP c hC
    have hl' : ∀ᵐ x ∂ν, Tendsto (fun i ↦ f (j i) x) atTop (𝓝 c) := by
      filter_upwards [hP,hC] with x hx hx'
      rw [← hx']
      exact hx
    have hlim := tendsto_integral_of_dominated_convergence
      (μ := ν) (F := fun i ↦ f (j i)) (f := fun _ ↦ c) (fun _ ↦ 1)
      (fun i ↦ (hf (j i)).aestronglyMeasurable) (integrable_const _)
      (fun i ↦ Eventually.of_forall (hb (j i))) hl'
    simp only [fun i ↦ hi (j i) ν hν,integral_const,smul_eq_mul] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim

end LightMixing.Components
end
end

/-! ## LightMixing.ExamplesErgodicDecomposition -/

section
noncomputable section
namespace LightMixing.Components
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {G X : Type*} [CommGroup G] [m : MeasurableSpace X] (S : Mixing.System G X)

theorem ergodic_of_statistics (C : Set (Set X)) (hc : MeasurableSpace.generateFrom C = m)
    (hpi : IsPiSystem C) (d : C → ℝ)
    (hstat : ∀ (ν : Measure X) [IsFiniteMeasure ν],
      (∀ g, MeasurePreserving (S.act g) ν ν) → ν ≤ S.measure →
      ∀ A : C, ν.real A.1 = ν.real univ * d A) :
    S.IsErgodic := by
  intro E hE hinv
  let ν := S.measure.restrict E
  have hp (g : G) : MeasurePreserving (S.act g) ν ν := by
    have h := (S.preserves g).restrict_preimage hE
    rwa [Measure.restrict_congr_set (hinv g)] at h
  have he : ν = S.measure E • S.measure := by
    refine ext_of_generate_finite C hc.symm hpi ?_ ?_
    · intro A hA
      have hs := hstat S.measure S.preserves le_rfl ⟨A,hA⟩
      rw [probReal_univ,one_mul] at hs
      have hv := hstat ν hp Measure.restrict_le_self ⟨A,hA⟩
      rw [← hs] at hv
      rw [Measure.smul_apply,smul_eq_mul]
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
        (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
      rw [ENNReal.toReal_mul]
      simpa only [measureReal_def,ν,Measure.restrict_apply_univ] using hv
    · rw [Measure.smul_apply,smul_eq_mul,measure_univ (μ := S.measure),mul_one]
      exact Measure.restrict_apply_univ _
  rw [eventuallyEmptyOrUniv_iff]
  by_cases hz : S.measure E = 0
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.mp hz)
  left
  have h := congrArg (fun μ : Measure X ↦ μ Eᶜ) he
  unfold ν at h
  rw [Measure.restrict_apply hE.compl,compl_inter_self,measure_empty,
    Measure.smul_apply,smul_eq_mul] at h
  have hzero := (mul_eq_zero.mp h.symm).resolve_left hz
  exact ae_iff.mpr hzero

variable [StandardBorelSpace X] [Nonempty X] [Countable G]

/-- Existence of a genuine decomposition into ergodic probability
measures for a countable group action. The label is the collection of
universal invariant statistics on a countable π-system. -/
theorem exists_ergodic_factor :
    ∃ (C : Set (Set X)) (_ : Countable C)
      (R : Mixing.System G (C → ℝ)) (F : FactorMap S R),
      (∀ g, R.act g = id) ∧
      ∀ᵐ y ∂R.measure, ∃ hInv : ∀ g, MeasurePreserving (S.act g)
        (F.conditionalKernel y) (F.conditionalKernel y),
        (S.withInvariantMeasure (F.conditionalKernel y) hInv).IsErgodic := by
  classical
  obtain ⟨C,hc,hpi,hgen,_,hm⟩ := Flow.countable_pi_generator X
  have hcount : Countable C := hc.to_subtype
  choose L P hl hf hp hstat using fun i : C ↦ invariant_statistic S (hm _ i.2)
  let f : X → C → ℝ := fun x i ↦ L i x
  have fm : Measurable f := Measurable.of_eval hl
  have fe (g : G) : f ∘ S.act g = f := by
    funext x i
    exact congrFun (hf i g) x
  let R : Mixing.System G (C → ℝ) :=
    { measure := S.measure.map f
      probability := (Measure.isProbabilityMeasure_map_iff fm.aemeasurable).mpr inferInstance
      act := fun _ ↦ id
      act_one := rfl
      act_mul := fun _ _ ↦ rfl
      preserves := fun _ ↦ MeasurePreserving.id _ }
  let F : FactorMap S R := ⟨f,⟨fm,rfl⟩,fe⟩
  refine ⟨C,hcount,R,F,fun _ ↦ rfl,?_⟩
  have hInv : ∀ᵐ y ∂R.measure, ∀ g, MeasurePreserving (S.act g)
      (F.conditionalKernel y) (F.conditionalKernel y) := by
    refine ae_all_iff.mpr fun g ↦ ?_
    filter_upwards [F.ae_conditionalKernel_equivariant g] with y hy
    exact ⟨(S.preserves g).measurable,hy⟩
  have hP : ∀ᵐ y ∂R.measure, ∀ᵐ x ∂F.conditionalKernel y, ∀ i, P i x := by
    apply Measure.ae_ae_of_ae_comp
    rw [F.comp_conditionalKernel]
    exact ae_all_iff.mpr hp
  filter_upwards [hInv,hP,F.ae_conditionalKernel_fibre] with y hy hpy hey
  refine ⟨hy,ergodic_of_statistics _ C hgen hpi y ?_⟩
  intro ν _ hν hle A
  apply hstat A ν hν
  · exact (hpy.mono fun _ h ↦ h A).filter_mono (ae_mono hle)
  · exact (hey.mono fun _ h ↦ congrFun h A).filter_mono (ae_mono hle)

end LightMixing.Components
end
end

/-! ## LightMixing.ExchangeFive -/

/-! # The five-interval exchange with roof heights 1, 3, 2 -/

section

open MeasureTheory Filter Set Mixing
open LightMixing.Interval (alpha alpha_bounds alpha_irrational)

namespace LightMixing.Exchange

noncomputable section

variable {S : Mixing.System Z ℝ}

structure Five (S : Mixing.System Z ℝ) : Prop where
  law : normalized S 2
  step : ∀ x ∈ Ico 0 2, S.act (time 1) x = Interval.exchange alpha x

def thirds (x : T) := Interval.roof (rep x)

theorem thirds_meas : Measurable thirds := by
  unfold thirds Interval.roof
  exact Measurable.ite (measurableSet_lt rep_measurable measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt rep_measurable measurable_const)
      measurable_const measurable_const)

theorem thirds_bounds (x : T) : 0 < thirds x ∧ thirds x ≤ 3 := by
  unfold thirds Interval.roof
  split_ifs <;> decide

theorem thirds_step : ∃ b : Fin 3 → Step, thirds = stepRoof b := by
  let b : Fin 3 → Step := ![⟨0,1/3,1,le_rfl,by norm_num,by norm_num⟩,
    ⟨1/3,2/3,3,by norm_num,by norm_num,by norm_num⟩,
    ⟨2/3,1,2,by norm_num,le_rfl,by norm_num⟩]
  refine ⟨b,?_⟩
  funext x
  simp only [stepRoof,Fin.sum_univ_three,b,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Step.value,mem_Ico,thirds,Interval.roof]
  have hx := rep_mem x
  simp only [hx.1,true_and]
  by_cases h : rep x < 1/3
  · simp [-one_div,h,not_le.mpr h,not_le.mpr (show rep x < 2/3 by linarith)]
  by_cases k : rep x < 2/3
  · simp [-one_div,h,k,le_of_not_gt h,not_le.mpr k]
  simp [-one_div,h,k,le_of_not_gt k,hx.2]

namespace Five

variable (H : Five S)

include H in
theorem move (x : T) {u : ℕ} (hu : u < thirds x) :
    S.act (time 1) (Interval.coord (rep x,u)) =
      (if u+1 < thirds x then Interval.coord (rep x,u+1) else rep (x+(alpha:T))) := by
  have hh : (rep x,u) ∈ Interval.tower := ⟨rep_mem x,hu⟩
  have he : rep (x+(alpha:T)) = Interval.rotate 1 alpha (rep x) := by
    have h := chart_rotate 0 (by norm_num : (0:ℝ)<1)
      (show 0 ≤ alpha by linarith [alpha_bounds.1]) (by linarith [alpha_bounds.2]) x
    simpa only [chart,div_one,one_mul,zero_add] using h
  rw [H.step _ (Interval.coord_bijective.mapsTo hh),← Interval.exact_five_tower hh,he]
  unfold Interval.step thirds
  split <;> simp [Interval.coord]

include H in
theorem level_coord (x : T) {u : ℕ} (hu : u < thirds x) :
    atLevel S 1 rep u x = Interval.coord (rep x,u) := by
  induction u with
  | zero =>
    simp [atLevel,Interval.coord,S.act_one]
  | succ u ih =>
    have h := Nat.lt_of_succ_lt hu
    have he : atLevel S 1 rep (u+1) x = S.act (time 1) (atLevel S 1 rep u x) := by
      rw [atLevel,atLevel,Nat.cast_succ,mul_add,mul_one,add_comm,Tower.act_add]
    rw [he,ih h,H.move x h,ite_eq_left hu]

include H in
theorem base (x : T) : atLevel S 1 rep (thirds x) x = rep (x+(alpha:T)) := by
  let u := thirds x - 1
  have h : u+1 = thirds x := Nat.sub_add_cancel (thirds_bounds x).1
  have hu : u < thirds x := by omega
  have he : atLevel S 1 rep (u+1) x = S.act (time 1) (atLevel S 1 rep u x) := by
    rw [atLevel,atLevel,Nat.cast_succ,mul_add,mul_one,add_comm,Tower.act_add]
  rw [← h,he,H.level_coord x hu,H.move x hu,ite_eq_right (by omega)]

include H in
theorem slice_coord (A : Set ℝ) (hA : MeasurableSet A) (u : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : b ≤ 1)
    (hu : ∀ t ∈ Ico (0:ℝ) 1, u < Interval.roof t ↔ t ∈ Ico a b) :
    volume.real (slice S 1 rep thirds u A) =
      volume.real (Ico ((2:ℝ)*u/3+a) ((2:ℝ)*u/3+b) ∩ A) := by
  let F : ℝ → ℝ := fun t ↦ (2:ℝ)*u/3+t
  have hm : Measurable F := measurable_const.add measurable_id
  let B := Ico a b ∩ F ⁻¹' A
  have he : slice S 1 rep thirds u A = rep ⁻¹' B := by
    ext x
    change u < thirds x ∧ atLevel S 1 rep u x ∈ A ↔ rep x ∈ Ico a b ∧ F (rep x) ∈ A
    rw [← hu _ (rep_mem x)]
    by_cases hx : u < thirds x
    · rw [H.level_coord _ hx]
      simp only [F,Interval.coord,add_comm (rep x),thirds]
    exact iff_of_false (fun h ↦ hx h.1) (fun h ↦ hx h.1)
  have hmB : MeasurableSet B := measurableSet_Ico.inter (hm hA)
  have hs : B ⊆ Ico 0 1 := fun _ hx ↦ ⟨ha.trans hx.1.1,hx.1.2.trans_le hb⟩
  rw [he,rep_preserves.measureReal_preimage hmB.nullMeasurableSet,Measure.real,
    Measure.restrict_apply hmB,inter_eq_self_of_subset_left hs,← Measure.real,
    ← translate_volume ((2:ℝ)*u/3) _ (measurableSet_Ico.inter hA)]
  congr 1
  ext x
  simp only [B,F,mem_inter_iff,mem_Ico,mem_preimage,add_le_add_iff_left,add_lt_add_iff_left]

end Five
end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeFiveCode -/

/-! # The normalized law of the five-interval coding -/

section

open MeasureTheory Filter Set Mixing
open LightMixing.Interval (alpha alpha_bounds alpha_irrational)

namespace LightMixing.Exchange.Five

noncomputable section

variable {S : Mixing.System Z ℝ} (H : Five S)

include H in
theorem law_levels (A : Set ℝ) (hA : MeasurableSet A) :
    S.measure.real A = (1/2) *
      ∑ u ∈ Finset.range 3, volume.real (slice S 1 rep thirds u A) := by
  have h₀ := H.slice_coord A hA 0 0 1 le_rfl le_rfl (by
    intro t ht
    simp [ht,Interval.roof]
    split_ifs <;> decide)
  have h₁ := H.slice_coord A hA 1 (1/3) 1 (by norm_num) le_rfl (by
    intro t ht
    rw [mem_Ico,and_iff_left ht.2,Interval.roof]
    split_ifs <;> norm_num <;> linarith)
  have h₂ := H.slice_coord A hA 2 (1/3) (2/3) (by norm_num) (by norm_num) (by
    intro t _
    rw [mem_Ico,Interval.roof]
    split_ifs <;> norm_num <;> (first | constructor | intros) <;> linarith)
  norm_num at h₀ h₁ h₂
  rw [H.law _ hA,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one,h₀,h₁,h₂]
  have h := inter_split (a := 0) (b := 1) (c := 2) (by norm_num) (by norm_num) hA
  have h' := inter_split (a := 1) (b := 5/3) (c := 2) (by norm_num) (by norm_num) hA
  rw [h,h',add_assoc]

def code : Tower S where
  a := alpha
  f := thirds
  z := rep
  m := 3
  d := 1
  c := 1/2
  mf := thirds_meas
  mz := rep_measurable
  pos := fun x ↦ (thirds_bounds x).1
  le := fun x ↦ (thirds_bounds x).2
  unit := .inl rfl
  normal := by norm_num
  base := H.base
  law := H.law_levels

theorem rep_inj : Function.Injective rep :=
  fun x y h ↦ (coe_rep x).symm.trans ((congrArg (fun z : ℝ ↦ (z:T)) h).trans (coe_rep y))

include H in
theorem free : ∀ᵐ x ∂S.measure, ∀ n : ℤ, n ≠ 0 → S.act (time n) x ≠ x :=
  H.code.ae_free alpha_irrational rep_inj

include H in
theorem classes : Conclusions S := by
  obtain ⟨b,hb⟩ := thirds_step
  exact H.code.step_conclusions rep_inj b hb

end
end LightMixing.Exchange.Five
end

/-! ## LightMixing.ExchangeCuts -/

/-! # A short positive displacement can cross just one third-grid cut -/

section

open MeasureTheory Filter Set Mixing
open LightMixing.Interval (alpha)

namespace LightMixing.Exchange

noncomputable section

def window (b : ℤ) (h : ℝ) : Set T :=
  {x | rep (x + ((h-b/3 : ℝ):T)) < h}

theorem window_meas (b : ℤ) (h : ℝ) : MeasurableSet (window b h) :=
  measurableSet_lt (rep_measurable.comp (rot_preserving _).measurable) measurable_const

theorem window_size (b : ℤ) {h : ℝ} (hh : 0 < h) (hu : h < 1/3) :
    volume.real (window b h) = h := by
  let A := Ico 0 h
  have he : window b h = (fun x : T ↦ x + ((h-b/3 : ℝ):T)) ⁻¹' (rep ⁻¹' A) := by
    ext x
    exact (and_iff_right (rep_mem _).1).symm
  have ha : MeasurableSet A := measurableSet_Ico
  have hs : A ⊆ Ico 0 1 := fun x hx ↦ ⟨hx.1,by linarith [hx.2]⟩
  rw [he,(rot_preserving _).measureReal_preimage (rep_measurable ha).nullMeasurableSet,
    rep_preserves.measureReal_preimage ha.nullMeasurableSet,Measure.real,
    Measure.restrict_apply ha,inter_eq_self_of_subset_left hs]
  unfold A
  rw [Real.volume_Ico, sub_zero,ENNReal.toReal_ofReal hh.le]

theorem rep_step (x : T) {h : ℝ} (hh : 0 < h) (hu : h < 1/3) :
    rep (x+(h:T)) = if rep x+h < 1 then rep x+h else rep x+h-1 := by
  have hr : rep (x + (h:T)) = Int.fract (rep x+h) := by
    rw [← rep_coe,AddCircle.coe_add,coe_rep]
  rw [hr]
  split
  next k => exact Int.fract_eq_self.mpr ⟨add_nonneg (rep_mem x).1 hh.le,k⟩
  next k =>
    have ht : ⌊rep x+h⌋ = 1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith [(rep_mem x).2]
    rw [Int.fract,ht,Int.cast_one]

theorem wrap_iff (x : T) {h : ℝ} (hh : 0 < h) (hu : h < 1/3) :
    x ∈ window 0 h ↔ 1 ≤ rep x+h := by
  simp only [window,mem_ofPred_eq,Int.cast_zero,zero_div,sub_zero,rep_step x hh hu]
  split <;> constructor <;> intro _ <;> linarith [(rep_mem x).1,(rep_mem x).2]

theorem mid_iff (x : T) {h : ℝ} (hh : 0 < h) (hu : h < 1/3)
    (b : ℤ) (hb : b = 1 ∨ b = 2) :
    x ∈ window b h ↔ rep x < (b:ℝ)/3 ∧ (b:ℝ)/3 ≤ rep x+h := by
  have hp : 1/3 ≤ (b:ℝ)/3 ∧ (b:ℝ)/3 ≤ 2/3 := by rcases hb with rfl|rfl <;> norm_num
  have he : rep (x + ((h-b/3:ℝ):T)) = Int.fract (rep x+(h-b/3)) := by
    rw [← rep_coe,AddCircle.coe_add,coe_rep]
  simp only [window,mem_ofPred_eq,he]
  have hx := rep_mem x
  by_cases hv : (b:ℝ)/3 ≤ rep x+h
  · rw [Int.fract_eq_self.mpr ⟨by linarith,by linarith [hx.2]⟩,and_iff_left hv]
    constructor <;> intro _ <;> linarith
  have hf : ⌊rep x+(h-b/3)⌋ = -1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith [hx.1]
  rw [Int.fract,hf]
  push_cast
  exact iff_of_false (by linarith [hx.1]) (fun h ↦ hv h.2)

def jump (x : T) (h : ℝ) : ℤ := (thirds (x+(h:T)) : ℤ) - thirds x

theorem jump_up {x : T} {h : ℝ} (hh : 0 < h) (hu : h < 1/3)
    (hx : x ∈ window 1 h) : jump x h = 2 := by
  obtain ⟨h₁,h₂⟩ := (mid_iff x hh hu _ (.inl rfl)).mp hx
  push_cast at h₁ h₂
  rw [jump,thirds,thirds,rep_step x hh hu,ite_eq_left (by linarith),Interval.roof,Interval.roof,
    ite_eq_left h₁,ite_eq_right h₂.not_gt,ite_eq_left (by linarith)]
  norm_num

theorem jump_down {x : T} {h : ℝ} (hh : 0 < h) (hu : h < 1/3)
    (hx : x ∈ window 2 h) : jump x h = -1 := by
  obtain ⟨h₁,h₂⟩ := (mid_iff x hh hu _ (.inr rfl)).mp hx
  push_cast at h₁ h₂
  rw [jump,thirds,thirds,rep_step x hh hu,ite_eq_left (by linarith),Interval.roof,Interval.roof]
  split_ifs <;> first | norm_num; done | exfalso; linarith

theorem jump_cases (x : T) {h : ℝ} (hh : 0 < h) (hu : h < 1/3) (hn : jump x h ≠ 0) :
    (jump x h = 2 ∨ jump x h = -1) ∧ ∃ b, x ∈ window b h := by
  by_cases h₀ : x ∈ window 0 h
  · refine ⟨.inr ?_,0,h₀⟩
    have hw := (wrap_iff x hh hu).mp h₀
    rw [jump,thirds,thirds,rep_step x hh hu,ite_eq_right hw.not_gt,Interval.roof,Interval.roof]
    split_ifs <;> first | norm_num; done | exfalso; linarith [(rep_mem x).2]
  by_cases h₁ : x ∈ window 1 h
  · exact ⟨.inl (jump_up hh hu h₁),1,h₁⟩
  by_cases h₂ : x ∈ window 2 h
  · exact ⟨.inr (jump_down hh hu h₂),2,h₂⟩
  rw [wrap_iff x hh hu] at h₀
  rw [mid_iff x hh hu _ (.inl rfl)] at h₁
  rw [mid_iff x hh hu _ (.inr rfl)] at h₂
  push_cast at h₁ h₂
  exfalso
  apply hn
  rw [jump,thirds,thirds,rep_step x hh hu,ite_eq_left (lt_of_not_ge h₀),Interval.roof,Interval.roof]
  push Not at h₁ h₂
  split_ifs <;> first | norm_num; done | exfalso; grind

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeQuadratic -/

/-! # A subsequence of approximations with prescribed sign and residue -/

section

open Filter LightMixing.Interval

namespace LightMixing.Exchange

noncomputable section

theorem quadratic : 11*alpha^2-19*alpha+7 = 0 := by
  unfold alpha
  linear_combination Real.sq_sqrt (show (0:ℝ) ≤ 53 by norm_num) / 44

/-- Every fourth step of the continued-fraction recursion. -/
structure Return where
  p : ℤ
  q : ℕ
  pos : 0 < q
  residue : q % 3 ≠ 0
  drift : 0 < (q : ℝ)*alpha - p
  form : 11*p^2 - 19*p*q + 7*(q:ℤ)^2 = 1

namespace Return

def start : Return where
  p := 1
  q := 2
  pos := by decide
  residue := by decide
  drift := by unfold alpha; push_cast; linarith [sqrt_bounds.2]
  form := by decide

variable (r : Return)

def δ := (r.q : ℝ)*alpha - r.p

theorem pos' : 0 < (r.q:ℝ) := by exact_mod_cast r.pos

theorem coprime : r.p.natAbs.Coprime r.q := by
  have h : IsCoprime r.p (r.q:ℤ) :=
    ⟨11*r.p - 19*r.q,7*r.q,by linear_combination r.form⟩
  simpa using Int.isCoprime_iff_nat_coprime.mp h

theorem bound : (1:ℝ)/19 ≤ r.q*r.δ ∧ r.q*r.δ < 1/7 := by
  have hd : 0 < r.δ := r.drift
  have hq := r.pos'
  have h := alpha_separation r.p r.q (by exact_mod_cast r.pos.ne')
  rw [Int.cast_natCast,abs_of_pos hq,abs_of_pos r.drift] at h
  have hf : (11:ℝ)*(r.p:ℝ)^2 - 19*r.p*r.q + 7*(r.q:ℝ)^2 = 1 := by
    exact_mod_cast r.form
  have he : r.δ * ((19 - 22*alpha)*r.q + 11*r.δ) = 1 := by
    unfold δ
    linear_combination hf - (r.q:ℝ)^2 * quadratic
  have hα : 7 < 19 - 22*alpha := by unfold alpha; linarith [sqrt_bounds.1]
  have hh : 7*r.q < (19-22*alpha)*r.q + 11*r.δ := by
    linarith [mul_lt_mul_of_pos_right hα hq]
  change 1 ≤ 19*(r.q:ℝ)*r.δ at h
  constructor
  · linarith
  linarith [mul_lt_mul_of_pos_left hh hd]

def approx : Approx alpha where
  p := r.p
  q := r.q
  pos := r.pos
  coprime := r.coprime
  error := by
    have h := r.pos'
    have he : alpha - r.p/r.q = r.δ/r.q := by unfold δ; field_simp
    rw [he,abs_of_pos (div_pos (show 0 < r.δ from r.drift) h)]
    field_simp
    nlinarith [r.bound.2]

def p' := -2092*r.p + 2499*r.q
def q' : ℤ := -3927*r.p + 4691*r.q

theorem grow : (r.q : ℤ) < r.q' := by
  have h : (r.p : ℝ) < r.q := by
    linarith [r.drift,mul_lt_mul_of_pos_right alpha_bounds.2 r.pos',r.pos']
  have h' : r.p < (r.q:ℤ) := by exact_mod_cast h
  unfold q'
  omega

theorem q'_cast : (r.q'.toNat:ℤ) = r.q' :=
  Int.toNat_of_nonneg ((Int.natCast_nonneg _).trans r.grow.le)

theorem drift' : 0 < (r.q':ℝ)*alpha - r.p' := by
  have h : 0 < 4691 - 3927*alpha := by linarith [alpha_bounds.2]
  have he : (3927*alpha-2092)*(4691-3927*alpha) = 1 := by
    linear_combination -1401939 * quadratic
  have hpos : 0 < 3927*alpha-2092 := pos_of_mul_pos_left (he.symm ▸ zero_lt_one) h.le
  have h' : (r.q':ℝ)*alpha-r.p' = (3927*alpha-2092)*r.δ := by
    unfold p' q' δ
    push_cast
    linear_combination -357*(r.q:ℝ)*quadratic
  exact h'.symm ▸ mul_pos hpos r.drift

set_option maxHeartbeats 700000 in
def next : Return where
  p := r.p'
  q := r.q'.toNat
  pos := by have := r.grow; omega
  residue := by
    have := r.residue
    have h := r.q'_cast
    unfold q' at *
    omega
  drift := by rw [← Int.cast_natCast,r.q'_cast]; exact r.drift'
  form := by rw [r.q'_cast]; unfold p' q'; linear_combination r.form

theorem sequence :
    ∃ r : ℕ → Return, Tendsto (fun n ↦ (r n).q) atTop atTop := by
  let f : ℕ → Return := Nat.rec start (fun _ t ↦ t.next)
  refine ⟨f,tendsto_atTop_mono ?_ tendsto_id⟩
  intro n
  change n ≤ (f n).q
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    change n+1 ≤ (f n).q'.toNat
    have h := (f n).grow
    omega

end Return
end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeSeparation -/

/-! # Separation of the third-grid preimages -/

section

open MeasureTheory Filter Set Mixing
open LightMixing.Interval (alpha thirds_separation)

namespace LightMixing.Exchange

noncomputable section

def Spaced (q : ℕ) (h : ℝ) : Prop :=
  ∀ m b k : ℤ, m ≠ 0 → m.natAbs < q → h ≤ |m*alpha - b/3 - k|

theorem window_formula (x : T) (b : ℤ) (i : ℕ) (h : ℝ) :
    rep (visit alpha i x + ((h-b/3:ℝ):T)) =
      Int.fract (rep x + i*alpha + (h-b/3)) := by
  rw [← rep_coe,AddCircle.coe_add,AddCircle.coe_add,coe_rep,
    ← nsmul_eq_mul,AddCircle.coe_nsmul]
  rfl

theorem Spaced.unique {q : ℕ} {h : ℝ} (hs : Spaced q h) (x : T) {i j : ℕ}
    (hi : i < q) (hj : j < q) {b c : ℤ} (hb : visit alpha i x ∈ window b h)
    (hc : visit alpha j x ∈ window c h) : i = j := by
  simp only [window,mem_ofPred_eq,window_formula] at hb hc
  let y := rep x + i*alpha + (h-b/3)
  let z := rep x + j*alpha + (h-c/3)
  by_contra he
  have H := hs (i-j) (b-c) (⌊y⌋-⌊z⌋) (by omega) (by omega)
  have hl : Int.fract y < h := hb
  have hr : Int.fract z < h := hc
  have h₁ := Int.fract_nonneg y
  have h₂ := Int.fract_nonneg z
  have ha : |Int.fract y - Int.fract z| < h :=
    abs_lt.mpr ⟨by linarith,by linarith⟩
  apply H.not_gt
  convert ha using 2
  unfold Int.fract y z
  push_cast
  ring

theorem small_spaced {q : ℕ} {h : ℝ} (hh : 0 < h)
    (hu : 171*(q:ℝ)*h ≤ 1) : Spaced q h := by
  intro m b k hm hq
  have h := thirds_separation k b m hm
  have hl : |(m:ℝ)| < q := by exact_mod_cast (show |m| < (q:ℤ) by rw [← Int.natCast_natAbs]; omega)
  by_contra! he
  have hp : 0 < |(m:ℝ)| := abs_pos.mpr (by exact_mod_cast hm)
  have := mul_lt_mul_of_pos_left he (show 0 < 171*|(m:ℝ)| by positivity)
  linarith [mul_lt_mul_of_pos_right hl hh]

namespace Return

variable (r : Return)

theorem coprime_three : Nat.Coprime 3 r.q := by
  exact (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr
    (fun h ↦ r.residue (Nat.mod_eq_zero_of_dvd h))

theorem grid_gap (m b k : ℤ) (hm : m ≠ 0) (hq : m.natAbs < r.q) :
    1 ≤ |3*(m:ℝ)*r.p - b*r.q - 3*k*r.q| := by
  let d := 3*m*r.p - b*r.q - 3*k*r.q
  have hd : d ≠ 0 := by
    intro he
    have hf : (r.q : ℤ) ∣ m*(3*r.p) := by
      refine ⟨b+3*k,?_⟩
      unfold d at he
      linarith
    have hp : IsCoprime r.p (r.q:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using r.coprime)
    have hc : IsCoprime (3:ℤ) (r.q:ℤ) := by exact_mod_cast r.coprime_three.isCoprime
    have hdiv := (hc.mul_left hp).symm.dvd_of_dvd_mul_right hf
    exact hq.not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero hdiv hm)
  have hf : 1 ≤ |d| := Int.add_one_le_of_lt (abs_pos.mpr hd)
  exact_mod_cast hf

theorem spaced : Spaced r.q r.δ := by
  intro m b k hm hq
  have hv := r.grid_gap m b k hm hq
  have he : 3*(m:ℝ)*r.p - b*r.q - 3*k*r.q =
      3*r.q*(m*alpha-b/3-k) - 3*m*r.δ := by
    unfold δ
    ring
  rw [he] at hv
  have hu := hv.trans (abs_sub _ _)
  have hq' := r.pos'
  have hd : 0 < r.δ := r.drift
  rw [abs_mul,abs_mul _ r.δ,abs_of_pos (by positivity : (0:ℝ)<3*r.q),abs_of_pos hd,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3)] at hu
  have hl : |(m:ℝ)| < r.q := by exact_mod_cast (show |m| < (r.q:ℤ) by rw [← Int.natCast_natAbs]; omega)
  by_contra! hf
  linarith [mul_lt_mul_of_pos_left hf hq',mul_lt_mul_of_pos_right hl hd,r.bound.2]

end Return
end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeWindows -/

/-! # The union of translates of one crossing window -/

section

open MeasureTheory Filter Set Mixing
open scoped symmDiff Topology
open LightMixing.Interval (alpha)

namespace LightMixing.Exchange

noncomputable section

def windows (b : ℤ) (m : ℕ) (h : ℝ) :=
  ⋃ i ∈ Finset.range m, visit alpha i ⁻¹' window b h

theorem windows_meas (b : ℤ) (m : ℕ) (h : ℝ) : MeasurableSet (windows b m h) :=
  MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
    (visit_preserves _ _).measurable (window_meas _ _)

theorem Spaced.windows_volume {q m : ℕ} {h : ℝ} (hs : Spaced q h) (hm : m ≤ q)
    (hh : 0 < h) (hu : h < 1/3) (b : ℤ) :
    volume.real (windows b m h) = m*h := by
  let F (i : ℕ) := visit alpha i ⁻¹' window b h
  have hd : PairwiseDisjoint (↑(Finset.range m)) F := by
    intro i hi j hj he
    exact Set.disjoint_left.mpr fun x hx hy ↦
      he (hs.unique x ((Finset.mem_range.mp hi).trans_le hm)
        ((Finset.mem_range.mp hj).trans_le hm) hx hy)
  have hf (i : ℕ) : volume.real (F i) = h :=
    ((visit_preserves _ _).measureReal_preimage (window_meas _ _).nullMeasurableSet).trans
      (window_size _ hh hu)
  change volume.real (⋃ i ∈ Finset.range m, F i) = _
  rw [measureReal_biUnion_finset hd (fun i _ ↦ (visit_preserves _ _).measurable (window_meas _ _))]
  simp only [hf,Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem windows_stable (b : ℤ) (m : ℕ) {h : ℝ} (hh : 0 < h) (hu : h < 1/3) :
    volume.real (((fun x : T ↦ x+(alpha:T)) ⁻¹' windows b m h) ∆ windows b m h) ≤ 2*h := by
  have hs : ((fun x : T ↦ x+(alpha:T)) ⁻¹' windows b m h) ∆ windows b m h ⊆
      (visit alpha m ⁻¹' window b h) ∪ window b h := by
    intro x hx
    rcases Set.mem_symmDiff.mp hx with h₁|h₂
    · obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp h₁.1
      have he : visit alpha (1+i) x ∈ window b h := by
        rw [visit_add,show visit alpha 1 x = x+(alpha:T) by simp [visit]]
        exact hx
      have hi' := Finset.mem_range.mp hi
      have : 1+i = m := by
        by_contra hn
        exact h₁.2 (mem_iUnion₂.mpr ⟨1+i,Finset.mem_range.mpr (by omega),he⟩)
      exact Or.inl (by rw [← this]; exact he)
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp h₂.1
    have hi' := Finset.mem_range.mp hi
    cases i with
    | zero =>
      exact Or.inr (by simpa only [mem_preimage,visit_zero] using hx)
    | succ i =>
      exfalso
      apply h₂.2
      refine mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (by omega),?_⟩
      change visit alpha (i+1) x ∈ window b h at hx
      rw [add_comm,visit_add,show visit alpha 1 x = x+(alpha:T) by simp [visit]] at hx
      exact hx
  refine (measureReal_mono hs (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  rw [(visit_preserves _ _).measureReal_preimage (window_meas _ _).nullMeasurableSet,
    window_size _ hh hu,two_mul]

theorem Spaced.other {q : ℕ} {h : ℝ} (hs : Spaced q h)
    (hh : 0 < h) (hu : h < 1/3) {b : ℤ} {x : T} {i : ℕ} (hi : i < q)
    (hx : visit alpha i x ∈ window b h) {j : ℕ} (hj : j < q) (hne : j ≠ i) :
    jump (visit alpha j x) h = 0 := by
  by_contra hn
  obtain ⟨c,hc⟩ := (jump_cases _ hh hu hn).2
  exact hne (hs.unique x hj hi hc hx)

theorem height_diff (x : T) (h : ℝ) (q : ℕ) :
    (height alpha thirds q (x+(h:T)):ℤ) - height alpha thirds q x =
      ∑ i ∈ Finset.range q, jump (visit alpha i x) h := by
  simp only [height,Nat.cast_sum,← Finset.sum_sub_distrib,jump]
  apply Finset.sum_congr rfl
  intro i _
  rw [show visit alpha i (x+(h:T)) = visit alpha i x + (h:T) from add_right_comm _ _ _]

theorem Spaced.height_jump {q r : ℕ} {h : ℝ} (hs : Spaced q h)
    (hh : 0 < h) (hu : h < 1/3) {b : ℤ} {x : T} {i : ℕ} (hi : i < r) (hr : r ≤ q)
    (hx : visit alpha i x ∈ window b h) :
    (height alpha thirds r (x+(h:T)):ℤ) - height alpha thirds r x = jump (visit alpha i x) h := by
  rw [height_diff]
  exact Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi) fun j hj hne ↦
    hs.other hh hu (hi.trans_le hr) hx ((Finset.mem_range.mp hj).trans_le hr) hne

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeBias -/

/-! # The asymmetric third-order limit -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology
open LightMixing.Interval (alpha alpha_irrational)

namespace LightMixing.Exchange

noncomputable section

namespace Return

variable (r : Return)

theorem small : r.δ < 1/3 := by
  have h : (1:ℝ) ≤ r.q := by exact_mod_cast r.pos
  have hd : 0 < r.δ := r.drift
  nlinarith [r.bound.2]

theorem visit_delta (x : T) : visit alpha r.q x = x+(r.δ:T) := by
  rw [visit,δ,AddCircle.coe_sub,coe_int,sub_zero,← nsmul_eq_mul,AddCircle.coe_nsmul]

def labels (x : T) := errorPair alpha thirds r.q (2*r.q) x

theorem change (x : T) :
    (r.labels x).2 - (r.labels x).1 =
    (height alpha thirds r.q (x+(r.δ:T)):ℤ) - height alpha thirds r.q x := by
  simp only [labels,errorPair,r.visit_delta]
  ring

theorem up (x : T) (hx : x ∈ windows 1 r.q r.δ) :
    (r.labels x).2 - (r.labels x).1 = 2 := by
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp hx
  rw [r.change,r.spaced.height_jump r.drift r.small (Finset.mem_range.mp hi) le_rfl h]
  exact jump_up r.drift r.small h

theorem not_down_two (x : T) : (r.labels x).2 - (r.labels x).1 ≠ -2 := by
  rw [r.change]
  by_cases he : ∀ i < r.q, jump (visit alpha i x) r.δ = 0
  · rw [height_diff,Finset.sum_eq_zero (fun i hi ↦ he i (Finset.mem_range.mp hi))]
    decide
  push Not at he
  obtain ⟨i,hi,h⟩ := he
  obtain ⟨hc,b,hb⟩ := jump_cases _ r.drift r.small h
  rw [r.spaced.height_jump r.drift r.small hi le_rfl hb]
  rcases hc with he|he
  · exact fun e ↦ (by decide : (2:ℤ) ≠ -2) (he.symm.trans e)
  exact fun e ↦ (by decide : (-1:ℤ) ≠ -2) (he.symm.trans e)

theorem error (x : T) :
    |(height alpha thirds r.q x : ℤ) - 2*r.q| ≤ 15 := by
  have h (i : ℕ) : (thirds (visit alpha i x) : ℝ) =
      2 - 2*before (1/3) (rep x+i*alpha) + before (2/3) (rep x+i*alpha) := by
    rw [thirds,visit,rep_add,phase,Interval.roof,before,before]
    split_ifs <;> first | norm_num; done | exfalso; linarith
  have he : (height alpha thirds r.q x : ℝ) =
      r.q * (2:ℝ) - 2*∑ i ∈ Finset.range r.q, before (1/3) (rep x+i*alpha) +
         ∑ i ∈ Finset.range r.q, before (2/3) (rep x+i*alpha) := by
    rw [height,Nat.cast_sum]
    simp only [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_range,nsmul_eq_mul,← Finset.mul_sum]
  have h₁ := abs_le.mp (r.approx.before_bound (rep x) (b := 1/3) (by norm_num) (by norm_num))
  have h₂ := abs_le.mp (r.approx.before_bound (rep x) (b := 2/3) (by norm_num) (by norm_num))
  dsimp only [approx] at h₁ h₂
  have hh : |(height alpha thirds r.q x : ℝ) - 2*r.q| ≤ 15 := by
    rw [abs_le,he]
    constructor <;> linarith
  exact_mod_cast hh

end Return

def indices := (Finset.Icc (-15:ℤ) 15) ×ˢ (Finset.Icc (-15:ℤ) 15)

theorem in_indices (r : Return) (x : T) : r.labels x ∈ indices :=
  Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp (r.error x)),
    Finset.mem_Icc.mpr (abs_le.mp (r.error _))⟩

def rising := indices.filter fun b ↦ b.2-b.1 = 2

theorem asymptotic_bias {w : ℤ × ℤ → ℝ} (p : Ultrafilter ℕ) (r : ℕ → Return)
    (hw : ∀ b, Tendsto (fun n ↦ volume.real ((r n).labels ⁻¹' {b})) (p : Filter ℕ) (𝓝 (w b))) :
    (1:ℝ)/19 ≤ ∑ b ∈ rising, w b ∧ (∀ b : ℤ × ℤ, b.2-b.1 = -2 → w b = 0) := by
  constructor
  · refine ge_of_tendsto (tendsto_finsetSum rising (fun b _ ↦ hw b)) ?_
    refine Eventually.of_forall fun n ↦ ?_
    have hl := (r n).bound.1
    rw [← (r n).spaced.windows_volume le_rfl (r n).drift (r n).small 1] at hl
    refine hl.trans ((measureReal_mono ?_ (measure_ne_top _ _)).trans
      (measureReal_biUnion_finset_le rising (fun b ↦ (r n).labels ⁻¹' {b})))
    intro x hx
    exact mem_iUnion₂.mpr ⟨(r n).labels x,Finset.mem_filter.mpr
      ⟨in_indices _ _,(r n).up x hx⟩,rfl⟩
  intro b hb
  have he (n : ℕ) : (r n).labels ⁻¹' {b} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    apply (r n).not_down_two x
    rw [show (r n).labels x = b from hx,hb]
  have ht := hw b
  simp only [he,measureReal_empty] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeCompare -/

/-! # A one-step time shift on a base set of fixed positive size -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology symmDiff
open LightMixing.Interval (alpha alpha_irrational)

namespace LightMixing.Exchange

noncomputable section

def count (n : ℕ) := n/8 + 1
def width (n : ℕ) : ℝ := 1/(2000 * count n)
def active (n : ℕ) := windows 2 (count n) (width n)

theorem count_pos (n : ℕ) : 0 < (count n : ℝ) := by exact_mod_cast Nat.succ_pos (n/8)

theorem width_pos (n : ℕ) : 0 < width n :=
  one_div_pos.mpr (mul_pos (by norm_num) (count_pos n))

theorem width_small (n : ℕ) : width n < 1/3 := by
  unfold width
  rw [one_div_lt_one_div (by have := count_pos n; positivity) (by norm_num)]
  have h : (1:ℝ) ≤ count n := by exact_mod_cast Nat.succ_pos (n/8)
  linarith

theorem width_spaced (n : ℕ) : Spaced (n+2) (width n) := by
  apply small_spaced (width_pos n)
  have hn : (n:ℝ)+2 ≤ 10 * count n := by exact_mod_cast (show n + 2 ≤ 10*count n by unfold count; omega)
  have hc := count_pos n
  rw [width,mul_one_div,div_le_iff₀ (by positivity)]
  push_cast
  linarith

theorem width_limit : Tendsto width atTop (𝓝 0) := by
  have h : Tendsto count atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop (8*m)] with n hn
    unfold count
    omega
  exact tendsto_const_nhds.div_atTop
    (Filter.Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2000) (tendsto_natCast_atTop_atTop.comp h))

theorem shift_limit : Tendsto (fun n ↦ (width n : T)) atTop (𝓝 0) :=
  ((AddCircle.continuous_mk' 1).tendsto _).comp width_limit

theorem active_meas (n : ℕ) : MeasurableSet (active n) := windows_meas _ _ _

theorem active_size (n : ℕ) : volume.real (active n) = 1/2000 := by
  rw [active,(width_spaced n).windows_volume (by unfold count; omega) (width_pos n)
    (width_small n),width]
  have := count_pos n
  field_simp

theorem active_weak (p : Ultrafilter ℕ) (hp : (p : Filter ℕ) ≤ atTop)
    (A : Set T) (ha : MeasurableSet A) :
    Tendsto (fun n ↦ volume.real (active n ∩ A)) (p : Filter ℕ)
      (𝓝 ((1/2000)*volume.real A)) := by
  have h := width_limit.const_mul 2
  rw [mul_zero] at h
  obtain ⟨w,_,hw⟩ := weak_events p (rot_ergodic alpha_irrational) active active_meas
    ((squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ windows_stable 2 (count n) (width_pos n) (width_small n)) h).mono_left hp)
  have ht := hw univ MeasurableSet.univ
  simp only [inter_univ,active_size,probReal_univ,mul_one] at ht
  rw [tendsto_nhds_unique (tendsto_const_nhds (x := (1:ℝ)/2000)) ht]
  exact hw _ ha

namespace Five

variable {S : Mixing.System Z ℝ} (H : Five S)

include H in
theorem comparison {n : ℕ} (hn : 8 ≤ n) {x : T} (hx : x ∈ active n) :
    ∃ (y : T) (u : ℕ), u < 3 ∧
      S.act (time ((n:ℤ)+1)) (rep x) = S.act (time u) (rep y) ∧
      S.act (time n) (rep (x+(width n:T))) = S.act (time u) (rep (y+(width n:T))) := by
  obtain ⟨i,hi,hw⟩ := mem_iUnion₂.mp hx
  have hi' := Finset.mem_range.mp hi
  let P (j : ℕ) := height alpha thirds j x ≤ n+1
  have hex : ∃ j, ¬ P j := by
    have hh : n+2 ≤ height alpha thirds (n+2) x := (H.code.height_bounds (n+2) x).1
    exact ⟨n+2,by unfold P; omega⟩
  let j := Nat.find hex - 1
  have hl (k : ℕ) : k ≤ height alpha thirds k x ∧ height alpha thirds k x ≤ k*3 :=
    H.code.height_bounds k x
  have hfind : n+1 < height alpha thirds (Nat.find hex) x := lt_of_not_ge (Nat.find_spec hex)
  have hbound := (hl (Nat.find hex)).2
  have hsucc : j+1 = Nat.find hex := by unfold j; omega
  have hh : height alpha thirds j x ≤ n+1 :=
    not_not.mp (Nat.find_min hex (show j < Nat.find hex by omega))
  have hj : i < j := by unfold count at hi'; omega
  have hj' : j ≤ n+2 := (hl j).1.trans (hh.trans (by omega))
  rw [← hsucc,height_succ] at hfind
  let u := n+1-height alpha thirds j x
  have hu : u < 3 := by unfold u; have := (thirds_bounds (visit alpha j x)).2; omega
  have he := (width_spaced n).height_jump (width_pos n) (width_small n) hj hj' hw
  rw [jump_down (width_pos n) (width_small n) hw] at he
  have h (y : T) : S.act (time (height alpha thirds j y)) (rep y) =
      rep (visit alpha j y) := by
    have h' : S.act (time (1*(height alpha thirds j y : ℤ))) (rep y) =
        rep (visit alpha j y) := H.code.level_height j y
    rwa [one_mul] at h'
  refine ⟨visit alpha j x,u,hu,?_,?_⟩
  · have h₀ : (n:ℤ)+1 = u+(height alpha thirds j x : ℤ) := by unfold u; omega
    rw [h₀,Tower.act_add,h]
  · have h₁ : (n:ℤ) = u+(height alpha thirds j (x+(width n:T)) : ℤ) := by unfold u; omega
    rw [h₁,Tower.act_add,h]
    rw [show visit alpha j (x+(width n:T)) = visit alpha j x + (width n:T) from add_right_comm _ _ _]

end Five
end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeRepeats -/

/-! # From rigid vectors to rigid measurable tests -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology symmDiff

namespace LightMixing.Exchange

noncomputable section

variable {X : Type} [MeasurableSpace X] {S : Mixing.System Z X}

def Repeats (S : Mixing.System Z X) (p : Ultrafilter ℕ) (A : Set X) : Prop :=
  Tendsto (fun n : ℕ ↦ S.measure.real ((S.act (time n) ⁻¹' A) ∆ A)) (p : Filter ℕ) (𝓝 0)

def absolute (g : Z) := g.toAdd.natAbs

theorem absolute_atTop : Tendsto absolute cofinite atTop := by
  apply tendsto_atTop.2
  intro n
  apply (eventually_cofinite.2 ?_)
  have hf : Set.Finite (Icc (-(n:ℤ)) n) := finite_Icc _ _
  refine (hf.preimage Multiplicative.toAdd.injective.injOn).subset ?_
  intro g hg
  change ¬ n ≤ g.toAdd.natAbs at hg
  change -(n:ℤ) ≤ g.toAdd ∧ g.toAdd ≤ n
  omega

theorem motion_abs {A : Set X} (ha : MeasurableSet A) (g : Z) :
    S.measure.real ((S.act (time (absolute g)) ⁻¹' A) ∆ A) =
      S.measure.real ((S.act g ⁻¹' A) ∆ A) := by
  rcases le_total 0 g.toAdd with h|h
  · rw [absolute,Int.natCast_natAbs,abs_of_nonneg h]
    rfl
  rw [absolute,Int.natCast_natAbs,abs_of_nonpos h]
  change S.measure.real ((S.act g⁻¹ ⁻¹' A) ∆ A) = _
  rw [← (S.preserves g).measureReal_preimage
    (((S.preserves _).measurable ha).symmDiff ha).nullMeasurableSet,
    preimage_symmDiff,← preimage_comp,← S.act_mul,inv_mul_cancel,S.act_one,
    preimage_id_eq,id_eq,symmDiff_comm]

theorem repeats_of_fixed {p : Ultrafilter Z} {q : Measure (X × X)}
    (h : S.LimitCoupling p q) (A : Set X) (ha : MeasurableSet A)
    (he : ∀ᵐ z ∂q, z.1 ∈ A ↔ z.2 ∈ A) :
    Repeats S (p.map absolute) A := by
  have hz : q.real (A ×ˢ A) = S.measure.real A := by
    rw [← h.joining.fst.measureReal_preimage ha.nullMeasurableSet]
    apply measureReal_congr
    filter_upwards [he] with z hz
    exact propext (show z.1 ∈ A ∧ z.2 ∈ A ↔ z.1 ∈ A by rw [← hz,and_self])
  have ht := h.real_limit ha ha
  rw [hz] at ht
  have hf := ((tendsto_const_nhds (x := S.measure.real A)).sub ht).const_mul 2
  rw [sub_self,mul_zero] at hf
  unfold Repeats
  rw [Ultrafilter.coe_map,tendsto_map'_iff]
  apply hf.congr
  intro g
  rw [Function.comp_apply,motion_abs ha g,measureReal_symmDiff_eq
    ((S.preserves _).measurable ha) ha]
  have hh := measureReal_inter_add_sdiff (μ := S.measure) (s := S.act g ⁻¹' A) ha
  rw [inter_comm,(S.preserves _).measureReal_preimage ha.nullMeasurableSet] at hh
  linarith [measureReal_inter_add_sdiff (μ := S.measure) (s := A) ((S.preserves g).measurable ha)]

theorem Repeats.pre {p : Ultrafilter ℕ} {A : Set X} (h : Repeats S p A)
    (ha : MeasurableSet A) (g : Z) : Repeats S p (S.act g ⁻¹' A) := by
  apply h.congr
  intro n
  rw [← (S.preserves g).measureReal_preimage
    (((S.preserves _).measurable ha).symmDiff ha).nullMeasurableSet,
    preimage_symmDiff,← preimage_comp,← preimage_comp,← S.act_mul,← S.act_mul,mul_comm]

/-- The event criterion needed below. -/
theorem mild_of_repeats [StandardBorelSpace X]
    (ht : ∀ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ atTop → ∀ A : Set X, MeasurableSet A →
      Repeats S p A → (∀ᵐ x ∂S.measure, x ∈ A) ∨ (∀ᵐ x ∂S.measure, x ∉ A)) :
    IsMildlyMixing S.koopmanZeroRep := by
  rintro f ⟨g,hg,hf⟩
  obtain ⟨p,hp,he⟩ := exists_freeIdempotent_fixed_of_rigidAlong _ g hg f hf
  obtain ⟨q,hq⟩ := S.exists_limitCoupling p
  have hT : Intertwines S.koopmanZeroRep S.koopmanRep (meanZero S.measure).subtypeL :=
    fun _ _ ↦ rfl
  have hl : ultrafilterOperator S.koopmanRep p f.val = f.val := by
    have hh := hT.ultrafilter p f
    rw [he] at hh
    exact hh.symm
  have hdiag := hq.fixed_diagonal hl
  have hpa : ((p.map absolute : Ultrafilter ℕ) : Filter ℕ) ≤ atTop :=
    absolute_atTop.mono_left hp.1
  have hc : ∃ c : ℂ, (f.val : X → ℂ) =ᵐ[S.measure] Function.const X c := by
    apply exists_eventuallyEq_const_of_forall_separating MeasurableSet
    intro A hA
    have ha := (Lp.stronglyMeasurable f.val).measurable hA
    have hs : Repeats S (p.map absolute) (f.val ⁻¹' A) := by
      apply repeats_of_fixed hq _ ha
      filter_upwards [hdiag] with z hz
      simp only [mem_preimage,hz]
    have hh := ht _ hpa _ ha hs
    exact hh
  obtain ⟨c,hc⟩ := hc
  have h0 := (mem_meanZero_iff_integral _ _).mp f.property
  change (f.val : X → ℂ) =ᵐ[S.measure] (fun _ ↦ c) at hc
  rw [integral_congr_ae hc,integral_const,probReal_univ,one_smul] at h0
  apply Subtype.ext
  apply Lp.ext
  exact hc.trans (by rw [h0]; exact (Lp.coeFn_zero _ _ _).symm)

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeStable -/

/-! # Control of translated tests on fixed tower levels -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology symmDiff

namespace LightMixing.Exchange

noncomputable section

variable {S : Mixing.System Z ℝ}

def bad (S : Mixing.System Z ℝ) (A : Set ℝ) (u n : ℕ) :=
  let B := rep ⁻¹' (S.act (time u) ⁻¹' A)
  ((fun x : T ↦ x+(width n:T)) ⁻¹' B) ∆ B

theorem bad_meas {A : Set ℝ} (ha : MeasurableSet A) (u n : ℕ) :
    MeasurableSet (bad S A u n) :=
  let hb := rep_measurable ((S.preserves (time u)).measurable ha)
  ((rot_preserving _).measurable hb).symmDiff hb

theorem bad_small {A : Set ℝ} (ha : MeasurableSet A) (u : ℕ) :
    Tendsto (fun n ↦ volume.real (bad S A u n)) atTop (𝓝 0) :=
  translate_event shift_limit (rep_measurable ((S.preserves _).measurable ha))

def embed (E : Set T) := Ico (0:ℝ) 1 ∩ (fun x : ℝ ↦ (x:T)) ⁻¹' E

theorem embed_rep (x : T) {E : Set T} (hx : x ∈ E) : rep x ∈ embed E :=
  ⟨rep_mem x,show (rep x : T) ∈ E by rwa [coe_rep]⟩

theorem embed_meas {E : Set T} (hE : MeasurableSet E) : MeasurableSet (embed E) :=
  measurableSet_Ico.inter (coe_preserves.measurable hE)

namespace Five

variable (H : Five S)

include H in
theorem embed_size {E : Set T} (hE : MeasurableSet E) :
    S.measure.real (embed E) = (1/2)*volume.real E := by
  have hs : embed E ⊆ Ico 0 2 := fun _ hh ↦ ⟨hh.1.1,by linarith [hh.1.2]⟩
  rw [H.law _ (embed_meas hE),inter_eq_self_of_subset_right hs,
    ← coe_preserves.measureReal_preimage hE.nullMeasurableSet]
  unfold embed
  rw [Measure.real,Measure.real,Measure.restrict_apply (coe_preserves.measurable hE),inter_comm]

include H in
theorem small_base {p : Ultrafilter ℕ} {D : ℕ → Set ℝ}
    (hm : ∀ n, MeasurableSet (D n))
    (hs : Tendsto (fun n ↦ S.measure.real (D n)) (p : Filter ℕ) (𝓝 0)) :
    Tendsto (fun n ↦ volume.real (rep ⁻¹' D n)) (p : Filter ℕ) (𝓝 0) := by
  have h := hs.const_mul 2
  rw [mul_zero] at h
  apply squeeze_zero (fun _ ↦ measureReal_nonneg) _ h
  intro n
  have hh : (1/2) * volume.real (rep ⁻¹' D n) ≤ S.measure.real (D n) := H.code.base_le (hm n)
  linarith

def mismatch (S : Mixing.System Z ℝ) (A : Set ℝ) (u n : ℕ) :=
  rep ⁻¹' (S.act (time ((n:ℤ)+1-u)) ⁻¹' embed (bad S A u n))

include H in
theorem mismatch_small (p : Ultrafilter ℕ) (hp : (p : Filter ℕ) ≤ atTop)
    {A : Set ℝ} (ha : MeasurableSet A) (u : ℕ) :
    Tendsto (fun n ↦ volume.real (mismatch S A u n)) (p : Filter ℕ) (𝓝 0) := by
  apply H.small_base (fun n ↦ (S.preserves _).measurable (embed_meas (bad_meas ha _ _)))
  have h := ((bad_small (S := S) ha u).mono_left hp).const_mul (1/2)
  rw [mul_zero] at h
  apply h.congr
  intro n
  rw [(S.preserves _).measureReal_preimage (embed_meas (bad_meas ha _ _)).nullMeasurableSet,
    H.embed_size (bad_meas ha _ _)]

def misses (S : Mixing.System Z ℝ) (A : Set ℝ) (n : ℕ) :=
  ⋃ u ∈ Finset.range 3, mismatch S A u n

include H in
theorem misses_small (p : Ultrafilter ℕ) (hp : (p : Filter ℕ) ≤ atTop)
    {A : Set ℝ} (ha : MeasurableSet A) :
    Tendsto (fun n ↦ volume.real (misses S A n)) (p : Filter ℕ) (𝓝 0) := by
  have ht := tendsto_finsetSum (Finset.range 3) fun u _ ↦ H.mismatch_small p hp ha u
  rw [Finset.sum_const_zero] at ht
  exact squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ measureReal_biUnion_finset_le _ (fun u ↦ mismatch S A u n)) ht

include H in
theorem test_agreement {n : ℕ} (hn : 8 ≤ n) {x : T} (hx : x ∈ active n)
    {A : Set ℝ} (hm : x ∉ misses S A n) :
    S.act (time n) (rep (x+(width n:T))) ∈ A ↔
      S.act (time ((n:ℤ)+1)) (rep x) ∈ A := by
  obtain ⟨y,u,hu,h₁,h₂⟩ := H.comparison hn hx
  rw [h₁,h₂]
  have he : S.act (time ((n:ℤ)+1-u)) (rep x) = rep y := by
    rw [sub_eq_neg_add,Tower.act_add,h₁,← Tower.act_add,neg_add_cancel,act_zero]
  have hb : y ∉ bad S A u n := by
    intro hh
    apply hm
    refine mem_iUnion₂.mpr ⟨u,Finset.mem_range.mpr hu,?_⟩
    change S.act (time ((n:ℤ)+1-u)) (rep x) ∈ embed _
    rw [he]
    exact embed_rep _ hh
  simp only [bad,mem_symmDiff,mem_preimage] at hb
  tauto

end Five
end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeMild -/

/-! # Mild mixing of the five-interval exchange -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology symmDiff
open LightMixing.Interval (alpha alpha_irrational)

namespace LightMixing.Exchange.Five

noncomputable section

variable {S : Mixing.System Z ℝ} (H : Five S)
    (p : Ultrafilter ℕ) (hp : (p : Filter ℕ) ≤ atTop)

def discrepancyEvent (S : Mixing.System Z ℝ) (A : Set ℝ) (n : ℕ) :=
  (S.act (time n) ⁻¹' A) ∆ A

theorem discrepancy_meas {A : Set ℝ} (ha : MeasurableSet A) (n : ℕ) :
    MeasurableSet (discrepancyEvent S A n) :=
  ((S.preserves _).measurable ha).symmDiff ha

include H hp in
theorem repeated_base {A : Set ℝ} (ha : MeasurableSet A) (hr : Repeats S p A) :
    ∀ᵐ x ∂(volume : Measure T), S.act (time 1) (rep x) ∈ A ↔ rep x ∈ A := by
  let D := (rep ⁻¹' (S.act (time 1) ⁻¹' A)) ∆ (rep ⁻¹' A)
  have hm : MeasurableSet D :=
    (rep_measurable ((S.preserves _).measurable ha)).symmDiff (rep_measurable ha)
  let E (n : ℕ) := rep ⁻¹' discrepancyEvent S A n
  let R (n : ℕ) (x : T) := x+(width n:T)
  have he (n : ℕ) : MeasurableSet (E n) := rep_measurable (discrepancy_meas ha _)
  have h₁ := H.small_base (fun n ↦ discrepancy_meas ha n) hr
  have h₂ : Tendsto (fun n ↦ volume.real (R n ⁻¹' E n)) (p : Filter ℕ) (𝓝 0) := by
    exact h₁.congr (fun n ↦ ((rot_preserving _).measureReal_preimage (he n).nullMeasurableSet).symm)
  have h₃ := (translate_event shift_limit (rep_measurable ha)).mono_left hp
  have hh : Tendsto (fun n ↦ S.measure.real (S.act (time 1) ⁻¹' discrepancyEvent S A n))
      (p : Filter ℕ) (𝓝 0) :=
    Tendsto.congr (fun n ↦ ((S.preserves (time 1)).measureReal_preimage
      (discrepancy_meas ha n).nullMeasurableSet).symm) hr
  have h₄ := H.small_base (fun n ↦ (S.preserves (time 1)).measurable
    (discrepancy_meas ha n)) hh
  have hsmall := small_union (small_union h₂ h₃) (small_union h₄ (H.misses_small p hp ha))
  have hle : (1/2000) * volume.real D ≤ 0 := by
    apply le_of_tendsto_of_tendsto (active_weak p hp D hm) hsmall
    filter_upwards [(eventually_ge_atTop 8).filter_mono hp] with n hn
    apply measureReal_mono _ (measure_ne_top _ _)
    intro x hx
    by_contra h
    have hm' : x ∉ misses S A n := fun hh ↦ h (.inr (.inr hh))
    have htest := H.test_agreement hn hx.1 hm'
    have hdiff := hx.2
    simp only [D,E,R,discrepancyEvent,mem_union,mem_symmDiff,mem_preimage,
      ← Tower.act_add] at h hdiff
    tauto
  have hn : volume D = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm (by linarith) measureReal_nonneg)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hn] with x hx
  simp only [D,mem_symmDiff,mem_preimage] at hx
  tauto

include H hp in
theorem repeated_all {A : Set ℝ} (ha : MeasurableSet A) (hr : Repeats S p A) :
    ∀ᵐ x ∂(volume : Measure T), ∀ n : ℕ, S.act (time n) (rep x) ∈ A ↔ rep x ∈ A := by
  have h (n : ℕ) := H.repeated_base p hp ((S.preserves (time n)).measurable ha)
    (hr.pre ha (time n))
  filter_upwards [ae_all_iff.mpr h] with x hx
  intro n
  induction n with
  | zero => rw [Nat.cast_zero,act_zero]
  | succ n ih =>
    have he := hx n
    simp only [mem_preimage,← Tower.act_add] at he
    rw [Nat.cast_succ,he,ih]

include H in
theorem mild : IsMildlyMixing S.koopmanZeroRep := by
  apply mild_of_repeats
  intro p hp A ha hr
  have hall := H.repeated_all p hp ha hr
  have he : (fun x : T ↦ x+(alpha:T)) ⁻¹' (rep ⁻¹' A) =ᵐ[volume] rep ⁻¹' A := by
    apply eventuallyEqSet_iff.mpr
    filter_upwards [hall] with x hx
    have h := hx (thirds x)
    have hbase := H.base x
    rw [atLevel,one_mul] at hbase
    rw [hbase] at h
    exact h
  have ht := (rot_ergodic alpha_irrational).toPreErgodic.aeconst_set
    (rep_measurable ha).nullMeasurableSet he
  have hl (u : ℕ) (x : T) : H.code.level u x = S.act (time u) (rep x) := by
    change S.act (time (1*(u:ℤ))) (rep x) = _
    rw [one_mul]
  rcases eventuallyEmptyOrUniv_iff.mp ht with h|h
  · left
    refine H.code.ae_lift ha ?_
    intro u
    filter_upwards [hall,h] with x hx h' _
    rw [hl]
    exact (hx u).mpr h'
  right
  refine H.code.ae_lift ha.compl ?_
  intro u
  filter_upwards [hall,h] with x hx h' _
  rw [hl]
  exact fun he' ↦ h' ((hx u).mp he')

end
end LightMixing.Exchange.Five
end

/-! ## LightMixing.ExchangeLabels -/

/-! # The paired errors as observables of the actual interval exchange -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology symmDiff
open LightMixing.Interval (alpha alpha_irrational)

namespace LightMixing.Exchange

noncomputable section

abbrev Label := ℤ × ℤ

def foot (y : ℝ) : T := ((Interval.decode y).1 : T)

theorem foot_measurable : Measurable foot := by
  have h : Measurable Interval.decode :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (measurable_id.prodMk measurable_const)
      (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        ((measurable_id.sub measurable_const).prodMk measurable_const)
        ((measurable_id.sub measurable_const).prodMk measurable_const))
  exact (AddCircle.continuous_mk' _).measurable.comp h.fst

theorem foot_coord (x : T) {u : ℕ} (h : u < thirds x) :
    foot (Interval.coord (rep x,u)) = x := by
  have hi : LeftInvOn Interval.decode Interval.coord Interval.tower := by
    rintro ⟨y,i⟩ hh
    rcases Interval.tower_levels.mp hh with (⟨rfl,hx,hy⟩ | ⟨rfl,hx,hy⟩ | ⟨rfl,hx,hy⟩) <;>
      norm_num [Interval.decode,Interval.coord] <;> split_ifs <;>
        first | rfl | linarith | (simp; linarith)
  rw [foot,hi (show (rep x,u) ∈ Interval.tower from ⟨rep_mem x,h⟩)]
  exact coe_rep x

namespace Return

def N (r : Return) : ℤ := 2*r.q
def tag (r : Return) := r.labels ∘ foot
def event (r : Return) (b : Label) := r.tag ⁻¹' {b}

theorem tag_meas (r : Return) : Measurable r.tag :=
  (pair_meas _ thirds_meas _ _).comp foot_measurable

theorem meas (r : Return) (b : Label) : MeasurableSet (r.event b) :=
  r.tag_meas (measurableSet_singleton _)

end Return

namespace Five

variable {S : Mixing.System Z ℝ} (H : Five S)

theorem tagged {x : T} {u : ℕ} (h : u < thirds x) (r : Return) (b : Label) :
    H.code.level u x ∈ r.event b ↔ x ∈ H.code.pair r.q r.N b := by
  change r.labels (foot (atLevel S 1 rep u x)) = b ↔ r.labels x = b
  rw [H.level_coord _ h,foot_coord _ h]

variable {p : Ultrafilter ℕ} {r : ℕ → Return}
    (hr : Tendsto (fun n ↦ (r n).q) (p : Filter ℕ) atTop)

theorem lifts {A : ℕ → Set ℝ} (ha : ∀ n, MeasurableSet (A n)) {f : ℕ → ℝ}
    (ht : ∀ u, Tendsto (fun n ↦ volume.real (H.code.cell u (A n)))
      (p : Filter ℕ) (𝓝 (f u))) :
    Tendsto (fun n ↦ S.measure.real (A n)) (p : Filter ℕ)
      (𝓝 (H.code.c * ∑ u ∈ Finset.range H.code.m, f u)) := by
  exact (tendsto_const_nhds.mul (tendsto_finsetSum _ (fun u _ ↦ ht u))).congr
    (fun n ↦ (H.code.law _ (ha n)).symm)

theorem lifts_zero {A : ℕ → Set ℝ} (ha : ∀ n, MeasurableSet (A n))
    (ht : ∀ u, Tendsto (fun n ↦ volume.real (H.code.cell u (A n)))
      (p : Filter ℕ) (𝓝 0)) :
    Tendsto (fun n ↦ S.measure.real (A n)) (p : Filter ℕ) (𝓝 0) := by
  simpa only [Finset.sum_const_zero,mul_zero] using H.lifts (f := fun _ ↦ 0) ha ht

theorem lifts_weights {w : Label → ℝ}
    (hw : H.code.Weights p (fun n ↦ (r n).approx) (fun n ↦ (r n).N) w)
    (b : Label) :
    Tendsto (fun n ↦ S.measure.real ((r n).event b)) (p : Filter ℕ) (𝓝 (w b)) := by
  have he (n u : ℕ) : H.code.cell u ((r n).event b) =
      H.code.pair (r n).q (r n).N b ∩ H.code.cell u univ := by
    ext x
    change u < thirds x ∧ H.code.level u x ∈ (r n).event b ↔
      x ∈ H.code.pair (r n).q (r n).N b ∧ u < thirds x ∧ H.code.level u x ∈ univ
    by_cases h : u < thirds x
    · rw [H.tagged h]
      simp [h]
    simp [h]
  have ht := H.lifts (p := p) (fun n ↦ (r n).meas b)
    (f := fun u ↦ w b * volume.real (H.code.cell u univ)) (by
      intro u
      simp only [he]
      exact (hw b).2 _ (H.code.cell_meas MeasurableSet.univ u))
  rw [← Finset.mul_sum,mul_left_comm,← H.code.law _ MeasurableSet.univ,
    probReal_univ,mul_one] at ht
  exact ht

include hr in
theorem biased_triple :
    ∃ w : Label → ℝ, H.code.Weights p (fun n ↦ (r n).approx) (fun n ↦ (r n).N) w ∧
      (∑ b ∈ indices, w b = 1) ∧ H.code.Limits p (fun n ↦ (r n).N) indices w ∧
      (1:ℝ)/19 ≤ ∑ b ∈ rising, w b ∧ (∀ b : Label, b.2-b.1 = -2 → w b = 0) := by
  obtain ⟨w,hw,hs,ht⟩ := H.code.triple p (fun n ↦ (r n).approx) (fun n ↦ (r n).N)
    indices alpha_irrational hr (fun n x ↦ in_indices (r n) x)
  refine ⟨w,hw,hs,ht,asymptotic_bias p r ?_⟩
  intro b
  have h := (hw b).2 univ MeasurableSet.univ
  simp only [inter_univ,probReal_univ,mul_one] at h
  exact h

end Five
end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeTests -/

/-! # Stable observables detecting both powers on every measurable test -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology symmDiff
open LightMixing.Interval (alpha alpha_irrational)

namespace LightMixing.Exchange

noncomputable section

variable {S : Mixing.System Z ℝ} {p : Ultrafilter ℕ} {r : ℕ → Return}

def Stable {X : Type} [MeasurableSpace X] (S : Mixing.System Z X)
    (p : Ultrafilter ℕ) (E : ℕ → Set X) : Prop :=
  Tendsto (fun n ↦ S.measure.real ((S.act (time 1) ⁻¹' E n) ∆ E n)) (p : Filter ℕ) (𝓝 0)

def mismatch (S : Mixing.System Z ℝ) (E : Set ℝ) (m j : ℤ) (B : Set ℝ) :=
  E ∩ ((S.act (time m) ⁻¹' B) ∆ (S.act (time j) ⁻¹' B))

theorem mismatch_meas {E B : Set ℝ} (he : MeasurableSet E) (hb : MeasurableSet B)
    (m j : ℤ) : MeasurableSet (mismatch S E m j B) :=
  he.inter (((S.preserves _).measurable hb).symmDiff ((S.preserves _).measurable hb))

def Tests (S : Mixing.System Z ℝ) (p : Ultrafilter ℕ) (E : ℕ → Set ℝ)
    (m : ℕ → ℤ) (j : ℤ) : Prop :=
  ∀ B : Set ℝ, MeasurableSet B →
    Tendsto (fun n ↦ S.measure.real (mismatch S (E n) (m n) j B)) (p : Filter ℕ) (𝓝 0)

namespace Five

variable (H : Five S) (hr : Tendsto (fun n ↦ (r n).q) (p : Filter ℕ) atTop)

include H hr in
theorem stable (b : Label) : Stable S p (fun n ↦ (r n).event b) := by
  let R (x : T) := x + (alpha:T)
  let F (n : ℕ) := (r n).labels ⁻¹' {b}
  have ht : Tendsto (fun n ↦ volume.real ((R ⁻¹' F n) ∆ F n)) (p : Filter ℕ) (𝓝 0) := by
    have h := return_roof (fun n ↦ (r n).approx) hr thirds thirds_meas 3
      (fun x ↦ (thirds_bounds x).2)
    have hs := h.add h
    rw [zero_add] at hs
    apply squeeze_zero (fun _ ↦ measureReal_nonneg) _ hs
    intro n
    refine (measureReal_mono (pair_stable _ _ _ _)).trans ((measureReal_union_le _ _).trans ?_)
    rw [(visit_preserves _ _).measureReal_preimage (diffEvent_meas
      (thirds_meas.comp (visit_preserves _ _).measurable) thirds_meas).nullMeasurableSet]
    exact le_rfl
  refine H.lifts_zero (fun n ↦ ((S.preserves _).measurable ((r n).meas b)).symmDiff
    ((r n).meas b)) ?_
  intro u
  apply squeeze_zero (fun _ ↦ measureReal_nonneg) _ ht
  intro n
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro x ⟨hx,h⟩
  change u < thirds x at hx
  change atLevel S 1 rep u x ∈ (S.act (time 1) ⁻¹' (r n).event b) ∆ (r n).event b at h
  rw [H.level_coord _ hx] at h
  simp only [mem_symmDiff,mem_preimage,H.move _ hx,Return.event,Return.tag,Function.comp_apply,
    foot_coord _ hx] at h
  split at h
  · rename_i hh
    rw [foot_coord _ hh] at h
    tauto
  have hh (y : T) : foot (rep y) = y := by
    rw [foot,Interval.decode,ite_eq_left (rep_mem y).2]; exact coe_rep y
  rw [hh] at h
  exact h

include H hr in
theorem test (b : Label) :
    Tests S p (fun n ↦ (r n).event b) (fun n ↦ (r n).N) (-b.1) ∧
    Tests S p (fun n ↦ (r n).event b) (fun n ↦ (r n).N + (r n).N) (-(b.1+b.2)) := by
  let U (n : ℕ) (B : Set ℝ) := Exchange.mismatch S ((r n).event b) (r n).N (-b.1) B
  let V (n : ℕ) (B : Set ℝ) := Exchange.mismatch S ((r n).event b) ((r n).N+(r n).N) (-(b.1+b.2)) B
  have main (B : Set ℝ) (hb : MeasurableSet B) :
      Tendsto (fun n ↦ S.measure.real (U n B ∪ V n B)) (p : Filter ℕ) (𝓝 0) := by
    refine H.lifts_zero (fun n ↦ (Exchange.mismatch_meas ((r n).meas b) hb _ _).union
      (Exchange.mismatch_meas ((r n).meas b) hb _ _)) ?_
    intro u
    let J (m : ℤ) := H.code.level u ⁻¹' (S.act (time m) ⁻¹' B)
    have hj (m : ℤ) : MeasurableSet (J m) := H.code.level_meas _ ((S.preserves _).measurable hb)
    have ht := return_tendsto (fun n ↦ (r n).approx) hr
    have h₂ : Tendsto (fun n ↦ ((r n).q+(r n).q) • (alpha : T)) (p : Filter ℕ) (𝓝 0) := by
      simpa only [Return.approx,add_smul,zero_add] using ht.add ht
    apply squeeze_zero (fun _ ↦ measureReal_nonneg) _
      (small_union (translate_event ht (hj (-b.1))) (translate_event h₂ (hj (-(b.1+b.2)))))
    intro n
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro x ⟨hx,h⟩
    have hp : H.code.level u x ∈ (r n).event b := h.elim (fun t ↦ t.1) (fun t ↦ t.1)
    obtain ⟨h₁,h₂⟩ := H.code.along_pair (u := u) ((H.tagged hx _ _).mp hp)
    simp only [Tower.first,Tower.second,show H.code.d = 1 from rfl,one_mul] at h₁ h₂
    rcases h with h|h
    · left
      have hh := h.2
      simp only [mem_symmDiff,mem_preimage,h₁] at hh
      exact hh
    right
    have hh := h.2
    simp only [mem_symmDiff,mem_preimage,h₂] at hh
    exact hh
  exact ⟨fun B hb ↦ squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun _ ↦ measureReal_mono subset_union_left) (main B hb),
    fun B hb ↦ squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun _ ↦ measureReal_mono subset_union_right) (main B hb)⟩

end Five
end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeBackward -/

/-! # Reading the paired errors in reverse chronological order -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology symmDiff

namespace LightMixing.Exchange

noncomputable section

variable {X : Type} [MeasurableSpace X] {S : Mixing.System Z X} {p : Ultrafilter ℕ}
    {E : ℕ → Set X}

def inverse (S : Mixing.System Z X) : Mixing.System Z X where
  measure := S.measure
  probability := S.probability
  act := fun g ↦ S.act g⁻¹
  act_one := by rw [inv_one,S.act_one]
  act_mul := fun g h ↦ by rw [mul_inv_rev,mul_comm,S.act_mul]
  preserves := fun _ ↦ S.preserves _

theorem Stable.shift (h : Stable S p E) (he : ∀ n, MeasurableSet (E n)) (m : ℕ → ℤ) :
    Stable S p (fun n ↦ S.act (time (m n)) ⁻¹' E n) := by
  refine Tendsto.congr (fun n ↦ ?_) h
  have heq : S.act (time 1) ⁻¹' (S.act (time (m n)) ⁻¹' E n) =
      S.act (time (m n)) ⁻¹' (S.act (time 1) ⁻¹' E n) := by
    ext x
    simp only [mem_preimage,act_comm (m n) 1]
  rw [heq,← preimage_symmDiff]
  exact ((S.preserves _).measureReal_preimage
    (((S.preserves _).measurable (he n)).symmDiff (he n)).nullMeasurableSet).symm

theorem Stable.inverse (h : Stable S p E) (he : ∀ n, MeasurableSet (E n)) :
    Stable (inverse S) p E := by
  refine Tendsto.congr (fun n ↦ ?_) h
  change S.measure.real _ = S.measure.real ((S.act (time (-1)) ⁻¹' E n) ∆ E n)
  rw [← (S.preserves (time 1)).measureReal_preimage
    (((S.preserves (time (-1))).measurable (he n)).symmDiff (he n)).nullMeasurableSet,preimage_symmDiff]
  have hh : S.act (time 1) ⁻¹' S.act (time (-1)) ⁻¹' E n = E n := by
    ext x
    simp only [mem_preimage,← Tower.act_add,neg_add_cancel,act_zero]
  rw [hh,symmDiff_comm]

variable {R : Mixing.System Z ℝ} {F : ℕ → Set ℝ}
    {m : ℕ → ℤ} {i j : ℤ}

theorem Tests.reverse (hf : ∀ n, MeasurableSet (F n))
    (h₁ : Tests R p F m (-i))
    (h₂ : Tests R p F (fun n ↦ m n+m n) (-(i+j))) :
    let G := fun n ↦ R.act (time (-(m n+m n))) ⁻¹' F n
    Tests (inverse R) p G m (-j) ∧
    Tests (inverse R) p G (fun n ↦ m n+m n) (-(i+j)) := by
  intro G
  have hg (n) : MeasurableSet (G n) := (R.preserves _).measurable (hf n)
  have pre (n) (B : Set ℝ) (hb : MeasurableSet B) (t k : ℤ) :
      (inverse R).measure.real (mismatch (inverse R) (G n) t k B) =
      R.measure.real (R.act (time (m n+m n)) ⁻¹' mismatch (inverse R) (G n) t k B) :=
    ((R.preserves _).measureReal_preimage (mismatch_meas (hg n) hb t k).nullMeasurableSet).symm
  have inv (t : ℤ) : (inverse R).act (time t) = R.act (time (-t)) := rfl
  constructor
  · intro B hb
    apply squeeze_zero (fun _ ↦ measureReal_nonneg) _
      (small_union (h₁ _ hb) (h₂ _ ((R.preserves (time j)).measurable hb)))
    intro n
    rw [pre n B hb]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx
    simp only [G,mismatch,mem_preimage,mem_inter_iff,mem_symmDiff,mem_union,inv,← Tower.act_add,
      neg_add_cancel,neg_neg,act_zero,show -m n+(m n+m n) = m n by ring,
      show j+ -(i+j) = -i by ring] at hx ⊢
    tauto
  intro B hb
  apply squeeze_zero (fun _ ↦ measureReal_nonneg) _
    (h₂ _ ((R.preserves (time (i+j))).measurable hb))
  intro n
  rw [pre n B hb]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  simp only [G,mismatch,mem_preimage,mem_inter_iff,mem_symmDiff,inv,← Tower.act_add,
    neg_add_cancel,neg_neg,add_neg_cancel,act_zero] at hx ⊢
  tauto

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeTotal -/

/-! # Ergodicity of every nonzero power of a mildly mixing system -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology symmDiff

namespace LightMixing.Exchange

noncomputable section

local instance : Countable Z := Multiplicative.toAdd.injective.countable

variable {X : Type} [MeasurableSpace X] {S : Mixing.System Z X}

theorem all_invariant {A : Set X} (h : S.act (time 1) ⁻¹' A =ᵐ[S.measure] A) :
    ∀ g, S.act g ⁻¹' A =ᵐ[S.measure] A := by
  have hn (n : ℕ) : S.act (time n) ⁻¹' A =ᵐ[S.measure] A := by
    induction n with
    | zero => rw [Nat.cast_zero,show time 0 = 1 from rfl,S.act_one,preimage_id]
    | succ n ih =>
      filter_upwards [ih,(S.preserves (time n)).quasiMeasurePreserving.ae h] with x hx hx'
      simp only [Nat.cast_succ,add_comm (n:ℤ),mem_preimage,
        Tower.act_add] at *
      exact hx'.trans hx
  intro g
  change S.act (time g.toAdd) ⁻¹' A =ᵐ[S.measure] A
  rcases Int.eq_nat_or_neg g.toAdd with ⟨n,hg|hg⟩
  · rw [hg]; exact hn n
  rw [hg]
  filter_upwards [(S.preserves (time (-(n:ℤ)))).quasiMeasurePreserving.ae (hn n)] with x hx
  change (S.act (time n) (S.act (time (-(n:ℤ))) x) ∈ A) = _ at hx
  rw [← Tower.act_add,add_neg_cancel,act_zero] at hx
  exact hx.symm

theorem generator_ergodic (h : S.IsErgodic) : Ergodic (S.act (time 1)) S.measure := by
  refine ⟨S.preserves _,⟨?_⟩⟩
  intro A ha hinv
  obtain ⟨B,hb,he⟩ := ha
  have hi : S.act (time 1) ⁻¹' B =ᵐ[S.measure] B := by
    refine EventuallyEq.trans ?_ (hinv.trans he)
    filter_upwards [(S.preserves (time 1)).quasiMeasurePreserving.ae he] with x hx
    exact hx.symm
  rw [eventuallyEmptyOrUniv_iff']
  exact (eventuallyEmptyOrUniv_iff'.mp (h B hb (all_invariant hi))).imp he.trans he.trans

def power (S : Mixing.System Z X) (k : ℤ) : Mixing.System Z X where
  measure := S.measure
  probability := S.probability
  act := fun g ↦ S.act (time (k*g.toAdd))
  act_one := by rw [show (1 : Z).toAdd = 0 from rfl,mul_zero]; exact S.act_one
  act_mul := fun g h ↦ by
    rw [show (g*h).toAdd = g.toAdd + h.toAdd from rfl,mul_add]; exact S.act_mul _ _
  preserves := fun _ ↦ S.preserves _

theorem total (h : IsMildlyMixing S.koopmanZeroRep) {k : ℤ} (hk : k ≠ 0) :
    (power S k).IsErgodic := by
  intro A ha hi
  rw [eventuallyEmptyOrUniv_iff]
  by_cases hn : S.measure A = 0
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.mp hn)
  by_cases hc : S.measure Aᶜ = 0
  · left
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hc] with x hx
    exact not_not.mp hx
  exfalso
  have hp : 0 < S.measure.real A := ENNReal.toReal_pos hn (measure_ne_top _ _)
  have hm : 0 < S.measure.real Aᶜ := ENNReal.toReal_pos hc (measure_ne_top _ _)
  rw [probReal_compl_eq_one_sub ha] at hm
  let p : Ultrafilter ℕ := Ultrafilter.of atTop
  have hpp : (p : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hf := escape k hk p (fun n ↦ (n : ℤ)) (tendsto_natCast_atTop_atTop.mono_left hpp)
  have hl := strict_event_return S h ha hp (by linarith) _ hf
  have he := S.tendsto_eventLimit (p.map (fun n : ℕ ↦ time (k*n))) ha ha
  rw [Ultrafilter.coe_map,tendsto_map'_iff] at he
  have ht : Tendsto (fun n : ℕ ↦ S.measure.real (A ∩ S.act (time (k*n)) ⁻¹' A))
      (p : Filter ℕ) (𝓝 (S.measure.real A)) := by
    refine tendsto_const_nhds.congr (fun n ↦ ?_)
    have hi' : S.act (time (k*n)) ⁻¹' A =ᵐ[S.measure] A := hi (time n)
    exact (congrArg S.measure.real (inter_self A).symm).trans
      (measureReal_congr (EventuallyEqSet.inter EventuallyEq.rfl hi'.symm))
  exact (ne_of_lt hl) (tendsto_nhds_unique he ht)

theorem mild_ergodic (h : IsMildlyMixing S.koopmanZeroRep) : S.IsErgodic := by
  intro A ha hi
  exact total h one_ne_zero A ha (fun g ↦ hi (time (1*g.toAdd)))

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExchangeJoint -/

/-! # A joint label of positive mass forces extra shift invariance -/

section

open MeasureTheory Filter Set Mixing
open scoped Topology symmDiff

namespace LightMixing.Exchange

noncomputable section

variable {X : Type} [MeasurableSpace X] {p : Ultrafilter ℕ}
    {S : Mixing.System Z X} {E : ℕ → Set X} {c : ℝ}

theorem Stable.original (h : Stable S p E) (he : ∀ n, MeasurableSet (E n))
    (hs : S.IsErgodic)
    (ht : Tendsto (fun n ↦ S.measure.real (E n)) (p : Filter ℕ) (𝓝 c))
    {A : Set X} (ha : MeasurableSet A) :
    Tendsto (fun n ↦ S.measure.real (E n ∩ A)) (p : Filter ℕ) (𝓝 (c*S.measure.real A)) := by
  obtain ⟨d,_,hd⟩ := weak_events p (generator_ergodic hs) E he h
  have hh := hd univ MeasurableSet.univ
  rw [probReal_univ,mul_one] at hh
  simp only [inter_univ] at hh
  rw [tendsto_nhds_unique ht hh]
  exact hd A ha

theorem Stable.moved (h : Stable S p E) (he : ∀ n, MeasurableSet (E n))
    (hs : S.IsErgodic) (m : ℕ → ℤ)
    (ht : Tendsto (fun n ↦ S.measure.real (E n)) (p : Filter ℕ) (𝓝 c))
    {A : Set X} (ha : MeasurableSet A) :
    Tendsto (fun n ↦ S.measure.real (E n ∩ S.act (time (m n)) ⁻¹' A))
      (p : Filter ℕ) (𝓝 (c*S.measure.real A)) := by
  have hh := h.shift he (fun n ↦ -m n)
  have hl := hh.original (fun n ↦ (S.preserves _).measurable (he n)) hs
    (ht.congr fun n ↦ ((S.preserves _).measureReal_preimage (he n).nullMeasurableSet).symm) ha
  apply hl.congr
  intro n
  rw [← (S.preserves (time (m n))).measureReal_preimage
    (((S.preserves (time (-m n))).measurable (he n)).inter ha).nullMeasurableSet]
  congr 1
  ext x
  simp only [mem_preimage,mem_inter_iff,← Tower.act_add,neg_add_cancel,act_zero]

variable {R V : Mixing.System Z ℝ} {μ : Measure (ℝ × ℝ)} {F G : ℕ → Set ℝ}

theorem fst_small (h : IsJoining R V μ) (hf : ∀ n, MeasurableSet (F n))
    (ht : Tendsto (fun n ↦ R.measure.real (F n)) (p : Filter ℕ) (𝓝 0)) :
    Tendsto (fun n ↦ μ.real (Prod.fst ⁻¹' F n)) (p : Filter ℕ) (𝓝 0) :=
  ht.congr (fun n ↦ (h.fst.measureReal_preimage (hf n).nullMeasurableSet).symm)

theorem snd_small (h : IsJoining R V μ) (hg : ∀ n, MeasurableSet (G n))
    (ht : Tendsto (fun n ↦ V.measure.real (G n)) (p : Filter ℕ) (𝓝 0)) :
    Tendsto (fun n ↦ μ.real (Prod.snd ⁻¹' G n)) (p : Filter ℕ) (𝓝 0) :=
  ht.congr (fun n ↦ (h.snd.measureReal_preimage (hg n).nullMeasurableSet).symm)

theorem stable_prod (h : IsJoining R V μ)
    (hf : ∀ n, MeasurableSet (F n)) (hg : ∀ n, MeasurableSet (G n))
    (hF : Stable R p F) (hG : Stable V p G) :
    Stable h.system p (fun n ↦ F n ×ˢ G n) := by
  have := h.probability
  have hl := fst_small h (fun n ↦ ((R.preserves _).measurable (hf n)).symmDiff (hf n)) hF
  have hr := snd_small h (fun n ↦ ((V.preserves _).measurable (hg n)).symmDiff (hg n)) hG
  apply squeeze_zero (fun _ ↦ measureReal_nonneg) _ (small_union hl hr)
  intro n
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro z hz
  change z ∈ ((R.prodAct V (time 1) ⁻¹' F n ×ˢ G n) ∆ (F n ×ˢ G n)) at hz
  simp only [Mixing.System.prodAct,Prod.map,mem_symmDiff,mem_union,mem_prod,mem_preimage] at *
  tauto

theorem extra_shift (h : IsJoining R V μ) (he : h.system.IsErgodic)
    (hf : ∀ n, MeasurableSet (F n)) (hg : ∀ n, MeasurableSet (G n))
    (hs : Stable h.system p (fun n ↦ F n ×ˢ G n))
    (hc : 0 < c)
    (ht : Tendsto (fun n ↦ μ.real (F n ×ˢ G n)) (p : Filter ℕ) (𝓝 c))
    {m : ℕ → ℤ} {i j : ℤ} (h₁ : Tests R p F m i) (h₂ : Tests V p G m j)
    {A B : Set ℝ} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    μ.real (A ×ˢ B) = μ.real ((R.act (time i) ⁻¹' A) ×ˢ (V.act (time j) ⁻¹' B)) := by
  have := h.probability
  let U (n : ℕ) := (F n ×ˢ G n) ∩ h.system.act (time (m n)) ⁻¹' (A ×ˢ B)
  let W := (R.act (time i) ⁻¹' A) ×ˢ (V.act (time j) ⁻¹' B)
  have hw : MeasurableSet W :=
    ((R.preserves _).measurable ha).prod ((V.preserves _).measurable hb)
  have hp (n : ℕ) := (hf n).prod (hg n)
  have hl := fst_small h (fun n ↦ mismatch_meas (hf n) ha _ _) (h₁ A ha)
  have hr := snd_small h (fun n ↦ mismatch_meas (hg n) hb _ _) (h₂ B hb)
  have hh : Tendsto (fun n ↦ μ.real (U n)) (p : Filter ℕ) (𝓝 (c*μ.real W)) := by
    refine tendsto_events
      (fun n ↦ (hp n).inter ((h.invariant _).measurable (ha.prod hb)))
      (fun n ↦ (hp n).inter hw) ?_ (small_union hl hr) (hs.original hp he ht hw)
    intro n z hz
    simp only [W,Mixing.System.prodAct,Prod.map,mem_symmDiff,mem_union,mem_prod,
      mem_inter_iff,mem_preimage,mismatch] at hz ⊢
    tauto
  exact mul_left_cancel₀ hc.ne' (tendsto_nhds_unique (hs.moved hp he m ht (ha.prod hb)) hh)

end
end LightMixing.Exchange
end

/-! ## LightMixing.ExamplesErgodicSplit -/

section
noncomputable section
namespace LightMixing.Components
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {G Y Z L : Type*} [CommGroup G] [MeasurableSpace Y] [MeasurableSpace Z]
    [MeasurableSpace L] {R : Mixing.System G Y} {T : Mixing.System G Z}

theorem invariant_first (μ : Measure (Y × Z)) (g : G)
    (hm : MeasurePreserving (R.prodAct T g) μ μ) :
    MeasurePreserving (R.act g) μ.fst μ.fst := by
  refine ⟨(R.preserves g).measurable,?_⟩
  rw [Measure.fst,Measure.map_map (R.preserves g).measurable measurable_fst]
  have h := congrArg (fun ν : Measure (Y × Z) ↦ ν.map Prod.fst) hm.map_eq
  rw [Measure.map_map measurable_fst hm.measurable] at h
  exact h

theorem invariant_second (μ : Measure (Y × Z)) (g : G)
    (hm : MeasurePreserving (R.prodAct T g) μ μ) :
    MeasurePreserving (T.act g) μ.snd μ.snd := by
  refine ⟨(T.preserves g).measurable,?_⟩
  rw [Measure.snd,Measure.map_map (T.preserves g).measurable measurable_snd]
  have h := congrArg (fun ν : Measure (Y × Z) ↦ ν.map Prod.snd) hm.map_eq
  rw [Measure.map_map measurable_snd hm.measurable] at h
  exact h

/-- In a split of the product into invariant sublaws, disjointness
and ergodicity on one side force each summand to be a product. -/
theorem product_split (hD : Mixing.Disjoint R T) (he : T.IsErgodic)
    (μ ν : Measure (Y × Z)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ g, MeasurePreserving (R.prodAct T g) μ μ)
    (hν : ∀ g, MeasurePreserving (R.prodAct T g) ν ν)
    (h : μ + ν = R.measure.prod T.measure) :
    μ = μ.fst.prod T.measure := by
  have hf : μ.fst + ν.fst = R.measure := by rw [← Measure.fst_add,h,Measure.fst_prod]
  have hs : μ.snd + ν.snd = T.measure := by rw [← Measure.snd_add,h,Measure.snd_prod]
  have hd : ν.snd ≪ T.measure :=
    Measure.absolutelyContinuous_of_le (by
      rw [← hs]
      intro A
      rw [Measure.add_apply]
      exact le_add_self)
  have hnv : ν.snd = (ν.fst.prod T.measure).snd := by
    rw [Mixing.System.eq_smul_of_invariant_absolutelyContinuous he _ (fun g ↦
      invariant_second ν g (hν g)) hd]
    ext B hB
    rw [Measure.smul_apply,smul_eq_mul,Measure.snd_univ,Measure.snd_apply hB,
      show (Prod.snd : Y × Z → Z) ⁻¹' B = univ ×ˢ B by ext; simp,
      Measure.prod_prod,Measure.fst_univ]
  let M := μ + ν.fst.prod T.measure
  have hm : M.fst = R.measure := by
    unfold M
    rw [Measure.fst_add,Measure.fst_prod,hf]
  have hm' : M.snd = T.measure := by
    unfold M
    rw [Measure.snd_add,← hnv,hs]
  have hJ : IsJoining R T M := by
    refine ⟨⟨by rw [← Measure.fst_univ,hm,measure_univ]⟩,⟨measurable_fst,hm⟩,
      ⟨measurable_snd,hm'⟩,fun g ↦ ?_⟩
    have hnv' := (invariant_first ν g (hν g)).prod (T.preserves g)
    refine ⟨(hμ g).measurable,?_⟩
    unfold M
    rw [Measure.map_add _ _ (hμ g).measurable,(hμ g).map_eq]
    exact congrArg (μ + ·) hnv'.map_eq
  apply (Measure.add_left_inj (ν.fst.prod T.measure) _ _).mp
  rw [← Measure.add_prod,hf]
  exact hD _ hJ

variable (K : Kernel L (Y × Z)) [IsMarkovKernel K]

theorem integrate_product (m : Measure L) [IsFiniteMeasure m] (ν : Measure Z)
    [IsProbabilityMeasure ν] :
    (K.fst ×ₖ Kernel.const L ν) ∘ₘ m = (K ∘ₘ m).fst.prod ν := by
  apply Measure.ext_prod
  intro A B hA hB
  rw [Measure.bind_apply (hA.prod hB) (Kernel.aemeasurable _),Measure.prod_prod,
    Measure.fst_apply hA,Measure.bind_apply (measurable_fst hA) K.aemeasurable,
    ← lintegral_mul_const _ (K.measurable_coe (measurable_fst hA))]
  apply lintegral_congr
  intro u
  rw [Kernel.prod_apply,Measure.prod_prod,Kernel.const_apply,Kernel.fst_apply,
    Measure.map_apply measurable_fst hA]

end LightMixing.Components
end
end

/-! ## LightMixing.ExchangeComponents -/

/-! # Passing disjointness from ergodic joinings to all joinings -/

section

open MeasureTheory Filter Set Mixing ProbabilityTheory
open scoped ProbabilityTheory

namespace LightMixing.Exchange

noncomputable section

variable {G X Y : Type*} [CommGroup G] [Countable G] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] [Nonempty X] [Nonempty Y]
    {R : Mixing.System G X} {V : Mixing.System G Y}

theorem disjoint_of_ergodic_joinings (hr : R.IsErgodic) (hv : V.IsErgodic)
    (hE : ∀ μ, ∀ h : IsJoining R V μ, h.system.IsErgodic → μ = R.measure.prod V.measure) :
    Mixing.Disjoint R V := by
  intro μ h
  obtain ⟨C,hc,L,F,_,he⟩ := Components.exists_ergodic_factor h.system
  let K := F.conditionalKernel
  have havg : K ∘ₘ L.measure = μ := F.comp_conditionalKernel
  have ha : K.fst ∘ₘ L.measure = R.measure := by
    rw [show K.fst = K.map Prod.fst by ext z s _; simp [Kernel.fst_apply,Kernel.map_apply _ measurable_fst]]
    rw [← Measure.map_comp _ _ measurable_fst,havg,h.fst.map_eq]
  have hb : K.snd ∘ₘ L.measure = V.measure := by
    rw [show K.snd = K.map Prod.snd by ext z s _; simp [Kernel.snd_apply,Kernel.map_apply _ measurable_snd]]
    rw [← Measure.map_comp _ _ measurable_snd,havg,h.snd.map_eq]
  have hf := ae_kernel_eq_of_ergodic_barycenter hr _ _ ha (by
    intro g
    filter_upwards [he] with y hy
    obtain ⟨hi,_⟩ := hy
    rw [Kernel.fst_apply]
    exact Components.invariant_first (T := V) _ _ (hi g))
  have hs := ae_kernel_eq_of_ergodic_barycenter hv _ _ hb (by
    intro g
    filter_upwards [he] with y hy
    obtain ⟨hi,_⟩ := hy
    rw [Kernel.snd_apply]
    exact Components.invariant_second (R := R) _ _ (hi g))
  have hh : ∀ᵐ y ∂L.measure, K y = Kernel.const _ (R.measure.prod V.measure) y := by
    filter_upwards [he,hf,hs] with y hy hy₁ hy₂
    obtain ⟨hi,herg⟩ := hy
    rw [Kernel.fst_apply] at hy₁
    rw [Kernel.snd_apply] at hy₂
    rw [Kernel.const_apply]
    exact hE _ ⟨inferInstance,⟨measurable_fst,hy₁⟩,⟨measurable_snd,hy₂⟩,hi⟩ herg
  have h' := Measure.comp_congr hh
  rw [havg,Measure.const_comp,measure_univ,one_smul] at h'
  exact h'

end
end LightMixing.Exchange
end
