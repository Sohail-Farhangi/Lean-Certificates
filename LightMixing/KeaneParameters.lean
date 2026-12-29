module

public import LightMixing.LinearRoof
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-! ## LightMixing.ExamplesDoubleRoof -/

section
noncomputable section
namespace LightMixing.Flow
open Mixing MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

open Multiplicative TopologicalSpace

namespace DoubleRoof
open LinearRoof
open LightMixing.Exchange Suspension
variable {X : Type*} [MeasurableSpace X] {R : Mixing.System (Multiplicative ℝ) X}
    {a : ℝ}

variable {b : ℝ}

def roof2 (x : T × T) : ℝ := 1 + rep x.1 + Real.sqrt 2 * rep x.2
def rot2 (a b : ℝ) (x : T × T) := x + ((a:T),(b:T))

theorem sum2 (a b : ℝ) (q : ℕ) (x : T × T) :
    totalRoof (rot2 a b) roof2 q x =
      totalRoof (rot a) roof q x.1 + q / 2 +
        Real.sqrt 2 * (totalRoof (rot b) roof q x.2 - q / 2) := by
  have he : totalRoof (rot2 a b) roof2 q x =
      ∑ i ∈ Finset.range q, (roof ((rot a)^[i] x.1) + 1/2 +
        Real.sqrt 2 * (roof ((rot b)^[i] x.2) - 1/2)) := by
    apply Finset.sum_congr rfl
    intro i hi'
    clear hi'
    have hi : (rot2 a b)^[i] x = ((rot a)^[i] x.1,(rot b)^[i] x.2) := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (rot a),
          Function.iterate_succ_apply' (rot b),ih]
        rfl
    rw [hi]
    simp only [roof2,roof]
    ring
  rw [he,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  unfold totalRoof
  ring

theorem deviation2 (r : Approx a) (s : Approx b) (h : r.q = s.q) (x : T × T) :
    |totalRoof (rot2 a b) roof2 r.q x - r.q * (3/2 + Real.sqrt 2/2)| ≤
      5/2 + Real.sqrt 2 * (5/2) := by
  have he := roof_deviation s x.2
  rw [← h] at he
  rw [sum2, show totalRoof (rot a) roof r.q x.1 + (r.q : ℝ) / 2 +
      Real.sqrt 2 * (totalRoof (rot b) roof r.q x.2 - (r.q : ℝ)/2) -
      (r.q : ℝ) * (3/2 + Real.sqrt 2/2) =
    (totalRoof (rot a) roof r.q x.1 - r.q) +
      Real.sqrt 2 * (totalRoof (rot b) roof r.q x.2 - r.q) by ring]
  refine (abs_add_le _ _).trans (add_le_add (roof_deviation r _) ?_)
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)

/-- Uniform support conclusion for the two-dimensional example.
Only ergodicity and simultaneous rational approximations are used. -/
theorem full2 [StandardBorelSpace X]
    (S : Suspension R volume (rot2 a b) roof2)
    (ha : Irrational a) (he : Ergodic (rot2 a b) volume)
    (r : ℕ → Approx a) (s : ℕ → Approx b)
    (hr : Tendsto (fun j ↦ (r j).q) atTop atTop) (hs : ∀ j, (r j).q = (s j).q)
    {t : ℝ} (ht : t ≠ 0) :
    (timeMap R t).IsSupportGenerated (freeUltrafilters (Multiplicative ℤ)) := by
  let := circle_infinite ha
  have hc : Tendsto (fun j ↦ (r j).q • ((a:T),(b:T))) atTop (𝓝 0) := by
    have hs' := return_tendsto s (show Tendsto (fun j ↦ (s j).q) atTop atTop by
      simp_rw [← hs]; exact hr)
    simp_rw [← hs] at hs'
    exact (return_tendsto r hr).prodMk_nhds hs'
  have hd : BoundedDeviation volume (rot2 a b) roof2 (fun j ↦ (r j).q)
      (3/2 + Real.sqrt 2/2) :=
    ⟨_,fun j ↦ Eventually.of_forall (deviation2 (r j) (s j) (hs j))⟩
  obtain ⟨_,_,hg,_⟩ := proposition5_12 S he hr hc hd ht
  exact hg

end DoubleRoof
end LightMixing.Flow
end
end

/-! ## LightMixing.ExamplesContinuant -/

section
namespace LightMixing.Flow.Keane

def step (a : ℕ) (p : ℕ × ℕ) := (a * p.1 + p.2,p.1)

def act (L : List ℕ) (p : ℕ × ℕ) := L.foldr step p

/-- The classical continuant, with value one on the empty list. -/
def continuant (L : List ℕ) := (act L (1,0)).1

def dot (p q : ℕ × ℕ) := p.1 * q.1 + p.2 * q.2

theorem adjoint (L : List ℕ) (p q : ℕ × ℕ) :
    dot p (act L q) = dot (act L.reverse p) q := by
  induction L generalizing p with
  | nil => rfl
  | cons a L ih =>
    have he : dot p (act (a :: L) q) = dot (step a p) (act L q) := by
      change dot p (step a (act L q)) = _
      simp only [dot,step]
      ring
    rw [he,ih,List.reverse_cons]
    simp [act]

theorem reversal (L : List ℕ) : continuant L = continuant L.reverse := by
  simpa [dot,continuant] using adjoint L (1,0) (1,0)

theorem delete_ends {L : List ℕ} (h : L.reverse = L) :
    continuant L.tail = continuant L.dropLast := by
  rw [reversal,← List.dropLast_reverse,h]

theorem growth (L : List ℕ) (h : ∀ x ∈ L, 1 ≤ x) :
    L.length + 1 ≤ 2 * continuant L ∧ 1 ≤ (act L (1,0)).1 := by
  have he : (act L (1,0)).2 ≤ (act L (1,0)).1 ∧
      L.length + 1 ≤ (act L (1,0)).1 + (act L (1,0)).2 := by
    induction L with
    | nil => simp [act]
    | cons a L ih =>
      have ha := h a (List.mem_cons_self ..)
      obtain ⟨hu,hv⟩ := ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))
      let p := act L (1,0)
      have hp : 0 < p.1 := by unfold p; omega
      have h' : p.1 ≤ a * p.1 := Nat.le_mul_of_pos_left p.1 ha
      change (step a p).2 ≤ (step a p).1 ∧
        (a::L).length + 1 ≤ (step a p).1 + (step a p).2
      change L.length + 1 ≤ p.1 + p.2 at hv
      simp only [step,List.length_cons]
      omega
  unfold continuant
  omega

end LightMixing.Flow.Keane
end

/-! ## LightMixing.ExamplesThueMorse -/

section
namespace LightMixing.Flow.Keane

/-- The binary Thue–Morse sequence. -/
def bit (n : ℕ) : Bool :=
  if _h : n = 0 then false else if n % 2 = 0 then bit (n/2) else !(bit (n/2))
termination_by n
decreasing_by all_goals omega

theorem bit_even (n : ℕ) : bit (2*n) = bit n := by
  by_cases h : n = 0
  · rw [h,mul_zero]
  rw [bit,dite_eq_right (by omega),ite_eq_left (by omega),show 2*n/2 = n by omega]

theorem bit_odd (n : ℕ) : bit (2*n+1) = !(bit n) := by
  rw [bit,dite_eq_right (by omega),ite_eq_right (by omega),show (2*n+1)/2 = n by omega]

def digit (n : ℕ) : ℕ := if bit n then 2 else 1

theorem digit_values (n : ℕ) : digit n = 1 ∨ digit n = 2 := by
  unfold digit
  split <;> simp

theorem bit_not_periodic (p : ℕ) (hp : 0 < p) (N : ℕ) :
    ¬ ∀ n ≥ N, bit (n+p) = bit n := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro h
    let k := p/2
    by_cases he : p = 2*k
    · refine ih k (by omega) (by omega) ?_
      intro n hn
      have hh := h (2*n) (by omega)
      rw [he,← Nat.mul_add,bit_even,bit_even] at hh
      exact hh
    · have ho : p = 2*k+1 := by omega
      have hh (n : ℕ) (hn : N ≤ n) : bit (n+k) = bit (n+k+1) := by
        have h1 := h (2*n) (by omega)
        have h2 := h (2*n+1) (by omega)
        rw [show 2*n+p = 2*(n+k)+1 by omega,bit_odd,bit_even] at h1
        rw [show 2*n+1+p = 2*(n+k+1) by omega,bit_even,bit_odd] at h2
        rw [h2,← h1,Bool.not_not]
      have hc := hh (2*N+k) (by omega)
      rw [show 2*N+k+k = 2*(N+k) by omega,bit_even,bit_odd] at hc
      cases h' : bit (N+k) <;> simp [h'] at hc

theorem not_eventually_periodic (p : ℕ) (hp : 0 < p) (N : ℕ) :
    ¬ ∀ n ≥ N, digit (n+p) = digit n := by
  intro h
  apply bit_not_periodic p hp N
  intro n hn
  have he := h n hn
  cases h1 : bit (n+p) <;> cases h2 : bit n <;> simp_all only [digit] <;> norm_num at he

theorem bit_block (n : ℕ) : bit n =
    if n%4 = 0 ∨ n%4 = 3 then bit (n/4) else !(bit (n/4)) := by
  rcases (show n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 by omega) with h|h|h|h
  · conv_lhs => rw [show n = 2*(2*(n/4)) by omega,bit_even,bit_even]
    simp [h]
  · conv_lhs => rw [show n = 2*(2*(n/4))+1 by omega,bit_odd,bit_even]
    simp [h]
  · conv_lhs => rw [show n = 2*(2*(n/4)+1) by omega,bit_even,bit_odd]
    simp [h]
  · conv_lhs => rw [show n = 2*(2*(n/4)+1)+1 by omega,bit_odd,bit_odd]
    simp [h]

theorem mirror (k i j : ℕ) (h : i+j+1 = 4^k) : bit i = bit j := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero] at h
    rw [show i = j by omega]
  | succ k ih =>
    rw [pow_succ] at h
    rw [bit_block i,bit_block j,ih (i/4) (j/4) (by omega)]
    split_ifs <;> first | rfl | omega

end LightMixing.Flow.Keane
end

/-! ## LightMixing.ExamplesKeanePrefixes -/

section
noncomputable section
namespace LightMixing.Flow.Keane
open Filter Set Exchange
open scoped Topology

def block (j q : ℕ) : List ℕ := List.ofFn (fun i : Fin q ↦ digit (j+i.val))

theorem split_first (j n : ℕ) : block j (n+1) = digit j :: block (j+1) n := by
  rw [block,List.ofFn_succ,block]
  simp only [Fin.val_zero,add_zero,Fin.val_succ,add_assoc,add_comm 1]

theorem palindrome (k : ℕ) : (block 0 (4^k)).reverse = block 0 (4^k) := by
  apply List.ext_getElem List.length_reverse
  intro i hi hi'
  rw [List.getElem_reverse]
  simp only [block,List.length_ofFn,List.getElem_ofFn,zero_add,digit] at hi' ⊢
  rw [mirror k (4^k-1-i) i (by omega)]

theorem common_denominator (k : ℕ) :
    continuant (block 1 (4^k-1)) = continuant (block 0 (4^k-1)) := by
  have hp : (4^k-1)+1 = 4^k := Nat.sub_add_cancel (Nat.one_le_pow k 4 (by decide))
  have ht : (block 0 (4^k)).tail = block 1 (4^k-1) := by
    have he := split_first 0 (4^k-1)
    rw [hp] at he
    rw [he]
    rfl
  have hd : (block 0 (4^k)).dropLast = block 0 (4^k-1) := by
    apply List.ext_getElem (by simp [block])
    intro i h h'
    rw [List.getElem_dropLast]
    simp only [block,List.getElem_ofFn]
  rw [← ht,← hd]
  exact delete_ends (palindrome k)

theorem denominator_growth (j n : ℕ) : n+1 ≤ 2 * continuant (block j n) ∧
    0 < continuant (block j n) := by
  have hh : ∀ m ∈ block j n, 1 ≤ m := by
    intro m hm
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hm
    subst m
    rcases digit_values (j + i.val) with h|h <;> omega
  have he := growth (block j n) hh
  rw [show (block j n).length = n from List.length_ofFn] at he
  exact ⟨he.1,he.2⟩

theorem denominator_escape (j : ℕ) :
    Tendsto (fun k ↦ continuant (block j (4^k-1))) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2*b)] with k hk
  have h1 : k < 4^k := Nat.lt_pow_self (by decide)
  have h2 := (denominator_growth j (4^k-1)).1
  omega

end LightMixing.Flow.Keane
end
end

/-! ## LightMixing.ExamplesKeaneExpansion -/

section
noncomputable section
namespace LightMixing.Flow.Keane
open Filter Set Exchange
open scoped Topology

/-- The sequence of complete fractional tails of the continued fraction
whose positive partial quotients are the Thue–Morse word on 1 and 2. -/
structure Expansion where
  x : ℕ → ℝ
  lower : ∀ n, 1/3 ≤ x n
  upper : ∀ n, x n ≤ 3/4
  next : ∀ n, x n = 1 / ((digit n : ℝ) + x (n+1))

theorem digit_bounds (n : ℕ) : 1 ≤ (digit n : ℝ) ∧ (digit n : ℝ) ≤ 2 := by
  rcases digit_values n with h|h <;> norm_num [h]

def truncation : ℕ → ℕ → ℝ
  | 0, _ => 1/2
  | n+1, j => 1 / ((digit j : ℝ) + truncation n (j+1))

theorem truncation_bounds (n j : ℕ) : truncation n j ∈ Icc (1/3 : ℝ) (3/4) := by
  induction n generalizing j with
  | zero => norm_num [truncation]
  | succ n ih =>
    obtain ⟨hu,hv⟩ := ih (j+1)
    obtain ⟨h1,h2⟩ := digit_bounds j
    have hd : 0 < (digit j : ℝ) + truncation n (j+1) := by linarith
    rw [truncation,mem_Icc,le_div_iff₀ hd,div_le_iff₀ hd]
    constructor <;> linarith

/-- Existence by compactness of all truncated tails at once. -/
theorem exists_expansion : Nonempty Expansion := by
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let f := fun j n ↦ truncation (n-j) j
  have hc (j) : ∃ x ∈ Icc (1/3:ℝ) (3/4), Tendsto (f j) (u : Filter ℕ) (𝓝 x) := by
    obtain ⟨x,hx,hl⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map (f j))
      (show Icc (1/3:ℝ) (3/4) ∈ u.map (f j) from
        (Eventually.of_forall fun n ↦ truncation_bounds (n-j) j :
          ∀ᶠ n in (u : Filter ℕ), f j n ∈ Icc (1/3:ℝ) (3/4)))
    exact ⟨x,hx,hl⟩
  choose x hx hl using hc
  refine ⟨⟨x,fun i ↦ (hx i).1,fun i ↦ (hx i).2,?_⟩⟩
  intro j
  have hp : (digit j : ℝ) + x (j+1) ≠ 0 := by
    linarith [(digit_bounds j).1,(hx (j+1)).1]
  apply tendsto_nhds_unique (hl j)
  refine (tendsto_const_nhds.div ((hl (j+1)).const_add (digit j : ℝ)) hp).congr' ?_
  filter_upwards [(eventually_gt_atTop j).filter_mono hu] with n hn
  dsimp only [f]
  rw [show n-j = (n-(j+1))+1 by omega,truncation]
  rfl

namespace Expansion
variable (E : Expansion)

theorem unit (n : ℕ) : E.x n ∈ Ioo (0:ℝ) 1 :=
  ⟨by linarith [E.lower n],by linarith [E.upper n]⟩

theorem reciprocal (n : ℕ) : 1 / E.x n = digit n + E.x (n+1) := by
  rw [E.next n,one_div_one_div]

theorem shifted (n : ℕ) : Int.fract (1 / E.x n) = E.x (n+1) := by
  rw [E.reciprocal,Int.fract_natCast_add,Int.fract_eq_self.mpr ⟨(E.unit _).1.le,(E.unit _).2⟩]

theorem digit_eq (n : ℕ) : ⌊1 / E.x n⌋ = digit n := by
  rw [E.reciprocal,Int.floor_natCast_add,Int.floor_eq_zero_iff.mpr
    ⟨(E.unit _).1.le,(E.unit _).2⟩,add_zero]

theorem injective : Function.Injective E.x := by
  have h : ∀ i j, i < j → E.x i ≠ E.x j := by
    intro i j hij he
    have hh (n : ℕ) : E.x (i+n) = E.x (j+n) := by
      induction n with
      | zero => exact he
      | succ n ih => rw [← add_assoc,← add_assoc,← E.shifted,← E.shifted,ih]
    apply not_eventually_periodic (j-i) (by omega) i
    intro n hn
    have h' : E.x (n+(j-i)) = E.x n := by
      rw [show n+(j-i) = j+(n-i) by omega,← hh,Nat.add_sub_of_le hn]
    have hd := congrArg (fun x : ℝ ↦ ⌊1/x⌋) h'
    simpa only [E.digit_eq,Int.natCast_inj] using hd
  intro i j hij
  exact le_antisymm (le_of_not_gt fun hji ↦ h j i hji hij.symm)
    (le_of_not_gt fun hij' ↦ h i j hij' hij)

end Expansion

end LightMixing.Flow.Keane
end
end

/-! ## LightMixing.ExamplesKeaneQuad -/

section
noncomputable section
namespace LightMixing.Flow.Keane
open Filter Set Exchange
open scoped Topology

abbrev Quad := ℤ × ℤ × ℤ
namespace Quad
variable (P : Quad)

def a : ℝ := P.1
def b : ℝ := P.2.1
def c : ℝ := P.2.2
def val (x : ℝ) := a P * x^2 + b P * x + c P
def transform (n : ℕ) : Quad :=
  (P.2.2,P.2.1 + 2*n*P.2.2,P.1+n*P.2.1+(n:ℤ)^2*P.2.2)
def disc := b P ^ 2 - 4 * a P * c P

theorem transforms (n : ℕ) :
    a (transform P n) = c P ∧
    b (transform P n) = b P + 2*n*c P ∧
    c (transform P n) = a P + n*b P + (n:ℝ)^2*c P := by
  simp [transform,a,b,c]

theorem disc_invariant (n : ℕ) : disc (transform P n) = disc P := by
  obtain ⟨ha,hb,hc⟩ := transforms P n
  unfold disc
  rw [ha,hb,hc]
  ring

theorem transform_ne (n : ℕ) (hp : P ≠ 0) : transform P n ≠ 0 := by
  intro h
  have ha : P.2.2 = 0 := congrArg Prod.fst h
  have hb : P.2.1 + 2*n*P.2.2 = 0 := congrArg (fun z : Quad ↦ z.2.1) h
  have hc : P.1+n*P.2.1+(n:ℤ)^2*P.2.2 = 0 := congrArg (fun z : Quad ↦ z.2.2) h
  apply hp
  exact Prod.ext (by simp [ha] at hb hc; simpa [hb] using hc)
    (Prod.ext (by simpa [ha] using hb) ha)

theorem transform_root (n : ℕ) (y : ℝ) (hy : 0 < y)
    (h : val P (1/(n+y)) = 0) : val (transform P n) y = 0 := by
  have hh : (n:ℝ)+y ≠ 0 := by positivity
  obtain ⟨ha,hb,hc⟩ := transforms P n
  unfold val at *
  rw [ha,hb,hc]
  field_simp at h
  linarith

theorem disc_root {x : ℝ} (h : val P x = 0) :
    (b P + 2 * a P * x)^2 = disc P := by
  unfold disc
  unfold val at h
  linear_combination 4 * a P * h

theorem finite_roots (hp : P ≠ 0) : {x : ℝ | val P x = 0}.Finite := by
  let D := {x : ℝ | val P x = 0}
  by_cases hh : D.Subsingleton
  · exact hh.finite
  obtain ⟨x,hx,y,hy,hxy⟩ := not_subsingleton_iff.mp hh
  have hf (u : ℝ) (hu : u ∈ D) (hne : x ≠ u) : a P * (x+u) + b P = 0 := by
    have he : (x-u)*(a P*(x+u)+b P) = 0 := by
      change val P x = 0 at hx
      change val P u = 0 at hu
      unfold val at hx hu
      linarith
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hne)
  apply (finite_singleton y |>.insert x).subset
  intro z hz
  by_contra hn
  have hxz : x ≠ z := fun he ↦ hn (Or.inl he.symm)
  have hyz : y ≠ z := fun he ↦ hn (Or.inr he.symm)
  have h1 := hf _ hy hxy
  have h2 := hf _ hz hxz
  have ha : a P = 0 := (mul_eq_zero.mp (show a P * (y-z) = 0 by linarith)).resolve_right
    (sub_ne_zero.mpr hyz)
  have hb : b P = 0 := by simpa [ha] using h1
  change val P x = 0 at hx
  have hc : c P = 0 := by simpa [val,ha,hb] using hx
  unfold a at ha
  unfold b at hb
  unfold c at hc
  apply hp
  exact Prod.ext (by exact_mod_cast ha) (Prod.ext (by exact_mod_cast hb) (by exact_mod_cast hc))

end Quad

end LightMixing.Flow.Keane
end
end

/-! ## LightMixing.ExamplesKeaneBound -/

section
noncomputable section
namespace LightMixing.Flow.Keane
open Filter Set Exchange
open scoped Topology

namespace Expansion
open Quad

variable (E : Expansion)

def polynomials (P : Quad) : ℕ → Quad
  | 0 => P
  | n+1 => transform (polynomials P n) (digit n)

theorem tails {P : Quad} (hp : P ≠ 0) (h : val P (E.x 0) = 0) (n : ℕ) :
    polynomials P n ≠ 0 ∧ val (polynomials P n) (E.x n) = 0 ∧
      disc (polynomials P n) = disc P := by
  induction n with
  | zero => exact ⟨hp,h,rfl⟩
  | succ n ih =>
    rw [polynomials]
    obtain ⟨h1,h2,h3⟩ := ih
    rw [E.next n] at h2
    exact ⟨transform_ne _ _ h1,transform_root _ _ _ (E.unit _).1 h2,
      (disc_invariant _ _).trans h3⟩

theorem estimate {P : Quad} {x M K : ℝ} (hx : x ∈ Icc 0 (3/4 : ℝ)) (h : val P x = 0)
    (hd : |b P + 2 * a P * x| = M) (hm : 4*M ≤ K) (hk : |a P| ≤ K) :
    |b P| ≤ 3*K ∧ |c P| ≤ K := by
  have hp : 0 ≤ K := (abs_nonneg _).trans hk
  have hm' : 0 ≤ M := by rw [← hd]; exact abs_nonneg _
  have hr : |x| ≤ 3/4 := by rw [abs_of_nonneg hx.1]; exact hx.2
  constructor
  · have h' : |2*a P*x| ≤ 2*K*(3/4) := by
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      gcongr
    have he := abs_sub_le (b P + 2*a P*x) 0 (2*a P*x)
    rw [sub_zero,zero_sub,abs_neg,add_sub_cancel_right,hd] at he
    linarith
  · have he : c P = a P*x^2 - (b P+2*a P*x)*x := by
      unfold val at h
      linarith
    rw [he]
    have h' := abs_sub (a P*x^2) ((b P+2*a P*x)*x)
    rw [abs_mul,abs_mul,abs_pow,hd] at h'
    have h1 : |a P| * |x|^2 ≤ K*(3/4)^2 := by gcongr
    have h2 : M*|x| ≤ M*(3/4) := by gcongr
    linarith

theorem bounded {P : Quad} (hp : P ≠ 0) (h : val P (E.x 0) = 0) :
    ∃ K, ∀ n, |a (polynomials P n)| ≤ K ∧ |b (polynomials P n)| ≤ 3*K ∧
      |c (polynomials P n)| ≤ K := by
  let M := |b P + 2 * a P * E.x 0|
  let K := |a P| + 4*M
  have hm : 4*M ≤ K := le_add_of_nonneg_left (abs_nonneg _)
  have he (n) : |b (polynomials P n) + 2 * a (polynomials P n) * E.x n| = M := by
    obtain ⟨_,hz,hd⟩ := E.tails hp h n
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      ((disc_root _ hz).trans (hd.trans (disc_root _ h).symm)) with he | he
    · exact congrArg _ he
    · exact (congrArg _ he).trans (abs_neg _)
  have h' (n) (hk : |a (polynomials P n)| ≤ K) :=
    estimate ⟨(E.unit n).1.le,E.upper n⟩ (E.tails hp h n).2.1 (he n) hm hk
  refine ⟨K,fun n ↦ ?_⟩
  have hk : |a (polynomials P n)| ≤ K := by
    induction n with
    | zero =>
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (abs_nonneg _))
    | succ n ih => exact (h' n ih).2
  exact ⟨hk,h' n hk⟩

end Expansion

end LightMixing.Flow.Keane
end
end

/-! ## LightMixing.ExamplesConvergent -/

section
noncomputable section
namespace LightMixing.Flow.Keane
open Filter Set Exchange
open scoped Topology

structure TailData (a : ℝ) (z : ℕ × ℕ) where
  coprime : Nat.Coprime z.2 z.1
  pos : 0 < z.1
  r : ℝ
  rpos : 0 < r
  rlt : r < 1
  v : ℕ
  w : ℕ
  det : |(z.1:ℝ)*w - z.2*v| = 1
  value : a = ((z.2:ℝ) + r*w) / ((z.1:ℝ) + r*v)

namespace TailData
variable {a : ℝ} {z : ℕ × ℕ}

def empty (ha : a ∈ Ioo (0:ℝ) 1) : TailData a (1,0) where
  coprime := by simp
  pos := by decide
  r := a
  rpos := ha.1
  rlt := ha.2
  v := 0
  w := 1
  det := by norm_num
  value := by simp

def prepend (D : TailData a z) (n : ℕ) (hn : 0 < n) :
    TailData (1 / ((n:ℝ)+a)) (step n z) where
  coprime := (Nat.coprime_mul_right_add_right _ _ _).mpr D.coprime.symm
  pos := Nat.add_pos_left (Nat.mul_pos hn D.pos) _
  r := D.r
  rpos := D.rpos
  rlt := D.rlt
  v := n*D.v + D.w
  w := D.v
  det := by
    simp only [step,Nat.cast_add,Nat.cast_mul]
    rw [show ((n:ℝ)*z.1 + z.2)*D.v - z.1*(n*D.v+D.w) =
        -((z.1:ℝ)*D.w-z.2*D.v) by ring,abs_neg,D.det]
  value := by
    have hq := D.pos
    have hr := D.rpos
    have h : 0 < (z.1:ℝ) + D.r * D.v := by positivity
    simp only [step,Nat.cast_add,Nat.cast_mul,D.value]
    have h' : 0 < (n:ℝ) + ((z.2:ℝ) + D.r * D.w) / ((z.1:ℝ) + D.r * D.v) :=
      add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    have h'' : 0 < (n:ℝ)*z.1 + z.2 + D.r*((n:ℝ)*D.v + D.w) := by positivity
    field_simp
    ring

theorem error (D : TailData a z) : |a - (z.2:ℝ) / z.1| ≤ 1 / (z.1:ℝ)^2 := by
  have hq : 0 < (z.1:ℝ) := by exact_mod_cast D.pos
  have hr := D.rpos
  have hd : 0 < (z.1:ℝ) + D.r * D.v := by positivity
  rw [D.value,div_sub_div _ _ hd.ne' hq.ne',
    show ((z.2:ℝ) + D.r * D.w) * z.1 - ((z.1:ℝ) + D.r * D.v) * z.2 =
      D.r * ((z.1:ℝ)*D.w - z.2*D.v) by ring,
    abs_div,abs_mul,D.det,mul_one,abs_of_pos hr,abs_of_pos (mul_pos hd hq)]
  refine (div_le_div_of_nonneg_right D.rlt.le (mul_pos hd hq).le).trans ?_
  apply one_div_le_one_div_of_le (by positivity)
  rw [sq]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hq.le

def approx (D : TailData a z) : Approx a where
  p := z.2
  q := z.1
  pos := D.pos
  coprime := by simpa using D.coprime
  error := by simpa using D.error

end TailData

end LightMixing.Flow.Keane
end
end

/-! ## LightMixing.ExamplesKeaneCommon -/

section
noncomputable section
namespace LightMixing.Flow.Keane
open Filter Set Exchange
open scoped Topology

namespace Expansion
variable (E : Expansion)

def convergent (j n : ℕ) : TailData (E.x j) (act (block j n) (1,0)) := by
  induction n generalizing j with
  | zero =>
    rw [show block j 0 = [] by simp [block]]
    exact TailData.empty (E.unit _)
  | succ n ih =>
    rw [split_first,E.next j]
    exact (ih (j+1)).prepend (digit j) (by rcases digit_values j with h|h <;> omega)

def r (j k : ℕ) : Approx (E.x j) := (E.convergent j (4^k-1)).approx

theorem common (k : ℕ) : (E.r 0 k).q = (E.r 1 k).q := (common_denominator k).symm

theorem escape (j : ℕ) : Tendsto (fun k ↦ (E.r j k).q) atTop atTop :=
  denominator_escape j

/-- Keane's prescribed pair has arbitrarily large common convergent
denominators. The second rotation is the fractional part of the
reciprocal of the first. -/
theorem approximation_pair :
    ∃ (r : ℕ → Approx (E.x 0)) (s : ℕ → Approx (Int.fract (1 / E.x 0))),
      Tendsto (fun j ↦ (r j).q) atTop atTop ∧ ∀ j, (r j).q = (s j).q := by
  rw [E.shifted]
  exact ⟨E.r 0,E.r 1,E.escape 0,E.common⟩

end Expansion

end LightMixing.Flow.Keane
end
end

/-! ## LightMixing.ExamplesKeaneIndependence -/

section
noncomputable section
namespace LightMixing.Flow.Keane
open Filter Set Exchange
open scoped Topology

namespace Expansion
open Quad

variable (E : Expansion)

/-- An eventually nonperiodic continued fraction on these digits
cannot satisfy an integral quadratic equation. -/
theorem nonquadratic (P : Quad) (hp : P ≠ 0) : val P (E.x 0) ≠ 0 := by
  intro h
  obtain ⟨K,hK⟩ := E.bounded hp h
  let N := ⌈3 * K⌉
  let I := Icc (-N) N
  have hI : I.Finite := finite_Icc _ _
  let Q := (I ×ˢ I ×ˢ I) \ {(0 : Quad)}
  have hQ : Q.Finite := (hI.prod (hI.prod hI)).sdiff
  have hmem (m : ℤ) (hm : |(m:ℝ)| ≤ 3*K) : m ∈ I := by
    have hm' : |m| ≤ N := by
      have hle := hm.trans (Int.le_ceil (3*K))
      exact_mod_cast hle
    exact abs_le.mp hm'
  apply infinite_range_of_injective E.injective
  refine (hQ.biUnion (t := fun p ↦ {x | val p x = 0}) fun p hp' ↦
    finite_roots p hp'.2).subset ?_
  rintro _ ⟨n,rfl⟩
  obtain ⟨h1,h2,h3⟩ := hK n
  have hle : K ≤ 3*K := by linarith [(abs_nonneg _).trans h1]
  obtain ⟨hn,hr,_⟩ := E.tails hp h n
  exact mem_iUnion₂.mpr ⟨polynomials P n,
    ⟨⟨hmem _ (h1.trans hle),hmem _ h2,hmem _ (h3.trans hle)⟩,hn⟩,hr⟩

/-- Integer independence of one, the rotation and the
fractional part of its reciprocal. -/
theorem independent (k m n : ℤ) (h : k + m * E.x 0 + n * E.x 1 = 0) :
    k = 0 ∧ m = 0 ∧ n = 0 := by
  let P : Quad := (m,k - n*(digit 0),n)
  have hprod : (digit 0 + E.x 1) * E.x 0 = 1 :=
    (eq_div_iff (E.unit 0).1.ne').mp (E.reciprocal 0).symm
  have hP : P = 0 := by
    by_contra hp
    apply E.nonquadratic P hp
    simp only [val,a,b,c,P,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    linear_combination (E.x 0) * h - (n:ℝ) * hprod
  have hm : m = 0 := congrArg Prod.fst hP
  have hn : n = 0 := congrArg (fun p : Quad ↦ p.2.2) hP
  have hk : k - n * (digit 0) = 0 := congrArg (fun p : Quad ↦ p.2.1) hP
  exact ⟨by simpa [hn] using hk,hm,hn⟩

theorem irrational : Irrational (E.x 0) ∧ Irrational (E.x 1) := by
  constructor <;> rw [irrational_iff_ne_rational] <;> intro a b hb he
  · have he' := (eq_div_iff (show (b:ℝ) ≠ 0 by exact_mod_cast hb)).mp he
    exact hb (E.independent (-a) b 0 (by push_cast; linarith)).2.1
  · have he' := (eq_div_iff (show (b:ℝ) ≠ 0 by exact_mod_cast hb)).mp he
    exact hb (E.independent (-a) 0 b (by push_cast; linarith)).2.2

end Expansion

end LightMixing.Flow.Keane
end
end
