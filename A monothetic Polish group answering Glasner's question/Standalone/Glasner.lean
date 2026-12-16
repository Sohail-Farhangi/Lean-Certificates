module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Dynamics.Minimal
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.UnitInterval

/-! # A monothetic minimally almost periodic Polish group that is not extremely amenable

Main theorem: Katznelson.Glasner.glasner, at the end of this file.
The initial sections include the finite rotation machinery and cyclic sphere maps
from the Katznelson certificate. See README.md for sources, build instructions,
and the relationship with the exposition. The Glasner argument begins at Glasner.Aut. -/

@[expose] public section

/-! ## Katznelson.Defs -/

/-! Distances are natural numbers. The predicates below always ignore zero;
the constructed sets themselves exclude zero. -/
section
noncomputable section
namespace Katznelson
abbrev Torus := AddCircle (1 : ℝ)

def Hits {ι : Type} (α : ι → Torus) (ε : ℝ) (n : ℕ) : Prop :=
  ∀ j, ‖n • α j‖ < ε

def Tests (R : Set ℕ) (d : ℕ) (ε : ℝ) : Prop :=
  ∀ α : Fin d → Torus, ∃ n ∈ R, 0 < n ∧ Hits α ε n

def BohrRank (R : Set ℕ) (d : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tests R d ε

def Bohr (R : Set ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → BohrRank R d

def Proper (R : Set ℕ) {C : Type} (c : ℤ → C) : Prop :=
  ∀ n ∈ R, 0 < n → ∀ x : ℤ, c (x + n) ≠ c x

def Colorable (R : Set ℕ) (q : ℕ) : Prop :=
  ∃ c : ℤ → Fin q, Proper R c

def ChromaticRec (R : Set ℕ) : Prop :=
  ∀ q, ¬ Colorable R q

def ChromaticNumber (R : Set ℕ) (q : ℕ) : Prop :=
  Colorable R q ∧ ∀ k < q, ¬ Colorable R k

def Syndetic (A : Set ℤ) : Prop :=
  ∃ F : Finset ℤ, ∀ t : ℤ, ∃ j ∈ F, t + j ∈ A

def Independent (A : Set ℤ) (R : Set ℕ) : Prop :=
  ∀ n ∈ R, 0 < n → ∀ x ∈ A, x + (n : ℤ) ∉ A

def DiffRec (R : Set ℕ) : Prop :=
  ∀ A : Set ℤ, Syndetic A → ¬ Independent A R

end Katznelson
end
end

/-! ## Katznelson.Slope -/

/-! A real slope obtained by comparing two integer paths. -/
section
namespace Katznelson.Increments

variable {q : ℕ} {c : ℤ → Fin q} {R : Set ℕ}

def step (c : ℤ → Fin q) (n : ℕ) (x : ℤ) : ℤ :=
  let a : ℤ := (c (x+n)).val
  let b : ℤ := (c x).val
  a - b + if b < a then 0 else q

def Compatible (R : Set ℕ) (c : ℤ → Fin q) (g : ℕ) (b : ℤ → ℤ) : Prop :=
  (∀ t, (q : ℤ) ∣ b t - ((c (t+g)).val - (c t).val : ℤ)) ∧
  ∀ n ∈ R, 0 < n → ∀ x : ℤ,
    step c n (x+g) - step c n x = b (x+n) - b x

theorem step_congr (c : ℤ → Fin q) (n : ℕ) (t : ℤ) :
    (q : ℤ) ∣ step c n t - ((c (t+n)).val - (c t).val : ℤ) := by
  simp only [step, add_sub_cancel_left]
  split <;> simp

theorem step_range (hc : Proper R c) {n : ℕ} (hn : n ∈ R) (hp : 0 < n) (x : ℤ) :
    1 ≤ step c n x ∧ step c n x ≤ (q : ℤ) - 1 := by
  have h := hc n hn hp x
  have ht := (c (x+n)).isLt
  have hs := (c x).isLt
  simp only [step]
  split <;> omega

theorem compatible_step (hsmall : q ≤ 3) (hc : Proper R c)
    {g : ℕ} (hg : g ∈ R) (hg0 : 0 < g) :
    Compatible R c g (step c g) := by
  refine ⟨step_congr _ _, ?_⟩
  intro n hn hn0 x
  have hd := dvd_sub
    (dvd_sub (step_congr c n (x+g)) (step_congr c n x))
    (dvd_sub (step_congr c g (x+n)) (step_congr c g x))
  rw [add_right_comm x (g : ℤ) (n : ℤ)] at hd
  have h₁ := step_range hc hn hn0 (x+g)
  have h₂ := step_range hc hn hn0 x
  have h₃ := step_range hc hg hg0 (x+n)
  have h₄ := step_range hc hg hg0 x
  have hq := (c x).isLt
  interval_cases q <;> norm_num at hd <;> omega

theorem Compatible.sub {g r : ℕ} {b d : ℤ → ℤ}
    (h : Compatible R c g b) (k : Compatible R c r d) (hle : r ≤ g) :
    Compatible R c (g-r) (fun t => b (t-r) - d (t-r)) := by
  constructor
  · intro t
    have ht := dvd_sub (h.1 (t-r)) (k.1 (t-r))
    rw [sub_add_cancel, show t - (r : ℤ) + g = t + ((g-r : ℕ) : ℤ) by omega] at ht
    convert ht using 1
    ring
  · intro n hn hp x
    have hb := h.2 n hn hp (x-r)
    have hd := k.2 n hn hp (x-r)
    rw [sub_add_cancel] at hd
    rw [show x - (r : ℤ) + g = x + ((g-r : ℕ) : ℤ) by omega] at hb
    dsimp only
    rw [show x + (n : ℤ) - r = x - r + n by omega]
    omega

theorem common_generator (hsmall : q ≤ 3) (hc : Proper R c)
    (hnon : ∃ r ∈ R, 0 < r) :
    ∃ g : ℕ, 0 < g ∧ (∃ b, Compatible R c g b) ∧ ∀ n ∈ R, 0 < n → g ∣ n := by
  classical
  let Q := fun n => 0 < n ∧ ∃ b, Compatible R c n b
  obtain ⟨r,hr,hpos⟩ := hnon
  have hQ : ∃ n, Q n := ⟨r,hpos,_,compatible_step hsmall hc hr hpos⟩
  let g := Nat.find hQ
  obtain ⟨hg,b,hb⟩ := Nat.find_spec hQ
  refine ⟨g,hg,⟨b,hb⟩,?_⟩
  have hd : ∀ n, Q n → g ∣ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro h
      have hle : g ≤ n := Nat.find_min' hQ h
      rcases h with ⟨hn,d,hh⟩
      by_cases he : n = g
      · exact he.symm ▸ dvd_refl _
      have hm := ih (n-g) (by omega) ⟨by omega, _, hh.sub hb hle⟩
      simpa [Nat.sub_add_cancel hle] using dvd_add hm (dvd_refl g)
  exact fun n hn hp => hd n ⟨hp,_,compatible_step hsmall hc hn hp⟩

def path (b : ℤ → ℤ) (g : ℕ) : ℕ → ℤ
  | 0 => 0
  | i+1 => path b g i + b (i * g : ℤ)

variable {g : ℕ} {b : ℤ → ℤ}

theorem path_congr (h : Compatible R c g b) (i : ℕ) :
    (q : ℤ) ∣ path b g i - ((c (i*g : ℤ)).val - (c 0).val : ℤ) := by
  induction i with
  | zero => simp [path]
  | succ i ih =>
    rw [path, Nat.cast_succ, add_mul, one_mul]
    convert dvd_add ih (h.1 (i*g : ℤ)) using 1
    ring

def offset (b : ℤ → ℤ) (g : ℕ) (c : ℤ → Fin q) (k : ℕ) : ℤ :=
  path b g k - step c (k*g) 0

theorem offset_dvd (h : Compatible R c g b) (k : ℕ) :
    (q : ℤ) ∣ offset b g c k := by
  have hd := dvd_sub (path_congr h k) (step_congr c (k*g) 0)
  rw [zero_add,Nat.cast_mul] at hd
  simpa [offset, sub_sub_sub_cancel_right] using hd

theorem offset_path (h : Compatible R c g b) {k : ℕ} (hk : k*g ∈ R)
    (hp : 0 < k*g) (i : ℕ) :
    path b g (i+k) - path b g i = step c (k*g) (i*g : ℤ) + offset b g c k := by
  induction i with
  | zero => simp [path, offset]
  | succ i ih =>
    have hd := h.2 _ hk hp (i*g : ℤ)
    rw [Nat.cast_mul] at hd
    rw [Nat.succ_add, path, path, Nat.cast_succ, Nat.cast_add, add_mul,
        add_mul, one_mul]
    omega

theorem path_bounds (h : Compatible R c g b) (hc : Proper R c) {k : ℕ}
    (hk : k*g ∈ R) (hp : 0 < k*g) (l : ℕ) :
    (l : ℝ) * (1 + offset b g c k) ≤ (path b g (l*k) : ℝ) ∧
    (path b g (l*k) : ℝ) ≤ (l : ℝ) * ((q : ℝ) - 1 + offset b g c k) := by
  induction l with
  | zero => simp [path]
  | succ l ih =>
    rw [Nat.succ_mul, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    have h₁ : (1 : ℝ) ≤ (step c (k*g) ((l*k : ℕ)*g : ℤ) : ℝ) := by
      exact_mod_cast (step_range hc hk hp (((l*k : ℕ) : ℤ)*g)).1
    have h₂ : (step c (k*g) ((l*k : ℕ)*g : ℤ) : ℝ) ≤ (q : ℝ) - 1 := by
      exact_mod_cast (step_range hc hk hp (((l*k : ℕ) : ℤ)*g)).2
    have h₃ := congrArg (Int.cast (R := ℝ)) (offset_path h hk hp (l*k))
    rw [Int.cast_add, Int.cast_sub] at h₃
    constructor <;> linarith

/-- Compare paths of lengths kl and lk. There is a common slope even
when the set of steps is infinite. -/
theorem slope_exists (h : Compatible R c g b) (hc : Proper R c)
    (hne : ∃ k : ℕ, k*g ∈ R ∧ 0 < k*g) :
    ∃ v : ℝ, ∀ k : ℕ, k*g ∈ R → 0 < k*g →
      1 ≤ (k : ℝ) * v - offset b g c k ∧
        (k : ℝ) * v - offset b g c k ≤ (q : ℝ) - 1 := by
  let S := {x : ℝ | ∃ k : ℕ, k*g ∈ R ∧ 0 < k*g ∧
    x = (1 + offset b g c k) / (k : ℝ)}
  have hb (l : ℕ) (hl : l*g ∈ R) (hp : 0 < l*g) :
      ((q : ℝ) - 1 + offset b g c l) / (l : ℝ) ∈ upperBounds S := by
    rintro _ ⟨k,hk,hk0,rfl⟩
    have hk' := show 0 < k from Nat.pos_of_ne_zero (by intro he; simp [he] at hk0)
    have hl' := show 0 < l from Nat.pos_of_ne_zero (by intro he; simp [he] at hp)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [mul_comm, mul_comm _ (k : ℝ)]
    exact (path_bounds h hc hk hk0 l).1.trans (by
      rw [Nat.mul_comm l k]
      exact (path_bounds h hc hl hp k).2)
  obtain ⟨l,hl,hl0⟩ := hne
  have hS : S.Nonempty := ⟨_,l,hl,hl0,rfl⟩
  refine ⟨sSup S, fun k hk hk0 => ?_⟩
  have hk' := show 0 < k from Nat.pos_of_ne_zero (by intro he; simp [he] at hk0)
  have lo := le_csSup (s := S) ⟨_,hb _ hl hl0⟩ (show (1 + (offset b g c k : ℝ)) / k ∈ S from ⟨k,hk,hk0,rfl⟩)
  have hi := csSup_le hS (hb k hk hk0)
  rw [div_le_iff₀ (by positivity)] at lo
  rw [le_div_iff₀ (by positivity)] at hi
  constructor <;> linarith

end Katznelson.Increments
end

/-! ## Katznelson.Character -/

/-! The single-character bound for proper two- and three-colorings. -/
section
namespace Katznelson
open Increments

lemma torus_norm_lower {x a : ℝ} (hlo : a ≤ x) (hhi : x ≤ 1-a) :
    a ≤ ‖(x : Torus)‖ := by
  rw [AddCircle.norm_eq]
  generalize round ((1 : ℝ)⁻¹ * x) = z
  rcases le_or_gt z 0 with hz | hz
  · have hz' : (z : ℝ) ≤ 0 := by exact_mod_cast hz
    linarith [le_abs_self (x - (z : ℝ) * 1)]
  · have hz' : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    linarith [neg_le_abs (x - (z : ℝ) * 1)]

lemma torus_sub_integer (x : ℝ) (d : ℤ) :
    ((x - d : ℝ) : Torus) = (x : Torus) := by
  have hd : ((d : ℝ) : Torus) = 0 :=
    (AddCircle.coe_eq_zero_iff _).2 ⟨d, by simp⟩
  rw [AddCircle.coe_sub, hd, sub_zero]

theorem proper_character {R : Set ℕ} {q : ℕ} (hq : 0 < q) (hs : q ≤ 3)
    {c : ℤ → Fin q} (h : Proper R c) :
    ∃ α : Torus, ∀ n ∈ R, 0 < n → 1 / (q : ℝ) ≤ ‖n • α‖ := by
  by_cases hn : ∃ r ∈ R, 0 < r
  case neg => exact ⟨0, fun r hr hp => False.elim (hn ⟨r,hr,hp⟩)⟩
  obtain ⟨g,hg,⟨b,hb⟩,hd⟩ := common_generator hs h hn
  have hk : ∀ n ∈ R, 0 < n → ∃ k, n = k*g := by
    intro n hr hp
    obtain ⟨k,rfl⟩ := hd n hr hp
    exact ⟨k,Nat.mul_comm _ _⟩
  obtain ⟨v,hv⟩ := slope_exists hb h (by
    obtain ⟨r,hr,hp⟩ := hn
    obtain ⟨k,rfl⟩ := hk r hr hp
    exact ⟨k,hr,hp⟩)
  refine ⟨↑(v/g/q : ℝ), ?_⟩
  intro n hr hp
  obtain ⟨k,rfl⟩ := hk n hr hp
  obtain ⟨lo,hi⟩ := hv k hr hp
  obtain ⟨d,hd'⟩ := offset_dvd hb k
  have hc : (offset b g c k : ℝ) = (q : ℝ)*d := by exact_mod_cast hd'
  have hv' : ((k*g : ℕ) : ℝ) * (v/g/q) - (d : ℝ) =
      ((k : ℝ)*v - offset b g c k) / q := by
    rw [Nat.cast_mul, hc]
    field_simp
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, ← torus_sub_integer _ d, hv']
  apply torus_norm_lower
  · exact div_le_div_of_nonneg_right lo (by positivity)
  rw [div_le_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
  linarith

/-- Proposition 1.1, with *all* signed shifts, including zero. -/
theorem three_colors (c : ℤ → Fin 3) :
    ∃ α : Torus, ∀ s : ℤ, ‖s • α‖ < (1 : ℝ) / 3 →
      ∃ x : ℤ, c (x+s) = c x := by
  let R := {n : ℕ | ∀ x : ℤ, c (x+n) ≠ c x}
  have h : Proper R c := fun _ hn _ => hn
  obtain ⟨α,ha⟩ := proper_character (by decide) le_rfl h
  refine ⟨α, ?_⟩
  have hpos (n : ℕ) (hn : ‖n • α‖ < 1/3) : ∃ x : ℤ, c (x+n) = c x := by
    rcases Nat.eq_zero_or_pos n with h0|h0
    · exact ⟨0,by simp [h0]⟩
    by_contra! hne
    have ht := ha n hne h0
    norm_num at ht
    exact hn.not_ge ht
  intro s hs
  by_cases hp : 0 ≤ s
  · lift s to ℕ using hp
    rw [natCast_zsmul] at hs
    exact hpos _ hs
  have he : ((-s).toNat : ℤ) = -s := by omega
  obtain ⟨x,hx⟩ := hpos (-s).toNat (by
    rw [← natCast_zsmul, he, neg_smul, norm_neg]
    exact hs)
  refine ⟨x-s, ?_⟩
  rw [sub_add_cancel]
  rw [he, ← sub_eq_add_neg] at hx
  exact hx.symm

theorem tests_not_colorable {R : Set ℕ} {q d : ℕ} {ε : ℝ}
    (ht : Tests R d ε) (hd : 0 < d) (hq : 0 < q) (hs : q ≤ 3)
    (he : ε ≤ 1/(q:ℝ)) : ¬ Colorable R q := by
  rintro ⟨c,h⟩
  obtain ⟨α,ha⟩ := proper_character hq hs h
  obtain ⟨n,hn,hp,hh⟩ := ht (fun _ => α)
  exact (hh ⟨0,hd⟩).not_ge (he.trans (ha n hn hp))

end Katznelson
end

/-! ## Katznelson.Dynamics -/

/-! Compact metrizable systems and the finite-open-cover obstruction. -/
section
noncomputable section
namespace Katznelson
open Set

/-- A system is given by all its integer powers. The inverse power is part of
the data, and the group law forces it to be the genuine inverse. -/
structure System (X : Type) [TopologicalSpace X] where
  run : ℤ → X → X
  zero : ∀ x, run 0 x = x
  add : ∀ i j x, run (i + j) x = run i (run j x)
  cont : ∀ i, Continuous (run i)

namespace System
variable {X : Type} [TopologicalSpace X] (T : System X)

instance : CoeFun (System X) (fun _ => ℤ → X → X) := ⟨run⟩

@[simp] theorem cancel (i : ℤ) (x : X) : T (-i) (T i x) = x := by
  rw [← T.add, neg_add_cancel, T.zero]

@[simp] theorem cancel' (i : ℤ) (x : X) : T i (T (-i) x) = x := by
  rw [← T.add, add_neg_cancel, T.zero]

theorem commute (i j : ℤ) (x : X) : T i (T j x) = T j (T i x) := by
  rw [← T.add, add_comm, T.add]

def homeo (i : ℤ) : X ≃ₜ X where
  toFun := T i
  invFun := T (-i)
  left_inv := T.cancel i
  right_inv := T.cancel' i
  continuous_toFun := T.cont i
  continuous_invFun := T.cont (-i)

def Minimal : Prop :=
  ∀ x : X, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ i, T i x ∈ U

def Invariant (A : Set X) : Prop :=
  ∀ i : ℤ, MapsTo (T i) A A

def Restricted (A : Set X) (ha : T.Invariant A) : System A where
  run i x := ⟨T i x,ha i x.property⟩
  zero x := Subtype.ext (T.zero x)
  add i j x := Subtype.ext (T.add i j x)
  cont i := ((T.cont i).comp continuous_subtype_val).subtype_mk _

end System
end Katznelson
end
end

/-! ## Katznelson.Primes -/

/-! Enough primes of polynomial size. Keeping a polynomial bound is
important when counting possible table tests. -/
section
namespace Katznelson.FiniteRotation
open Finset Nat

def primesTo (n : ℕ) := (range (2*n+1)).filter Nat.Prime

theorem binomial_prime_bound (n : ℕ) (hn : 4 ≤ n) :
    4^n < (2*n)^((primesTo n).card+1) := by
  have he : (∏ p ∈ primesTo n, p ^ n.centralBinom.factorization p) = n.centralBinom := by
    rw [primesTo,prod_filter]
    apply Eq.trans _ (Nat.prod_pow_factorization_centralBinom n)
    apply prod_congr rfl
    intro p _
    split
    · rfl
    · rename_i hp
      rw [factorization_eq_zero_of_not_prime _ hp,pow_zero]
  have hu : n.centralBinom ≤ (2*n)^(primesTo n).card := by
    rw [← he,← prod_const]
    exact prod_le_prod fun i _ => Nat.pow_factorization_choose_le (by omega)
  rw [_root_.pow_succ']
  have := Nat.four_pow_lt_mul_centralBinom n hn
  nlinarith [Nat.mul_le_mul_left n hu]

theorem poly_bound {M : ℕ} (hM : 6 ≤ M) :
    2*M^2+1 < (primesTo (M^5)).card := by
  have h : 4 ≤ M^5 := by
    exact le_trans (by norm_num : 4 ≤ 6^5) (Nat.pow_le_pow_left hM _)
  have hx := binomial_prime_bound (M^5) h
  have hp : 2*M^5 ≤ 2^(1+M*5) := by
    rw [pow_add,pow_one,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  by_contra! he
  have hb : (1+M*5)*((primesTo (M^5)).card+1) ≤ 2*M^5 := by
    calc
      _ ≤ (6*M)*(4*M^2) := by gcongr <;> nlinarith
      _ = 24*M^3 := by ring
      _ ≤ (2*M^2)*M^3 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  apply hx.not_ge
  calc
    _ ≤ (2^(1+M*5))^((primesTo (M^5)).card+1) := Nat.pow_le_pow_left hp _
    _ ≤ 2^(2*M^5) := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hb
    _ = _ := by rw [pow_mul]; rfl

theorem fresh_primes {M : ℕ} (hM : 6 ≤ M) {ι : Type} [Fintype ι]
    (hc : Fintype.card ι ≤ M^2) :
    ∃ p : ι → ℕ, Function.Injective p ∧ ∀ i, (p i).Prime ∧ M^2 < p i ∧ p i ≤ M^6 := by
  let S := primesTo (M^5)
  let U := S \ range (M^2+1)
  have hu : S ⊆ U ∪ range (M^2+1) := by
    intro p hp
    by_cases h : p ∈ range (M^2+1)
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
  have hs := (card_le_card hu).trans (card_union_le _ _)
  rw [card_range] at hs
  have hb : 2*M^2+1 < S.card := poly_bound hM
  have he : Fintype.card ι ≤ Fintype.card U := by rw [Fintype.card_coe]; omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,fun i => ?_⟩
  obtain ⟨hp,hn⟩ := mem_sdiff.mp (e i).property
  obtain ⟨ha,hpr⟩ := mem_filter.mp hp
  rw [mem_range] at ha hn
  refine ⟨hpr,le_of_not_gt hn,?_⟩
  apply le_trans (Nat.le_of_lt_succ ha)
  rw [show M^6 = M*M^5 by ring]
  exact Nat.mul_le_mul_right _ (by omega)

end Katznelson.FiniteRotation
end

/-! ## Katznelson.Characters -/

/-! The integer characters and finite orthogonality, for Section 3. -/
section
noncomputable section
namespace Katznelson
open scoped ComplexConjugate
open Finset

def ch (n : ℤ) (x : Torus) : ℂ := (n • x).toCircle

@[simp] theorem ch_0 (x : Torus) : ch 0 x = 1 := by simp [ch]
@[simp] theorem ch_zero (n : ℤ) : ch n 0 = 1 := by simp [ch]
@[simp] theorem ch_norm (n : ℤ) (x : Torus) : ‖ch n x‖ = 1 := by simp [ch]

theorem ch_cont (n : ℤ) : Continuous (ch n) :=
  (AddCircle.continuous_toCircle.comp (continuous_zsmul n)).subtype_val

theorem ch_add (m n : ℤ) (x : Torus) : ch (m+n) x = ch m x * ch n x := by
  simp only [ch, add_smul, AddCircle.toCircle_add,Circle.coe_mul]

theorem ch_add' (n : ℤ) (x y : Torus) : ch n (x+y) = ch n x * ch n y := by
  simp only [ch,smul_add,AddCircle.toCircle_add,Circle.coe_mul]

theorem ch_neg (n : ℤ) (x : Torus) : ch (-n) x = conj (ch n x) := by
  rw [ch,neg_smul, AddCircle.toCircle_neg,Circle.coe_inv_eq_conj]; rfl

theorem ch_neg' (n : ℤ) (x : Torus) : ch n (-x) = conj (ch n x) := by
  rw [ch,smul_neg, AddCircle.toCircle_neg,Circle.coe_inv_eq_conj]; rfl

theorem ch_one_ne {x : Torus} (hx : x ≠ 0) : ch 1 x ≠ 1 := by
  intro he
  apply hx
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  simpa only [ch,one_smul,AddCircle.toCircle_zero,Circle.coe_one] using he

theorem ch_nat (n : ℕ) (x : Torus) : ch n x = ch 1 x ^ n := by
  simp only [ch,one_smul,natCast_zsmul,AddCircle.toCircle_nsmul,Circle.coe_pow]

def root (q : ℕ) : Torus := ((1/(q:ℝ) : ℝ) : Torus)

theorem root_order {q : ℕ} (hq : 0 < q) : q • root q = 0 := by
  rw [root,← AddCircle.coe_nsmul,nsmul_eq_mul, mul_one_div,div_self (by positivity)]
  exact AddCircle.coe_period _

theorem root_nonzero {q : ℕ} {n : ℤ} (hn : n ≠ 0) (h : n.natAbs < q) :
    n • root q ≠ 0 := by
  have hq : 0 < q := by omega
  intro he
  rw [root,← AddCircle.coe_zsmul,zsmul_eq_mul,mul_one_div] at he
  obtain ⟨z,hz⟩ := (AddCircle.coe_eq_zero_iff _).mp he
  rw [zsmul_eq_mul,mul_one,eq_div_iff (by positivity)] at hz
  have he' : z*(q:ℤ) = n := by exact_mod_cast hz
  rcases lt_trichotomy z 0 with h'|h'|h'
  · have hl : z * (q:ℤ) ≤ -1 * (q:ℤ) := by gcongr; omega
    omega
  · rw [h',zero_mul] at he'
    exact hn he'.symm
  · have hl : 1 * (q:ℤ) ≤ z * (q:ℤ) := by gcongr; omega
    omega

theorem finite_orthogonal {q : ℕ} {n : ℤ} (h : n.natAbs < q) (hn : n ≠ 0) :
    ∑ k ∈ range q, ch n (k • root q) = 0 := by
  have e (k : ℕ) : ch n (k • root q) = ch 1 (n • root q) ^ k := by
    rw [← ch_nat,ch,ch,natCast_zsmul,smul_comm]
  have he := e q
  rw [root_order (by omega),ch_zero] at he
  simp_rw [e]
  rw [geom_sum_eq (ch_one_ne (root_nonzero hn h)),← he,sub_self,zero_div]

end Katznelson
end
end

/-! ## Katznelson.Quats -/

/-! Unit quaternions, written in left complex coordinates. -/
section
noncomputable section
namespace Katznelson
open scoped Quaternion

abbrev Spin := Metric.sphere (0 : ℍ) 1

def joinQ (a b : ℂ) : ℍ := ⟨a.re,a.im,b.re,b.im⟩

def J : ℍ := ⟨0,0,1,0⟩

theorem joinQ_sum (a b : ℂ) : joinQ a b = (a : ℍ) + (b : ℍ)*J := by
  ext <;> simp [joinQ,J]

theorem joinQ_mul (c a b : ℂ) :
    joinQ (c*a) (c*b) = (c:ℍ) * joinQ a b := by
  rw [joinQ_sum,joinQ_sum,Quaternion.coeComplex_mul,Quaternion.coeComplex_mul,
    mul_add,mul_assoc]

theorem joinQ_norm (a b : ℂ) : ‖joinQ a b‖^2 = ‖a‖^2 + ‖b‖^2 := by
  rw [sq,← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def']
  simp only [joinQ,Complex.sq_norm, Complex.normSq_apply]
  ring

theorem joinQ_norm_one (a b : ℂ) (h : ‖a‖^2+‖b‖^2 = 1) : joinQ a b ∈ Spin := by
  rw [Metric.mem_sphere,dist_zero_right]
  nlinarith [joinQ_norm a b,norm_nonneg (joinQ a b)]

theorem complex_cont : Continuous (fun a : ℂ => (a:ℍ)) :=
  Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional

theorem joinQ_cont {X : Type} [TopologicalSpace X] {a b : X → ℂ}
    (ha : Continuous a) (hb : Continuous b) : Continuous (fun x => joinQ (a x) (b x)) := by
  simp_rw [joinQ_sum]
  exact (complex_cont.comp ha).add ((complex_cont.comp hb).mul continuous_const)

namespace Spin

theorem norm (q : Spin) : ‖q.val‖ = 1 := by simp

def z (q : Spin) : ℂ := ⟨q.val.re,q.val.imI⟩
def w (q : Spin) : ℂ := ⟨q.val.imJ,q.val.imK⟩
@[simp] theorem join_zw (q : Spin) : joinQ (z q) (w q) = q.val := rfl
theorem unit (q : Spin) : ‖z q‖^2 + ‖w q‖^2 = 1 := by
  rw [← joinQ_norm,join_zw,norm,one_pow]

theorem z_cont : Continuous z := by
  have h : z = fun q : Spin => (q.val.re:ℂ) + q.val.imI * Complex.I :=
    funext fun q => (Complex.re_add_im (z q)).symm
  rw [h]
  exact (Complex.continuous_ofReal.comp (Quaternion.continuous_re.comp continuous_subtype_val)).add
    ((Complex.continuous_ofReal.comp (Quaternion.continuous_imI.comp
      continuous_subtype_val)).mul continuous_const)

theorem w_cont : Continuous w := by
  have h : w = fun q : Spin => (q.val.imJ:ℂ) + q.val.imK * Complex.I :=
    funext fun q => (Complex.re_add_im (w q)).symm
  rw [h]
  exact (Complex.continuous_ofReal.comp (Quaternion.continuous_imJ.comp continuous_subtype_val)).add
    ((Complex.continuous_ofReal.comp (Quaternion.continuous_imK.comp
      continuous_subtype_val)).mul continuous_const)

def rot (a : Torus) : Spin := ⟨(a.toCircle.val : ℍ),by
  have he : (a.toCircle.val : ℍ) = joinQ (ch 1 a) 0 := by simp [ch,joinQ_sum]
  rw [he]
  exact joinQ_norm_one _ _ (by simp)⟩

theorem rot_cont : Continuous rot :=
  (complex_cont.comp AddCircle.continuous_toCircle.subtype_val).subtype_mk _

@[simp] theorem rot_zero : rot 0 = 1 := by
  apply Subtype.ext
  simp [rot]

theorem rot_add (a b : Torus) : rot (a+b) = rot a * rot b := by
  apply Subtype.ext
  simp [rot, AddCircle.toCircle_add,Quaternion.coeComplex_mul]

theorem rot_join (a : Torus) (q : Spin) :
    (rot a * q).val = joinQ (ch 1 a * z q) (ch 1 a * w q) := by
  rw [joinQ_mul,join_zw,Metric.unitSphere.coe_mul]
  simp [rot,ch]

theorem z_rot (a : Torus) (q : Spin) : z (rot a * q) = ch 1 a * z q := by
  unfold z
  rw [rot_join]
  rfl

theorem w_rot (a : Torus) (q : Spin) : w (rot a * q) = ch 1 a * w q := by
  unfold w
  rw [rot_join]
  rfl

end Spin
end Katznelson
end
end

/-! ## Katznelson.Ink -/

/-! Bounded entries made of four independent bits. A unit phase
always admits a bit with real contribution at least 1/2. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

abbrev Dir := Bool × Bool
def direction (b : Dir) : ℂ :=
  (if b.1 then -1 else 1) * (if b.2 then Complex.I else 1)

theorem direction_norm (b : Dir) : ‖direction b‖ = 1 := by
  unfold direction
  split_ifs <;> simp

theorem favorable (z : ℂ) (h : ‖z‖ = 1) :
    ∃ b : Dir, 1/2 ≤ (z * direction b).re := by
  by_contra! hn
  have hr := congrArg (fun x : ℝ => x^2) h
  simp only [Complex.sq_norm,Complex.normSq_apply,one_pow] at hr
  have h₁ := hn (true,true)
  have h₂ := hn (true,false)
  have h₃ := hn (false,true)
  have h₄ := hn (false,false)
  simp [direction] at h₁ h₂ h₃ h₄
  nlinarith

variable {Λ ρ : Type}
abbrev Ink (Λ : Type) := Λ × Dir → Bool

def entry (z : Ink Λ) (l : Λ) :=
  ∑ b : Dir, if z (l,b) then direction b else 0

theorem entry_bound (z : Ink Λ) (l : Λ) : ‖entry z l‖ ≤ 4 := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g := fun _ => (1:ℝ)) (fun b _ => ?_)).trans
  · norm_num [Dir]
  split <;> simp [direction_norm]

def probe [Fintype ρ] (z : Ink Λ) (key : ρ → Λ) (c : ρ → ℂ) :=
  ∑ i, c i * entry z (key i)

theorem probe_re [Fintype ρ] (z : Ink Λ) (key : ρ → Λ) (c : ρ → ℂ) :
    (probe z key c).re =
      ∑ u : ρ × Dir, if z (key u.1,u.2) then (c u.1 * direction u.2).re else 0 := by
  simp only [probe,entry,Fintype.sum_prod_type,mul_sum,Complex.re_sum,mul_ite,mul_zero,
    apply_ite Complex.re,Complex.zero_re]

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Resample -/

/-! Finite resampling by an injection. An experiment picks a set of
variables and replaces their values while keeping the old ones. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

variable {Λ ι : Type} (e : ι ↪ Λ)

open Classical in
def put (z : Λ → Bool) (s : Finset ι) (l : Λ) : Bool :=
  decide (if l ∈ Set.range e then ∃ i ∈ s, e i = l else z l = true)

def readBits [Fintype ι] (z : Λ → Bool) := univ.filter fun i => z (e i) = true

theorem put_in (z : Λ → Bool) (s : Finset ι) (i : ι) :
    put e z s (e i) = true ↔ i ∈ s := by
  classical
  simp [put,e.injective.eq_iff]

theorem put_out (z : Λ → Bool) (s : Finset ι) (l : Λ) (h : l ∉ Set.range e) :
    put e z s l = z l := by
  simp [put,h]

variable [Fintype ι]

theorem restore (z : Λ → Bool) (s : Finset ι) :
    put e (put e z s) (readBits e z) = z := by
  funext l
  by_cases h : l ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    apply Bool.eq_iff_iff.mpr
    simp [put_in,readBits]
  rw [put_out _ _ _ _ h,put_out _ _ _ _ h]

theorem recover (z : Λ → Bool) (s : Finset ι) :
    readBits e (put e z s) = s := by
  ext i
  simp [readBits,put_in]

def exchange (q : (Λ → Bool) × Finset ι) := (put e q.1 q.2,readBits e q.1)

theorem exchange_inj : Function.Injective (exchange e) := by
  apply Function.Involutive.injective
  intro q
  simp only [exchange,restore,recover]

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Central -/

/-! A polynomial saving in the middle layer of the cube. -/
section
namespace Katznelson.FiniteRotation
open Finset

theorem middle_even (n : ℕ) : (n+1) * n.centralBinom ^ 2 ≤ (4^n)^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (show 0 < n+1 by omega) 2)
    calc
      _ = (n+2) * ((n+1) * (n+1).centralBinom)^2 := by ring
      _ = ((n+2) * (2 * (2*n+1))^2) * n.centralBinom^2 := by
        rw [Nat.succ_mul_centralBinom_succ]
        ring
      _ ≤ ((n+1)^2 * 16 * (n+1)) * n.centralBinom^2 := by
        apply Nat.mul_le_mul_right
        nlinarith
      _ = (n+1)^2 * 16 * ((n+1) * n.centralBinom^2) := by ring
      _ ≤ (n+1)^2 * 16 * (4^n)^2 := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ (4:ℕ)]; ring

theorem middle_odd (n : ℕ) : (2*n+1).choose n ≤ 2 * n.centralBinom := by
  cases n with
  | zero => decide
  | succ n =>
    rw [Nat.choose_succ_succ]
    exact (add_le_add (Nat.choose_le_centralBinom _ _) (Nat.choose_le_centralBinom _ _)).trans
      (two_mul _).symm.le

theorem middle (k : ℕ) :
    (k/2 + 1) * k.choose (k/2) ^ 2 ≤ (2^k)^2 := by
  obtain ⟨n,rfl|rfl⟩ : ∃ n, k = 2*n ∨ k = 2*n+1 := ⟨k/2,by omega⟩
  · rw [show 2*n/2=n by omega,← Nat.centralBinom_eq_two_mul_choose,
      pow_mul (2:ℕ)]
    exact middle_even n
  rw [show (2*n+1)/2=n by omega,pow_succ (2:ℕ),pow_mul (2:ℕ)]
  calc
    _ ≤ (n+1) * (2 * n.centralBinom)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (middle_odd n) _)
    _ = ((n+1)*n.centralBinom^2)*4 := by ring
    _ ≤ (4^n)^2*4 := Nat.mul_le_mul_right _ (middle_even n)
    _ = _ := by rw [mul_pow]; rfl

end Katznelson.FiniteRotation
end

/-! ## Katznelson.Band -/

/-! A Sperner bound for inverse images of short intervals. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset
variable {ι : Type} [Fintype ι]

def Rises (g : Finset ι → ℝ) : Prop := ∀ S T, S ⊂ T → g S + 1/2 ≤ g T

def band (R : ℕ) (x : ℝ) := ⌊2 * (x + R)⌋₊

theorem band_lt {R : ℕ} {x : ℝ} (h : |x| ≤ R) : band R x < 4 * R + 1 := by
  have ht : 2*(x+R) < (↑(4*R+1:ℕ):ℝ) := by push_cast; linarith [(abs_le.mp h).2]
  exact (Nat.floor_lt (by linarith [(abs_le.mp h).1])).mpr ht

theorem band_ne {R : ℕ} {x y : ℝ} (h : |x| ≤ R) (hh : x+1/2 ≤ y) :
    band R x ≠ band R y := by
  have h₁ : (band R x:ℝ) ≤ 2*(x+R) :=
    Nat.floor_le (by linarith [(abs_le.mp h).1])
  have h₂ : 2*(y+R) < (band R y:ℝ)+1 := Nat.lt_floor_add_one _
  intro he
  rw [he] at h₁
  linarith

theorem rise_count {g : Finset ι → ℝ} (h : Rises g) (R : ℕ)
    (A : Finset (Finset ι)) (ha : ∀ S ∈ A, |g S| ≤ R) :
    A.card ≤ (4*R+1)*(Fintype.card ι).choose (Fintype.card ι / 2) := by
  classical
  let B (r : ℕ) := A.filter fun S => band R (g S) = r
  have hs (r) : IsAntichain (· ⊆ ·) (B r : Set (Finset ι)) := by
    intro S hS T hT hne hst
    obtain ⟨hs,he⟩ := mem_filter.mp hS
    exact band_ne (ha S hs) (h S T (Finset.ssubset_iff_subset_ne.mpr ⟨hst,hne⟩))
      (he.trans (mem_filter.mp hT).2.symm)
  have hu : A ⊆ (range (4*R+1)).biUnion B := fun S hS =>
    mem_biUnion.mpr ⟨_,mem_range.mpr (band_lt (ha S hS)),mem_filter.mpr ⟨hS,rfl⟩⟩
  apply (card_le_card hu).trans
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s := range (4*R+1)) (fun i _ => (hs i).sperner)

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Fibre -/

/-! A conditional small-ball estimate by finite double counting. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

variable {Λ ι : Type} [Fintype ι]

theorem resample_bound (e : ι ↪ Λ) (f : (Λ → Bool) → ℝ) (R : ℕ)
    (hf : ∀ z, Rises (fun s => f (put e z s)))
    (A B : Finset (Λ → Bool)) (ha : ∀ z ∈ A, |f z| ≤ R)
    (hb : ∀ z ∈ A, ∀ s : Finset ι, put e z s ∈ B) :
    A.card * 2^Fintype.card ι ≤
      B.card * ((4*R+1) * (Fintype.card ι).choose (Fintype.card ι/2)) := by
  classical
  let C (z : Λ → Bool) := univ.filter (fun s : Finset ι => |f (put e z s)| ≤ R)
  have hc (z) : (C z).card ≤ (4*R+1) * (Fintype.card ι).choose (Fintype.card ι/2) :=
    rise_count (hf z) R (C z) (fun s h => (mem_filter.mp h).2)
  let D := B.biUnion fun z => (C z).image fun s => (z,s)
  have hu : (A ×ˢ (univ : Finset (Finset ι))).card ≤ D.card := by
    refine card_le_card_of_injOn (exchange e) ?_ (exchange_inj _).injOn
    rintro ⟨z,s⟩ h
    have hz := (mem_product.mp h).1
    refine mem_biUnion.mpr ⟨put e z s,hb z hz s,mem_image.mpr ⟨readBits e z,?_,rfl⟩⟩
    exact mem_filter.mpr ⟨mem_univ _,by rw [restore]; exact ha z hz⟩
  rw [card_product,card_univ,Fintype.card_finset] at hu
  apply hu.trans
  unfold D
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun z (_ : z ∈ B) => card_image_le.trans (hc z))).trans
  simp

theorem resample_save {N R B A k : ℕ} (hn : (4*R+1)^2 * N ≤ k/2+1)
    (ha : A * 2^k ≤ B * ((4*R+1)*k.choose (k/2))) :
    A^2 * N ≤ B^2 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2^k)^2 by positivity)
  calc
    _ = (A*2^k)^2*N := by ring
    _ ≤ (B*((4*R+1)*k.choose (k/2)))^2*N :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha _)
    _ = B^2*((4*R+1)^2*N*k.choose (k/2)^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hn).trans (middle k))

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Jury -/

/-! A small-ball bound for a list of simultaneous tests, using the
same untouched rows in each test but different independent entries. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset Classical

variable {Λ ι τ : Type} [Fintype Λ] [DecidableEq Λ] [Fintype ι] {R N : ℕ}

def passesList (g : τ → (Λ → Bool) → ℝ) (R : ℕ) (S : Finset τ) :=
  univ.filter fun z => ∀ t ∈ S, |g t z| ≤ R

theorem mem_passes {g : τ → (Λ → Bool) → ℝ} {S : Finset τ} {z : Λ → Bool} :
    z ∈ passesList g R S ↔ ∀ t ∈ S, |g t z| ≤ R := by
  simp [passesList]

theorem list_bound (g : τ → (Λ → Bool) → ℝ) (e : τ → ι ↪ Λ)
    (hsize : (4*R+1)^2 * N ≤ Fintype.card ι / 2 + 1)
    (hup : ∀ t z, Rises (fun s => g t (put (e t) z s)))
    (hfree : ∀ t u, t ≠ u → ∀ z s, g u (put (e t) z s) = g u z)
    (S : Finset τ) :
    (passesList g R S).card ^ 2 * N^S.card ≤ (Fintype.card (Λ → Bool))^2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [passesList]
  | @insert t S ht ih =>
    have he := resample_bound (e t) (g t) R (hup t)
      (passesList g R (insert t S)) (passesList g R S)
      (fun z hz => (mem_filter.mp hz).2 t (mem_insert_self _ _)) (by
        intro z hz s
        refine mem_filter.mpr ⟨mem_univ _,fun u hu => ?_⟩
        rw [hfree t u (by rintro rfl; exact ht hu)]
        exact (mem_filter.mp hz).2 u (mem_insert_of_mem hu))
    have hu := resample_save hsize he
    rw [card_insert_of_notMem ht,pow_succ' N,← mul_assoc]
    exact (Nat.mul_le_mul_right _ hu).trans ih

theorem test_saving [Fintype τ] (g : τ → (Λ → Bool) → ℝ) (e : τ → ι ↪ Λ)
    (hsize : (4*R+1)^2 * N ≤ Fintype.card ι / 2 + 1)
    (hup : ∀ t z, Rises (fun s => g t (put (e t) z s)))
    (hfree : ∀ t u, t ≠ u → ∀ z s, g u (put (e t) z s) = g u z)
    (A : Finset (Λ → Bool)) (ha : ∀ z ∈ A, ∀ t, |g t z| ≤ R) :
    A.card ^ 2 * N^Fintype.card τ ≤ (Fintype.card (Λ → Bool))^2 := by
  classical
  have hb : A ⊆ passesList g R univ :=
    fun z hz => mem_passes.mpr (fun t _ => ha z hz t)
  have hu := list_bound g e hsize hup hfree univ
  rw [card_univ] at hu
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (card_le_card hb) 2)).trans hu

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Coins -/

/-! A monotone set of independent switches in a finite linear statistic. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset
variable {Λ ι α : Type} [Fintype α]

def coins (key : α → Λ) (cost : α → ℝ) (z : Λ → Bool) :=
  ∑ a, if z (key a) then cost a else 0

theorem coins_rise (key : α → Λ) (cost : α → ℝ) (e : ι ↪ Λ)
    (hit : ∀ i, ∃ a, key a = e i)
    (pos : ∀ a i, key a = e i → 1/2 ≤ cost a) (z : Λ → Bool) :
    Rises (fun S => coins key cost (put e z S)) := by
  classical
  intro S T h
  obtain ⟨j,hj,hj'⟩ := exists_of_ssubset h
  obtain ⟨b,hb⟩ := hit j
  change coins _ _ _ + _ ≤ coins _ _ _
  rw [← le_sub_iff_add_le',coins,coins,← sum_sub_distrib]
  apply le_trans _ (single_le_sum _ (mem_univ b))
  · simp only [hb,put_in,hj,hj',↓reduceIte,sub_zero]
    exact pos _ _ hb
  intro a _
  by_cases he : key a ∈ Set.range e
  · obtain ⟨i,hi⟩ := he
    have hc := pos a i hi.symm
    rw [← hi]
    by_cases hs : i ∈ S
    · simp [put_in,hs,h.subset hs]
    by_cases ht : i ∈ T
    · simp [put_in,ht,hs]; linarith
    simp [put_in,ht,hs]
  rw [put_out _ _ _ _ he,put_out _ _ _ _ he,sub_self]

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Fresh -/

/-! Simultaneous probes need no independence assumptions on the
touched rows. Only selected keys are required to be fresh. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset Classical

variable {Λ τ ρ : Type} [Fintype ρ] (key : τ → ρ → Λ) (c : τ → ρ → ℂ)
    (D : Finset ρ)

def Fresh : Prop :=
  ∀ t u i j, i ∈ D → key t i = key u j → t = u ∧ i = j

theorem probe_saving [Fintype τ] [Fintype Λ] {N R : ℕ}
    (hn : (4*R+1)^2 * N ≤ D.card / 2 + 1)
    (hfr : Fresh key D) (hc : ∀ t i, ‖c t i‖ = 1)
    (A : Finset (Ink Λ))
    (ha : ∀ z ∈ A, ∀ t, ‖probe z (key t) (c t)‖ ≤ R) :
    A.card ^ 2 * N^Fintype.card τ ≤ (Fintype.card (Ink Λ))^2 := by
  choose b hb using fun t i => favorable _ (hc t i)
  let e (t : τ) : D ↪ Λ × Dir :=
    ⟨fun i => (key t i.val,b t i.val),fun i j h =>
      Subtype.ext (hfr t t i j i.property (congrArg Prod.fst h)).2⟩
  let g (t : τ) (z : Ink Λ) := (probe z (key t) (c t)).re
  refine test_saving g e (R := R) (by simpa using hn) ?_ ?_ A
    (fun z hz t => (Complex.abs_re_le_norm _).trans (ha z hz t))
  · intro t z
    let κ (u : ρ × Dir) := (key t u.1,u.2)
    let w (u : ρ × Dir) := (c t u.1 * direction u.2).re
    have h (s : Finset D) : g t (put (e t) z s) = coins κ w (put (e t) z s) :=
      probe_re _ _ _
    simp_rw [h]
    refine coins_rise _ _ _ (fun i => ⟨(i.val,b t i.val),rfl⟩) ?_ _
    intro u i hi
    have h₁ : key t i.val = key t u.1 := congrArg Prod.fst hi.symm
    have h₂ : u.2 = b t i.val := congrArg Prod.snd hi
    have he := (hfr _ _ _ _ i.property h₁).2
    unfold w
    rw [h₂,← he]
    exact hb _ _
  intro t u hne z s
  unfold g
  rw [probe_re,probe_re]
  apply sum_congr rfl
  intro i _
  have h : (key u i.1,i.2) ∉ Set.range (e t) := by
    rintro ⟨a,ha'⟩
    exact hne (hfr _ _ _ _ a.property (congrArg Prod.fst ha')).1
  rw [put_out _ _ _ _ h]

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Deform -/

/-! Elementary homotopies with a constraint on the fibers of a map.
The parameter ranges over the whole real line; the endpoints used
are 0 and 1. This convention avoids subtype arithmetic when splicing. -/
section
noncomputable section
namespace Katznelson.Sphere
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def Deform (r : X → X → Prop) (f g : X → Y) : Prop :=
  ∃ H : ℝ → X → Y, Continuous (Function.uncurry H) ∧
    (∀ x, H 0 x = f x) ∧ (∀ x, H 1 x = g x) ∧
    ∀ t x y, r x y → H t x = H t y

namespace Deform
variable {r : X → X → Prop} {f g h : X → Y}

theorem refl (hf : Continuous f) (he : ∀ x y, r x y → f x = f y) : Deform r f f :=
  ⟨fun _ => f,hf.comp continuous_snd,fun _ => rfl,fun _ => rfl,fun _ => he⟩

theorem left (h : Deform r f g) : Continuous f := by
  obtain ⟨H,hc,h₀,_⟩ := h
  rw [← funext h₀]
  exact hc.comp (continuous_const.prodMk continuous_id)

theorem symm (hf : Deform r f g) : Deform r g f := by
  obtain ⟨H,hc,h₀,h₁,he⟩ := hf
  refine ⟨fun t x => H (1-t) x, hc.comp (((continuous_const (y := (1:ℝ))).sub continuous_fst).prodMk
    continuous_snd),?_,?_,fun _ => he _⟩
  · simpa using h₁
  · simpa using h₀

theorem trans (hf : Deform r f g) (hg : Deform r g h) : Deform r f h := by
  obtain ⟨F,hF,h₀,h₁,eF⟩ := hf
  obtain ⟨G,hG,g₀,g₁,eG⟩ := hg
  refine ⟨fun t x => if 2*t ≤ 1 then F (2*t) x else G (2*t-1) x,?_,
    by simpa using h₀,by norm_num; exact g₁,?_⟩
  · have h2 : Continuous (fun x : ℝ × X => 2*x.1) := continuous_const.mul continuous_fst
    exact (hF.comp (h2.prodMk continuous_snd)).if_le
      (hG.comp ((h2.sub continuous_const).prodMk continuous_snd)) h2 continuous_const
      (fun x hx => by
        change F (2*x.1) x.2 = G (2*x.1-1) x.2
        rw [hx,sub_self,h₁,g₀])
  · intro t x y hxy
    simp only [eF _ _ _ hxy,eG _ _ _ hxy]

variable [Group Y] [IsTopologicalGroup Y]

theorem mul {k : X → Y} (hf : Deform r f g) (hh : Deform r h k) :
    Deform r (fun x => f x * h x) (fun x => g x * k x) := by
  obtain ⟨F,hF,h₀,h₁,eF⟩ := hf
  obtain ⟨G,hG,g₀,g₁,eG⟩ := hh
  exact ⟨fun t x => F t x * G t x,hF.mul hG,fun x => by simp only [h₀,g₀],fun x => by simp only [h₁,g₁],
    fun t x y he => by simp only [eF t x y he,eG t x y he]⟩

theorem inv (hf : Deform r f g) :
    Deform r (fun x => (f x)⁻¹) (fun x => (g x)⁻¹) := by
  obtain ⟨F,hF,h₀,h₁,eF⟩ := hf
  exact ⟨fun t x => (F t x)⁻¹,hF.inv,fun x => by simp only [h₀],fun x => by simp only [h₁],
    fun t x y he => by simp only [eF t x y he]⟩

theorem pow (hf : Deform r f g) (n : ℕ) :
    Deform r (fun x => (f x)^n) (fun x => (g x)^n) := by
  obtain ⟨F,hF,h₀,h₁,eF⟩ := hf
  exact ⟨fun t x => (F t x)^n,hF.pow n,fun x => by simp only [h₀],fun x => by simp only [h₁],
    fun t x y he => by simp only [eF t x y he]⟩

end Deform
end Katznelson.Sphere
end
end

/-! ## Katznelson.Pinch -/

/-! Two based maps of the circle homotopic to the identity, with
disjoint regions of activity. The norm performs the pinching. -/
section
noncomputable section
namespace Katznelson.Sphere

def lhs (t : ℝ) (u : Torus) := u + ((t * ‖u‖ : ℝ) : Torus)
def rhs (t : ℝ) (u : Torus) := u - ((t * ‖u‖ : ℝ) : Torus)

@[simp] theorem lhs_zero (u : Torus) : lhs 0 u = u := by simp [lhs]
@[simp] theorem rhs_zero (u : Torus) : rhs 0 u = u := by simp [rhs]

variable {X : Type} [TopologicalSpace X] {t : X → ℝ} {u : X → Torus}
theorem cont_lhs (ht : Continuous t) (hu : Continuous u) :
    Continuous (fun x => lhs (t x) (u x)) :=
  hu.add ((AddCircle.continuous_mk' 1).comp (ht.mul hu.norm))

theorem cont_rhs (ht : Continuous t) (hu : Continuous u) :
    Continuous (fun x => rhs (t x) (u x)) :=
  hu.sub ((AddCircle.continuous_mk' 1).comp (ht.mul hu.norm))

theorem pinch (u : Torus) : lhs 1 u = 0 ∨ rhs 1 u = 0 := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective u
  simp only [lhs,rhs,one_mul,AddCircle.norm_eq,inv_one,mul_one]
  rcases le_total 0 (x-(round x:ℝ)) with h|h
  · exact Or.inr (by rw [abs_of_nonneg h,torus_sub_integer,sub_self])
  · exact Or.inl (by rw [abs_of_nonpos h,AddCircle.coe_neg,torus_sub_integer,add_neg_cancel])

abbrev Params := unitInterval × Torus × Torus

def Seam (x y : Params) : Prop :=
  x.1 = y.1 ∧ (x.1 ≠ 1 → x.2.1 = y.2.1) ∧ (x.1 ≠ 0 → x.2.2 = y.2.2)

end Katznelson.Sphere
end
end

/-! ## Katznelson.Mixed -/

/-! A based two-variable family of loops. Pinching one of its circle
variables converts addition into multiplication up to homotopy. -/
section
noncomputable section
namespace Katznelson.Sphere

variable {G : Type} [Group G] [TopologicalSpace G]

structure Mixed (G : Type) [Group G] [TopologicalSpace G] where
  val : unitInterval → Torus → Torus → G
  cont : Continuous (fun x : Params => val x.1 x.2.1 x.2.2)
  start : ∀ u v, val 0 u v = 1
  stop : ∀ u v, val 1 u v = 1
  first : ∀ t v, val t 0 v = 1
  second : ∀ t u, val t u 0 = 1

namespace Mixed
variable (L : Mixed G)

theorem respects (f g : Params → Torus) (x y : Params) (hx : Seam x y) :
    L.val x.1 (f x) (g x) = L.val y.1 (f y) (g y) := by
  by_cases h : x.1 = 0
  · rw [← hx.1,h,L.start,L.start]
  by_cases h' : x.1 = 1
  · rw [← hx.1,h',L.stop,L.stop]
  rw [show x = y from Prod.ext hx.1 (Prod.ext (hx.2.1 h') (hx.2.2 h))]

theorem vary (a b : ℝ → Params → Torus)
    (ha : Continuous (Function.uncurry a)) (hb : Continuous (Function.uncurry b)) :
    Deform Seam (fun x => L.val x.1 (a 0 x) (b 0 x))
      (fun x => L.val x.1 (a 1 x) (b 1 x)) :=
  ⟨fun t x => L.val x.1 (a t x) (b t x),
    L.cont.comp (continuous_snd.fst.prodMk (ha.prodMk hb)),fun _ => rfl,fun _ => rfl,
    fun t => L.respects (a t) (b t)⟩

def times (j k : ℕ) (x : Params) := L.val x.1 (j • x.2.1) (k • x.2.2)

theorem same (j k : ℕ) : Deform Seam (L.times j k) (L.times j k) :=
  Deform.refl (L.cont.comp (continuous_fst.prodMk
    ((continuous_snd.fst.nsmul j).prodMk (continuous_snd.snd.nsmul k))))
    (L.respects (fun x => j • x.2.1) (fun x => k • x.2.2))

variable [IsTopologicalGroup G]

theorem add_first (j l k : ℕ) :
    Deform Seam (L.times (j+l) k) (fun x => L.times j k x * L.times l k x) := by
  let A (t : ℝ) (x : Params) := j • lhs t x.2.1
  let B (t : ℝ) (x : Params) := l • rhs t x.2.1
  let C (_ : ℝ) (x : Params) := k • x.2.2
  have hA : Continuous (Function.uncurry A) :=
    (cont_lhs continuous_fst continuous_snd.snd.fst).nsmul j
  have hB : Continuous (Function.uncurry B) :=
    (cont_rhs continuous_fst continuous_snd.snd.fst).nsmul l
  have hC : Continuous (Function.uncurry C) := continuous_snd.snd.snd.nsmul k
  have h := L.vary (fun t x => A t x + B t x) C (hA.add hB) hC
  have g := (L.vary A C hA hC).mul (L.vary B C hB hC)
  have he : (fun x => L.val x.1 (A 1 x + B 1 x) (C 1 x)) =
      (fun x => L.val x.1 (A 1 x) (C 1 x) * L.val x.1 (B 1 x) (C 1 x)) := by
    funext x
    rcases pinch x.2.1 with hx|hx <;> simp [A,B,hx,L.first]
  rw [he] at h
  unfold times
  simpa only [A,B,C,times,lhs_zero,rhs_zero,add_smul] using h.trans g.symm

theorem add_second (j l k : ℕ) :
    Deform Seam (L.times k (j+l)) (fun x => L.times k j x * L.times k l x) := by
  let A (t : ℝ) (x : Params) := j • lhs t x.2.2
  let B (t : ℝ) (x : Params) := l • rhs t x.2.2
  let C (_ : ℝ) (x : Params) := k • x.2.1
  have hA : Continuous (Function.uncurry A) :=
    (cont_lhs continuous_fst continuous_snd.snd.snd).nsmul j
  have hB : Continuous (Function.uncurry B) :=
    (cont_rhs continuous_fst continuous_snd.snd.snd).nsmul l
  have hC : Continuous (Function.uncurry C) := continuous_snd.snd.fst.nsmul k
  have h := L.vary C (fun t x => A t x + B t x) hC (hA.add hB)
  have g := (L.vary C A hC hA).mul (L.vary C B hC hB)
  have he : (fun x => L.val x.1 (C 1 x) (A 1 x + B 1 x)) =
      (fun x => L.val x.1 (C 1 x) (A 1 x) * L.val x.1 (C 1 x) (B 1 x)) := by
    funext x
    rcases pinch x.2.2 with hx|hx <;> simp [A,B,hx,L.second]
  rw [he] at h
  unfold times
  simpa only [A,B,C,times,lhs_zero,rhs_zero,add_smul] using h.trans g.symm

theorem power_first (j k : ℕ) :
    Deform Seam (L.times j k) (fun x => L.times 1 k x ^ j) := by
  induction j with
  | zero =>
    have he : (fun x => L.times 1 k x ^ 0) = L.times 0 k := by
      funext x
      simp [times,L.first]
    rw [he]
    exact L.same _ _
  | succ j ih =>
    simpa only [pow_succ] using (L.add_first j 1 k).trans (ih.mul (L.same 1 k))

theorem power_second (j k : ℕ) :
    Deform Seam (L.times j k) (fun x => L.times j 1 x ^ k) := by
  induction k with
  | zero =>
    have he : (fun x => L.times j 1 x ^ 0) = L.times j 0 := by
      funext x
      simp [times,L.second]
    rw [he]
    exact L.same _ _
  | succ k ih =>
    simpa only [pow_succ] using (L.add_second k 1 j).trans (ih.mul (L.same j 1))

theorem squared (m : ℕ) : Deform Seam (L.times m m) (L.times (m*m) 1) := by
  have h := (L.power_first m m).trans ((L.power_second 1 m).pow m)
  simp_rw [← pow_mul] at h
  exact h.trans (L.power_first (m*m) 1).symm

def skew (k : ℕ) (x : Params) := L.val x.1 (k • x.2.1) (x.2.2 - x.2.1)

omit [IsTopologicalGroup G] in
theorem unskew (k : ℕ) : Deform Seam (L.times k 1) (L.skew k) := by
  let A (t : ℝ) (x : Params) := k • lhs t x.2.1
  let B (t : ℝ) (x : Params) := x.2.2 - rhs t x.2.1
  let C (_ : ℝ) (x : Params) := x.2.2
  have hA : Continuous (Function.uncurry A) :=
    (cont_lhs continuous_fst continuous_snd.snd.fst).nsmul k
  have hC : Continuous (Function.uncurry C) := continuous_snd.snd.snd
  have hB : Continuous (Function.uncurry B) :=
    hC.sub (cont_rhs continuous_fst continuous_snd.snd.fst)
  have h := L.vary A C hA hC
  have g := L.vary A B hA hB
  have he : (fun x => L.val x.1 (A 1 x) (C 1 x)) =
      (fun x => L.val x.1 (A 1 x) (B 1 x)) := by
    funext x
    rcases pinch x.2.1 with hx|hx <;> simp [A,B,C,hx,L.first]
  rw [he] at h
  unfold times skew
  simpa only [A,B,C,lhs_zero,rhs_zero,one_smul] using h.trans g.symm

end Mixed
end Katznelson.Sphere
end
end

/-! ## Katznelson.Surface -/

/-! A substitute for the topological degree calculation in Appendix A.
Strip off the two edges of a join chart; the resulting family is based
on both axes. Its skew version can correct a simultaneous winding
without altering the required equivariance. -/
section
noncomputable section
namespace Katznelson.Sphere

abbrev Time := unitInterval

def clip : ℝ → Time := Set.projIcc 0 1 zero_le_one
theorem clip_cont : Continuous clip := continuous_projIcc
@[simp] theorem clip_val (x : Time) : clip x.val = x := Set.projIcc_val _ _
@[simp] theorem clip_zero : clip 0 = 0 := clip_val 0
@[simp] theorem clip_one : clip 1 = 1 := clip_val 1

def down (t : ℝ) (r : Time) := clip ((1-t)*r.val)
def up (t : ℝ) (r : Time) := clip (t+(1-t)*r.val)
@[simp] theorem down_zero (r : Time) : down 0 r = r := by simp [down]
@[simp] theorem down_one (r : Time) : down 1 r = 0 := by simp [down]
@[simp] theorem down_left (t : ℝ) : down t 0 = 0 := by simp [down]
@[simp] theorem up_zero (r : Time) : up 0 r = r := by simp [up]
@[simp] theorem up_one (r : Time) : up 1 r = 1 := by simp [up]
@[simp] theorem up_right (t : ℝ) : up t 1 = 1 := by
  simp [up]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

structure Surface (G : Type) [TopologicalSpace G] where
  q : Time → Torus → Torus → G
  cont : Continuous (fun x : Params => q x.1 x.2.1 x.2.2)
  left : ∀ a b d, q 0 a b = q 0 a d
  right : ∀ a b d, q 1 b a = q 1 d a

namespace Surface
variable (Q : Surface G)

omit [Group G] [IsTopologicalGroup G] in
theorem co {X : Type} [TopologicalSpace X] {t : X → Time} {u v : X → Torus}
    (ht : Continuous t) (hu : Continuous u) (hv : Continuous v) :
    Continuous fun x => Q.q (t x) (u x) (v x) := Q.cont.comp (ht.prodMk (hu.prodMk hv))

def strip : Mixed G where
  val t a b := Q.q t a b * (Q.q t 0 b)⁻¹ * Q.q t 0 0 * (Q.q t a 0)⁻¹
  cont := by
    have ht : Continuous (Prod.fst : Params → Time) := continuous_fst
    exact ((Q.cont.mul (Q.co ht continuous_const continuous_snd.snd).inv).mul
      (Q.co ht continuous_const continuous_const)).mul
      (Q.co ht continuous_snd.fst continuous_const).inv
  start a b := by rw [Q.left a b 0,Q.left 0 b 0]; simp [mul_assoc]
  stop a b := by rw [Q.right b a 0,Q.right 0 a 0]; simp
  first t b := by simp
  second t a := by simp [mul_assoc]

def wind (m : ℕ) (x : Params) := Q.q x.1 (m • x.2.1) (m • x.2.2)

def sliding (m : ℕ) (t : ℝ) (x : Params) :=
  Q.wind m x * (Q.q (down t x.1) 0 (m • x.2.2))⁻¹ *
    Q.q (up t x.1) 0 0 * (Q.q (up t x.1) (m • x.2.1) 0)⁻¹

theorem sliding_cont (m : ℕ) : Continuous (Function.uncurry (Q.sliding m)) := by
  have ht : Continuous (fun x : ℝ × Params => x.2.1) := continuous_snd.fst
  have hd : Continuous (fun x : ℝ × Params => down x.1 x.2.1) := by
    unfold down
    exact clip_cont.comp (by fun_prop)
  have hu : Continuous (fun x : ℝ × Params => up x.1 x.2.1) := by
    unfold up
    exact clip_cont.comp (by fun_prop)
  have ha : Continuous (fun x : ℝ × Params => m • x.2.2.1) := continuous_snd.snd.fst.nsmul m
  have hb : Continuous (fun x : ℝ × Params => m • x.2.2.2) := continuous_snd.snd.snd.nsmul m
  exact (((Q.co ht ha hb).mul (Q.co hd continuous_const hb).inv).mul
    (Q.co hu continuous_const continuous_const)).mul (Q.co hu ha continuous_const).inv

omit [IsTopologicalGroup G] in
theorem sliding_seam (m : ℕ) (t : ℝ) (x y : Params) (h : Seam x y) :
    Q.sliding m t x = Q.sliding m t y := by
  by_cases hx : x.1 = 0
  · unfold sliding wind
    have he := h.2.1 (by rw [hx]; exact zero_ne_one)
    rw [← h.1,hx,he,down_left,Q.left _ (m • x.2.2) (m • y.2.2),
      Q.left _ (m • x.2.2) (m • y.2.2)]
  by_cases hy : x.1 = 1
  · unfold sliding wind
    rw [← h.1,hy,h.2.2 hx,up_right,Q.right _ (m • x.2.1) (m • y.2.1),
      Q.right _ (m • x.2.1) (m • y.2.1)]
  rw [show x = y from Prod.ext h.1 (Prod.ext (h.2.1 hy) (h.2.2 hx))]

theorem slide (m : ℕ) (h : Q.q 0 0 0 = 1) :
    Deform Seam (Q.strip.times m m) (Q.wind m) := by
  refine ⟨Q.sliding m,Q.sliding_cont m,?_,?_,Q.sliding_seam m⟩
  · intro x
    simp [sliding,wind,strip,Mixed.times]
  intro x
  simp only [sliding,down_one,up_one]
  rw [Q.left 0 _ 0, Q.right 0 (m • x.2.1) 0,h]
  simp

def correction (m : ℕ) := Q.strip.skew (m*m)

def balanced (m : ℕ) (x : Params) :=
  Q.wind m x * (Q.correction m x)⁻¹

theorem contract (m : ℕ) (h : Q.q 0 0 0 = 1) :
    Deform Seam (Q.balanced m) (fun _ => 1) := by
  have h₁ : Deform Seam (Q.wind m) (Q.correction m) :=
    ((Q.slide m h).symm.trans (Q.strip.squared m)).trans (Q.strip.unskew _)
  have h₂ := h₁.mul ((h₁.symm.trans h₁).inv)
  unfold balanced
  simpa using h₂

theorem balanced_seam (m : ℕ) (x y : Params) (h : Seam x y) :
    Q.balanced m x = Q.balanced m y := by
  have he : Q.wind m x = Q.wind m y := by
    unfold wind
    by_cases h₀ : x.1 = 0
    · rw [← h.1,h₀,h.2.1 (by rw [h₀]; exact zero_ne_one),Q.left _ _ (m • y.2.2)]
    by_cases h₁ : x.1 = 1
    · rw [← h.1,h₁,h.2.2 h₀,Q.right _ _ (m • y.2.1)]
    rw [show x = y from Prod.ext h.1 (Prod.ext (h.2.1 h₁) (h.2.2 h₀))]
  have hc : Q.correction m x = Q.correction m y :=
    Q.strip.respects (fun z => (m*m) • z.2.1) (fun z => z.2.2 - z.2.1) x y h
  rw [balanced,balanced,he,hc]

end Surface
end Katznelson.Sphere
end
end

/-! ## Katznelson.Angles -/

/-! The join parametrization of the unit 3-sphere, including a
description of exactly when two triples represent the same point. -/
section
noncomputable section
namespace Katznelson.Sphere
open Spin Topology

def ray (s : ℝ) (u : Torus) := (Real.sqrt s : ℂ) * ch 1 u
theorem ray_cont {X : Type} [TopologicalSpace X] {s : X → ℝ} {u : X → Torus}
    (hs : Continuous s) (hu : Continuous u) : Continuous (fun x => ray (s x) (u x)) :=
  (Complex.continuous_ofReal.comp hs.sqrt).mul ((ch_cont 1).comp hu)
theorem ray_norm (s : ℝ) (u : Torus) : ‖ray s u‖ = Real.sqrt s := by
  rw [ray,norm_mul,ch_norm,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_one]

@[simp] theorem ray_zero (u : Torus) : ray 0 u = 0 := by simp [ray]
theorem ray_shift (s : ℝ) (u v : Torus) : ray s (u+v) = ch 1 u * ray s v := by
  rw [ray,ray,ch_add']; ring

theorem ray_inj {s : ℝ} {u v : Torus} (hs : 0 < s) (he : ray s u = ray s v) : u = v := by
  have h₁ : ch 1 u = ch 1 v :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne') he
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  simpa [ch] using h₁

theorem polar (z : ℂ) : ∃ u : Torus, ray (‖z‖^2) u = z := by
  by_cases h : z = 0
  · exact ⟨0,by simp [h]⟩
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr h
  let a : Circle := ⟨z / (‖z‖:ℂ),by
    change z / (‖z‖:ℂ) ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,norm_div,Complex.norm_real,
      Real.norm_of_nonneg hp.le,div_self hp.ne']⟩
  obtain ⟨u,hu⟩ := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).surjective a
  rw [AddCircle.homeomorphCircle_apply] at hu
  refine ⟨u,?_⟩
  rw [ray,Real.sqrt_sq hp.le,ch,one_smul,hu]
  exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hp.ne')

def atSpin (t : Time) (u v : Torus) : Spin :=
  ⟨joinQ (ray (1-t.val) u) (ray t.val v),joinQ_norm_one _ _ (by
    rw [ray_norm,ray_norm,Real.sq_sqrt (sub_nonneg.mpr t.property.2),
      Real.sq_sqrt t.property.1,sub_add_cancel])⟩

def chart : Surface Spin where
  q := atSpin
  cont := by
    have ht : Continuous (fun x : Params => x.1.val) := continuous_fst.subtype_val
    exact (joinQ_cont (ray_cont (continuous_const.sub ht) continuous_snd.fst)
      (ray_cont ht continuous_snd.snd)).subtype_mk _
  left a b d := by simp [atSpin]
  right a b d := by simp [atSpin]

def flatten (x : Params) := atSpin x.1 x.2.1 x.2.2

theorem flatten_cont : Continuous flatten := chart.cont

theorem flatten_onto : Function.Surjective flatten := by
  intro q
  obtain ⟨u,hu⟩ := polar (z q)
  obtain ⟨v,hv⟩ := polar (w q)
  have hn := unit q
  let t : Time := ⟨‖w q‖^2,sq_nonneg _,by linarith [sq_nonneg ‖z q‖]⟩
  refine ⟨(t,u,v),?_⟩
  apply Subtype.ext
  change joinQ (ray (1-‖w q‖^2) u) (ray (‖w q‖^2) v) = q.val
  rw [show 1-‖w q‖^2 = ‖z q‖^2 by linarith,hu,hv,join_zw]

theorem flatten_fiber (x y : Params) (h : flatten x = flatten y) : Seam x y := by
  have hv : ray x.1.val x.2.2 = ray y.1.val y.2.2 := congrArg w h
  have hu : ray (1-x.1.val) x.2.1 = ray (1-y.1.val) y.2.1 := congrArg z h
  have he := congrArg (fun z : ℂ => ‖z‖^2) hv
  simp only [ray_norm, Real.sq_sqrt x.1.property.1,Real.sq_sqrt y.1.property.1] at he
  rw [← he] at hu hv
  refine ⟨Subtype.ext he,fun hn => ray_inj ?_ hu,fun hn => ray_inj ?_ hv⟩
  · exact sub_pos.mpr (lt_of_le_of_ne x.1.property.2 (fun h' => hn (Subtype.ext h')))
  exact lt_of_le_of_ne x.1.property.1 (fun h' => hn (Subtype.ext h'.symm))

theorem chart_one : chart.q 0 0 0 = 1 := by
  apply Subtype.ext
  simp [chart,atSpin,ray,joinQ_sum]

def shiftPhase (a : Torus) (x : Params) : Params := (x.1,a+x.2.1,a+x.2.2)

theorem flatten_shift (a : Torus) (x : Params) :
    flatten (shiftPhase a x) = rot a * flatten x := by
  apply Subtype.ext
  rw [rot_join]
  change joinQ (ray (1-x.1.val) (a+x.2.1)) (ray x.1.val (a+x.2.2)) = _
  rw [ray_shift,ray_shift]
  rfl

end Katznelson.Sphere
end
end

/-! ## Katznelson.UnitVector -/

/-! Complex unit spheres, in ordinary finite coordinates. We use
the sup distance on this compact space; the defining equation is
the Euclidean one. -/
section
noncomputable section
namespace Katznelson
open Finset
abbrev UnitVector (ι : Type) [Fintype ι] := {z : ι → ℂ // ∑ i, ‖z i‖ ^ 2 = (1:ℝ)}
abbrev CS (d : ℕ) := UnitVector (Fin d)

namespace UnitVector
variable {ι : Type} [Fintype ι]

theorem bound (z : UnitVector ι) (i : ι) : ‖z.val i‖ ≤ 1 := by
  have h : ‖z.val i‖^2 ≤ 1 := by
    apply le_trans _ z.property.le
    exact single_le_sum (f := fun j => ‖z.val j‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
  nlinarith

instance compact (ι : Type) [Fintype ι] : CompactSpace (UnitVector ι) := by
  have hc : Continuous (fun x : ι → ℂ => ∑ i, ‖x i‖^2) :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).norm.pow 2)
  refine (isCompact_iff_compactSpace (s := {z : ι → ℂ | ∑ i, ‖z i‖ ^ 2 = (1:ℝ)})).mp ?_
  apply (isCompact_closedBall (0:ι → ℂ) 1).of_isClosed_subset
    (isClosed_eq hc continuous_const)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  exact bound ⟨x,hx⟩

def turn (a : Torus) (z : UnitVector ι) : UnitVector ι :=
  ⟨fun i => ch 1 a * z.val i,by simp [z.property]⟩

theorem coord (i : ι) : Continuous (fun x : UnitVector ι => x.val i) :=
  (continuous_apply i).comp continuous_subtype_val

theorem turn_cont {X : Type} [TopologicalSpace X] {a : X → Torus} {z : X → UnitVector ι}
    (ha : Continuous a) (hz : Continuous z) :
    Continuous (fun x => turn (a x) (z x)) :=
  (continuous_pi fun i => ((ch_cont _).comp ha).mul ((coord i).comp hz)).subtype_mk _

theorem turn_add (a b : Torus) (z : UnitVector ι) :
    turn (a+b) z = turn a (turn b z) := by
  apply Subtype.ext
  funext i
  simp [turn,ch_add',mul_assoc]

@[simp] theorem turn_zero (z : UnitVector ι) : turn 0 z = z := by
  apply Subtype.ext
  funext i
  simp [turn]

def axis {d : ℕ} (hd : 0 < d) : CS d := by
  refine ⟨fun i => if i.val = 0 then 1 else 0,?_⟩
  cases d with
  | zero => omega
  | succ n => simp [Fin.sum_univ_succ]

end UnitVector
end Katznelson
end
end

/-! ## Katznelson.QuotientDescent -/

/-! Factoring through a compact parametrization. -/
section
noncomputable section
namespace Katznelson

theorem compact_descent {X Y Z : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] {π : X → Y} {f : X → Z}
    (hp : Continuous π) (hs : Function.Surjective π) (hc : Continuous f)
    (he : ∀ a b, π a = π b → f a = f b) :
    ∃ g : Y → Z, Continuous g ∧ ∀ a, g (π a) = f a := by
  have hq := hp.isClosedMap.isQuotientMap hp hs
  choose σ hσ using hs
  have he' (a : X) : f (σ (π a)) = f a := he _ _ (hσ _)
  refine ⟨f ∘ σ,?_,he'⟩
  rw [hq.continuous_iff]
  exact hc.congr (fun a => (he' a).symm)

end Katznelson
end
end

/-! ## Katznelson.SphereReset -/

/-! Explicit cyclic-equivariant map S³ → S³ of weight m at level m²,
together with a contraction. No degree computation is required. -/
section
noncomputable section
namespace Katznelson.Sphere
open Spin

theorem balanced_rot (m : ℕ) (a : Torus) (ha : (m*m) • a = 0) (x : Params) :
    chart.balanced m (shiftPhase a x) = rot (m • a) * chart.balanced m x := by
  have hw : chart.wind m (shiftPhase a x) = rot (m • a) * chart.wind m x := by
    let y : Params := (x.1,m • x.2.1,m • x.2.2)
    change chart.q x.1 (m • (a+x.2.1)) (m • (a+x.2.2)) = _
    rw [smul_add,smul_add]
    exact flatten_shift _ y
  have hc : chart.correction m (shiftPhase a x) = chart.correction m x := by
    simp [Surface.correction,Mixed.skew,shiftPhase,smul_add,ha]
  rw [Surface.balanced,Surface.balanced,hw,hc,mul_assoc]

structure Reset (m : ℕ) where
  h : Time → Spin → Spin
  cont : Continuous (Function.uncurry h)
  stop : ∀ x, h 1 x = 1
  equiv : ∀ a : Torus, (m*m) • a = 0 → ∀ x, h 0 (rot a * x) = rot (m • a) * h 0 x

theorem reset_exists (m : ℕ) : Nonempty (Reset m) := by
  obtain ⟨F,hF,h₀,h₁,he⟩ := chart.contract m chart_one
  let π (x : Time × Params) := (x.1,flatten x.2)
  have hp : Continuous π := continuous_fst.prodMk (flatten_cont.comp continuous_snd)
  have hs : Function.Surjective π := by
    rintro ⟨t,q⟩
    obtain ⟨x,rfl⟩ := flatten_onto q
    exact ⟨(t,x),rfl⟩
  let f (x : Time × Params) := F x.1.val x.2
  have hc : Continuous f := hF.comp (continuous_fst.subtype_val.prodMk continuous_snd)
  have hres (x y) (h : π x = π y) : f x = f y := by
    have hxy := congrArg Prod.fst h
    change x.1 = y.1 at hxy
    unfold f
    rw [hxy]
    exact he _ _ _ (flatten_fiber _ _ (congrArg Prod.snd h))
  obtain ⟨g,hg,heq⟩ := compact_descent hp hs hc hres
  have hstart (x : Params) : g (0,flatten x) = chart.balanced m x :=
    (heq (0,x)).trans (h₀ x)
  refine ⟨⟨Function.curry g,hg,?_,?_⟩⟩
  · intro q
    obtain ⟨x,rfl⟩ := flatten_onto q
    exact (heq (1,x)).trans (h₁ x)
  intro a ha q
  obtain ⟨x,rfl⟩ := flatten_onto q
  change g (0,rot a * flatten x) = rot (m • a) * g (0,flatten x)
  rw [← flatten_shift,hstart,hstart]
  exact balanced_rot m a ha x

end Katznelson.Sphere
end
end

/-! ## Katznelson.Arcs -/

/-! Coordinates on a cyclic covering of a circle, with a cutoff that
vanishes where the fundamental arc meets its neighbor. -/
section
noncomputable section
namespace Katznelson.Sphere

abbrev Deck (s : ℕ) := {a : Torus // s • a = 0}
variable {s : ℕ}

instance deck_compact (s : ℕ) : CompactSpace (Deck s) :=
  isCompact_iff_compactSpace.mp
    (isClosed_eq (continuous_id.nsmul s) continuous_const).isCompact

def part (s : ℕ) (r : Time) : Torus := ((r.val / (s:ℝ) : ℝ) : Torus)

theorem part_cont (s : ℕ) : Continuous (part s) :=
  (AddCircle.continuous_mk' 1).comp (continuous_subtype_val.div_const _)

theorem mult_part (hs : 0 < s) (r : Time) : s • part s r = (r.val:Torus) := by
  rw [part,← AddCircle.coe_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]

def arc (x : Deck s × Time) := x.1.val + part s x.2

theorem arc_cont (s : ℕ) : Continuous (@arc s) :=
  continuous_fst.subtype_val.add ((part_cont _).comp continuous_snd)

theorem mult_arc (hs : 0 < s) (x : Deck s × Time) : s • arc x = (x.2.val:Torus) := by
  rw [arc,smul_add,x.1.property,zero_add,mult_part hs]

theorem arc_surj (hs : 0 < s) : Function.Surjective (@arc s) := by
  intro u
  have h : s • u ∈ (fun r : ℝ => (r:Torus)) '' Set.Icc 0 (0+1) := by
    rw [AddCircle.coe_image_Icc_eq]
    exact Set.mem_univ _
  obtain ⟨r,hr,he⟩ := h
  let t : Time := ⟨r,by simpa using hr⟩
  have ht : s • (u - part s t) = 0 := by
    rw [smul_sub,mult_part hs,sub_eq_zero]
    exact he.symm
  exact ⟨(⟨_,ht⟩,t),sub_add_cancel _ _⟩

theorem arc_unique (hs : 0 < s) (x y : Deck s × Time)
    (h : arc x = arc y) (hne : s • arc x ≠ 0) : x.1.val = y.1.val := by
  have hm (p : Deck s × Time) (hp : s • arc p ≠ 0) : p.2.val ∈ Set.Ico 0 (0+1) := by
    refine ⟨p.2.property.1,?_⟩
    rw [zero_add]
    refine lt_of_le_of_ne p.2.property.2 fun he => hp ?_
    rw [mult_arc hs,he]
    exact AddCircle.coe_period _
  have he := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ))
    (hm x hne) (hm y (h ▸ hne))).mp
    ((mult_arc hs x).symm.trans ((congrArg (fun u => s • u) h).trans (mult_arc hs y)))
  unfold arc at h
  rw [show x.2 = y.2 from Subtype.ext he] at h
  exact add_right_cancel h

def active (s : ℕ) (u : Torus) := clip (4 * ‖s • u‖)
theorem active_cont (s : ℕ) : Continuous (active s) :=
  clip_cont.comp (continuous_const.mul (continuous_id.nsmul s).norm)
theorem active_zero {u : Torus} (hu : s • u = 0) : active s u = 0 := by
  simp [active,hu]
theorem active_one {u : Torus} (hu : 1/4 ≤ ‖s • u‖) : active s u = 1 :=
  Set.projIcc_of_right_le zero_le_one (by linarith)

theorem arcs_cover (hs : 0 < s) (u : Torus) :
    active s u = 1 ∨ active s (u + part s (clip (1/2))) = 1 := by
  by_cases h : 1/4 ≤ ‖s • u‖
  · exact Or.inl (active_one h)
  right
  apply active_one
  have he : (clip (1/2)).val = 1/2 :=
    congrArg Subtype.val (clip_val ⟨1/2,by constructor <;> norm_num⟩)
  rw [smul_add,mult_part hs,he]
  have hl := norm_sub_le (s • u + ((1/2 : ℝ):Torus)) (s • u)
  rw [add_sub_cancel_left,AddCircle.norm_half_period_eq,abs_one] at hl
  linarith

end Katznelson.Sphere
end
end

/-! ## Katznelson.Localization -/

/-! Localize a reset to the complement of an orbit of cut points.
At the cut points we have not started to contract; hence either
choice of a lift gives exactly the same answer. -/
section
noncomputable section
namespace Katznelson.Sphere
open Spin

variable {m s k : ℕ}

structure LocalReset (s k m : ℕ) (H : Reset m) where
  g : Time → Torus → Spin → Spin
  cont : Continuous (fun x : Time × Torus × Spin => g x.1 x.2.1 x.2.2)
  start : ∀ u x, g 0 u x = H.h 0 x
  finish : ∀ u, active s u = 1 → ∀ x y, g 1 u x = g 1 u y
  equiv : ∀ a : Torus, s • a = 0 → ∀ t u x,
    g t (a+u) (rot (k • a) * x) = rot (m • (k • a)) * g t u x

def raw (H : Reset m) (k : ℕ) (t : Time) (p : Deck s × Time) (x : Spin) :=
  rot (m • (k • p.1.val)) *
    H.h (t * active s (arc p)) (rot (-(k • p.1.val)) * x)

variable (hs : 0 < s) (H : Reset m)
  (hk : ∀ a : Torus, s • a = 0 → (m*m) • (k • a) = 0)

abbrev RawSpace (s : ℕ) := Time × (Deck s × Time) × Spin

theorem raw_cont (k s : ℕ) :
    Continuous (fun x : RawSpace s => raw H k x.1 x.2.1 x.2.2) := by
  have ha : Continuous (fun x : RawSpace s => k • x.2.1.1.val) :=
    continuous_snd.fst.fst.subtype_val.nsmul k
  have hb : Continuous (fun x : RawSpace s => active s (arc x.2.1)) :=
    (active_cont s).comp ((arc_cont _).comp continuous_snd.fst)
  exact (rot_cont.comp (ha.nsmul m)).mul (H.cont.comp
    ((continuous_fst.mul hb).prodMk ((rot_cont.comp ha.neg).mul continuous_snd.snd)))

include hk in
theorem raw_start (t : Time) (p : Deck s × Time) (x : Spin)
    (h : t * active s (arc p) = 0) : raw H k t p x = H.h 0 x := by
  unfold raw
  rw [h,← H.equiv _ (hk _ p.1.property),← mul_assoc,← rot_add,add_neg_cancel,rot_zero,one_mul]

include hk hs in
theorem raw_equal (t : Time) (p q : Deck s × Time) (x : Spin) (h : arc p = arc q) :
    raw H k t p x = raw H k t q x := by
  by_cases h₀ : s • arc p = 0
  · rw [raw_start H hk _ _ _ (by rw [active_zero h₀,mul_zero]),
      raw_start H hk _ _ _ (by rw [← h,active_zero h₀,mul_zero])]
  unfold raw
  rw [arc_unique hs p q h h₀,h]

theorem raw_rotate (k : ℕ) (t : Time) (p : Deck s × Time) (x : Spin)
    (a : Torus) (ha : s • a = 0) :
    ∃ q : Deck s × Time, arc q = a + arc p ∧
      raw H k t q (rot (k • a) * x) = rot (m • (k • a)) * raw H k t p x := by
  let q : Deck s × Time :=
    (⟨a+p.1.val,by rw [smul_add,ha,p.1.property,add_zero]⟩,p.2)
  have eq : arc q = a+arc p := add_assoc _ _ _
  refine ⟨q,eq,?_⟩
  have he : active s (arc q) = active s (arc p) := by
    rw [active,active,eq,smul_add,ha,zero_add]
  unfold raw
  rw [he,show q.1.val = a+p.1.val from rfl,smul_add,smul_add,rot_add,← mul_assoc _ _ x,
    ← rot_add _ (k • a),neg_add_rev,add_assoc,neg_add_cancel,add_zero,mul_assoc]

include hk hs in
theorem localize : Nonempty (LocalReset s k m H) := by
  let π (x : RawSpace s) : Time × Torus × Spin := (x.1,arc x.2.1,x.2.2)
  have hp : Continuous π := continuous_fst.prodMk
    (((arc_cont _).comp continuous_snd.fst).prodMk continuous_snd.snd)
  have hn : Function.Surjective π := by
    rintro ⟨t,u,x⟩
    obtain ⟨p,rfl⟩ := arc_surj hs u
    exact ⟨(t,p,x),rfl⟩
  obtain ⟨g,hg,he⟩ := compact_descent hp hn (raw_cont H k s) (by
    rintro ⟨t,p,x⟩ ⟨v,q,y⟩ h
    simp only [π,Prod.mk.injEq] at h
    obtain ⟨rfl,he,rfl⟩ := h
    exact raw_equal hs H hk t p q x he)
  have hg' (t : Time) (p : Deck s × Time) (x : Spin) :
      g (t,arc p,x) = raw H k t p x := he (t,p,x)
  refine ⟨⟨fun t u x => g (t,u,x),hg,?_,?_,?_⟩⟩
  · intro u x
    obtain ⟨p,rfl⟩ := arc_surj hs u
    exact (hg' 0 p x).trans (raw_start H hk _ _ _ (zero_mul _))
  · intro u hu x y
    obtain ⟨p,rfl⟩ := arc_surj hs u
    simp only [hg',raw,hu,one_mul,H.stop]
  intro a ha t u x
  obtain ⟨p,rfl⟩ := arc_surj hs u
  obtain ⟨q,hq,heq⟩ := raw_rotate H k t p x a ha
  simp only [← hq,hg',heq]

end Katznelson.Sphere
end
end

/-! ## Katznelson.Bridge -/

/-! Dimension extension. Two localized resets suffice when the new
join factor is a circle; there is no need to find a section over S³. -/
section
noncomputable section
namespace Katznelson.Sphere
open Spin

structure Bridge (s l : ℕ) where
  g : Time → Torus → Spin → Spin
  cont : Continuous (fun x : Time × Torus × Spin => g x.1 x.2.1 x.2.2)
  start : ∀ u v x, g 0 u x = g 0 v x
  finish : ∀ u x y, g 1 u x = g 1 u y
  equiv : ∀ a : Torus, s • a = 0 → ∀ t u x,
    g t (a+u) (rot a * x) = rot (l • a) * g t u x

theorem bridge_exists {m : ℕ} (hm : 0 < m) :
    Nonempty (Bridge (m^4) (m^3)) := by
  obtain ⟨H⟩ := reset_exists (m*m)
  obtain ⟨K⟩ := reset_exists m
  have hs : 0 < m^4 := by positivity
  obtain ⟨A⟩ := localize (k := 1) hs H (by
    intro a ha
    rw [one_smul,show m*m*(m*m) = m^4 by ring,ha])
  obtain ⟨B⟩ := localize (k := m*m) hs K (by
    intro a ha
    rw [← mul_smul,show m*m*(m*m) = m^4 by ring,ha])
  let v := part (m^4) (clip (1/2))
  let G (t : Time) (u : Torus) (x : Spin) := B.g t (u+v) (A.g t u x)
  refine ⟨⟨G,?_,?_,?_,?_⟩⟩
  · have hc : Continuous (fun x : Time × Torus × Spin => x.2.1 + v) :=
      continuous_snd.fst.add continuous_const
    exact B.cont.comp (continuous_fst.prodMk (hc.prodMk A.cont))
  · intro u w x
    simp only [G,B.start,A.start]
  · intro u x y
    unfold G
    rcases arcs_cover hs u with h | h
    · rw [A.finish u h x y]
    exact B.finish _ h _ _
  intro a ha t u x
  have he := A.equiv a ha t u x
  rw [one_smul] at he
  unfold G
  rw [he,add_assoc,B.equiv a ha,← mul_smul,show m*(m*m) = m^3 by ring]

end Katznelson.Sphere
end
end

/-! ## Katznelson.Extra -/

/-! Join a complex unit sphere to one circle. -/
section
noncomputable section
namespace Katznelson.Sphere
open UnitVector Finset

variable {d : ℕ}
abbrev Extra (d : ℕ) := Time × Torus × CS d

def extend (x : Extra d) : CS (d+1) := by
  refine ⟨Fin.cons (α := fun _ => ℂ) (ray x.1.val x.2.1)
    (fun i => (Real.sqrt (1-x.1.val) : ℂ) * x.2.2.val i),?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,ray_norm,Real.sq_sqrt x.1.property.1,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,← mul_sum,x.2.2.property,Real.sq_sqrt (sub_nonneg.mpr x.1.property.2)]
  ring

@[simp] theorem extend_zero (x : Extra d) : (extend x).val 0 = ray x.1.val x.2.1 := by
  simp [extend]

@[simp] theorem extend_succ (x : Extra d) (i : Fin d) :
    (extend x).val i.succ = (Real.sqrt (1-x.1.val) : ℂ) * x.2.2.val i := by
  simp [extend]

theorem extend_cont (d : ℕ) : Continuous (@extend d) := by
  apply Continuous.subtype_mk (f := fun x => (extend x).val)
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [extend_zero]
    exact ray_cont continuous_fst.subtype_val continuous_snd.fst
  simp only [extend_succ]
  exact (Complex.continuous_ofReal.comp
    (((continuous_const (y := (1:ℝ))).sub continuous_fst.subtype_val).sqrt)).mul
    ((coord j).comp continuous_snd.snd)

theorem unitize (hd : 0 < d) (x : Fin d → ℂ) {r : ℝ} (hr : ∑ i, ‖x i‖^2 = r) :
    ∃ z : CS d, ∀ i, (Real.sqrt r:ℂ)*z.val i = x i := by
  have hn : 0 ≤ r := hr ▸ sum_nonneg (fun _ _ => sq_nonneg _)
  rcases eq_or_lt_of_le hn with h|h
  · refine ⟨axis hd,fun i => ?_⟩
    have he : ‖x i‖^2 ≤ r :=
      (single_le_sum (f := fun j => ‖x j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hr.le
    have hx : x i = 0 := norm_eq_zero.mp (by nlinarith)
    rw [← h,Real.sqrt_zero,Complex.ofReal_zero,zero_mul,hx]
  let z : CS d := ⟨fun i => x i / (Real.sqrt r:ℂ),by
    simp only [norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_pow,Real.sq_sqrt h.le,← sum_div,hr,div_self h.ne']⟩
  exact ⟨z,fun i => mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h).ne')⟩

theorem extend_surj (hd : 0 < d) : Function.Surjective (@extend d) := by
  intro z
  obtain ⟨a,ha⟩ := polar (z.val 0)
  have hz := z.property
  rw [Fin.sum_univ_succ] at hz
  have htail : ∑ i : Fin d, ‖z.val i.succ‖^2 = 1 - ‖z.val 0‖^2 := by linarith
  obtain ⟨u,hu⟩ := unitize hd (fun i => z.val i.succ) htail
  let t : Time := ⟨‖z.val 0‖^2,sq_nonneg _,by nlinarith [bound z 0,norm_nonneg (z.val 0)]⟩
  refine ⟨(t,a,u),?_⟩
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [extend_zero]; exact ha
  rw [extend_succ]; exact hu j

def turnExtra (a : Torus) (x : Extra d) : Extra d := (x.1,a+x.2.1,turn a x.2.2)

theorem extend_turn (a : Torus) (x : Extra d) :
    extend (turnExtra a x) = turn a (extend x) := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [turnExtra,turn,ray_shift]
  simp [turnExtra,turn]
  ring

end Katznelson.Sphere
end
end

/-! ## Katznelson.Growth -/

/-! Equivariant induction over the complex dimension. -/
section
noncomputable section
namespace Katznelson.Sphere
open UnitVector Spin
variable {d m k l s : ℕ}

theorem extend_time (x y : Extra d) (h : extend x = extend y) : x.1 = y.1 := by
  have he := congrArg (fun v : CS (d+1) => ‖v.val 0‖^2) h
  simp only [extend_zero,ray_norm,Real.sq_sqrt x.1.property.1,
    Real.sq_sqrt y.1.property.1] at he
  exact Subtype.ext he

theorem extend_phase (x y : Extra d) (h : extend x = extend y) (ht : x.1 ≠ 0) :
    x.2.1 = y.2.1 := by
  have he := congrArg (fun v : CS (d+1) => v.val 0) h
  simp only [extend_zero,← extend_time x y h] at he
  exact ray_inj (lt_of_le_of_ne x.1.property.1 (fun hh => ht (Subtype.ext hh.symm))) he

theorem extend_tail (x y : Extra d) (h : extend x = extend y) (ht : x.1 ≠ 1) :
    x.2.2 = y.2.2 := by
  apply Subtype.ext
  funext i
  have he := congrArg (fun v : CS (d+1) => v.val i.succ) h
  simp only [extend_succ,← extend_time x y h] at he
  have hp : 0 < 1 - x.1.val :=
    sub_pos.mpr (lt_of_le_of_ne x.1.property.2 (fun hh => ht (Subtype.ext hh)))
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne') he

def merge (B : Bridge s l) (k : ℕ) (f : CS d → Spin) (x : Extra d) :=
  B.g x.1 (k • x.2.1) (f x.2.2)

theorem merge_seam (B : Bridge s l) (k : ℕ) (f : CS d → Spin)
    (x y : Extra d) (h : extend x = extend y) : merge B k f x = merge B k f y := by
  unfold merge
  rw [← extend_time x y h]
  by_cases ht : x.1 = 1
  · rw [extend_phase x y h (by rw [ht]; exact one_ne_zero),ht]
    exact B.finish _ _ _
  rw [extend_tail x y h ht]
  by_cases ht' : x.1 = 0
  · rw [ht']
    exact B.start _ _ _
  rw [extend_phase x y h ht']

structure Cyclic (d s k : ℕ) where
  f : CS d → Spin
  cont : Continuous f
  equiv : ∀ a : Torus, s • a = 0 → ∀ z, f (turn a z) = rot (k • a) * f z

theorem grow (hd : 0 < d) (B : Bridge s l) (F : Cyclic d (s*k) k) :
    Nonempty (Cyclic (d+1) (s*k) (l*k)) := by
  have hc : Continuous (merge B k F.f) := B.cont.comp (continuous_fst.prodMk
    ((continuous_snd.fst.nsmul k).prodMk (F.cont.comp continuous_snd.snd)))
  obtain ⟨g,hg,he⟩ := compact_descent (extend_cont d) (extend_surj hd) hc (merge_seam B k F.f)
  refine ⟨⟨g,hg,fun a ha z => ?_⟩⟩
  obtain ⟨x,rfl⟩ := extend_surj hd z
  rw [← extend_turn,he,he]
  simp only [merge,turnExtra,smul_add,F.equiv a ha,mul_smul]
  exact B.equiv _ (by rw [← mul_smul,ha]) _ _ _

end Katznelson.Sphere
end
end

/-! ## Katznelson.Sphere -/

/-! The cyclic sphere-map lemma (Appendix A). -/
section
noncomputable section
namespace Katznelson.Sphere
open UnitVector Spin

theorem one_dim (m : ℕ) : Nonempty (Cyclic 1 m 1) := by
  let f (x : CS 1) : Spin := ⟨joinQ (x.val 0) 0,joinQ_norm_one _ _ (by
    simpa using x.property)⟩
  refine ⟨⟨f,(joinQ_cont (coord 0) continuous_const).subtype_mk _,?_⟩⟩
  intro a _ x
  apply Subtype.ext
  rw [one_smul,rot_join]
  change joinQ (ch 1 a * x.val 0) 0 = joinQ (ch 1 a * x.val 0) (ch 1 a * 0)
  rw [mul_zero]

theorem induction_map {d : ℕ} (hd : 0 < d) (m : ℕ) (hm : 0 < m) :
    ∃ n : ℕ, Nonempty (Cyclic d (m * m^n) (m^n)) := by
  induction d,hd using Nat.le_induction generalizing m with
  | base => exact ⟨0,by simpa using one_dim m⟩
  | succ d hd ih =>
    obtain ⟨n,⟨F⟩⟩ := ih (m^4) (by positivity)
    obtain ⟨B⟩ := bridge_exists hm
    refine ⟨3 + 4*n,?_⟩
    rw [pow_add,pow_mul,← mul_assoc,show m*m^3 = m^4 by ring]
    exact grow hd B F

theorem root_link {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    k • root (m*k) = root m := by
  rw [root,root,← AddCircle.coe_nsmul,nsmul_eq_mul,Nat.cast_mul]
  congr 1
  field_simp

/-- Lemma A.1, with the entire torsion action available in induction_map. -/
theorem cyclic_sphere {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m) :
    ∃ s : ℕ, m ∣ s ∧ (∃ r : ℕ, 0 < r ∧ s = m^r) ∧
      ∃ f : CS d → Spin, Continuous f ∧
        ∀ x, f (turn (root s) x) = rot (root m) * f x := by
  have hmp : 0 < m := by omega
  obtain ⟨n,⟨F⟩⟩ := induction_map hd m hmp
  refine ⟨m * m^n,dvd_mul_right _ _,⟨n+1,by omega,(pow_succ' _ _).symm⟩,F.f,F.cont,?_⟩
  intro x
  rw [F.equiv _ (root_order (by positivity)),root_link hmp (by positivity)]

end Katznelson.Sphere
end
end

/-! ## Katznelson.Rotation -/

/-! The cyclic sphere lemma with arbitrary finite index types and
all signed powers of the generating rotation. -/
section
noncomputable section
namespace Katznelson
open Spin UnitVector
variable {ι : Type} [Fintype ι]

def twist (s : ℕ) (b : ℤ) := rot (b • root s)

@[simp] theorem twist_zero (s : ℕ) : twist s 0 = 1 := by simp [twist]
@[simp] theorem twist_one (s : ℕ) : twist s 1 = rot (root s) := by simp [twist]
theorem twist_add (s : ℕ) (b c : ℤ) : twist s (b+c) = twist s b * twist s c := by
  rw [twist,twist,twist,add_smul,rot_add]

def enumerate (x : UnitVector ι) : CS (Fintype.card ι) :=
  ⟨fun i => x.val ((Fintype.equivFin ι).symm i),by
    rw [Equiv.sum_comp (Fintype.equivFin ι).symm (fun j => ‖x.val j‖^2)]
    exact x.property⟩

theorem finite_sphere (ι : Type) [Fintype ι] [Nonempty ι]
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ s : ℕ, 2 ≤ s ∧ m ∣ s ∧ ∃ f : UnitVector ι → Spin, Continuous f ∧
      ∀ (b : ℤ) (x : UnitVector ι), f (turn (b • root s) x) = twist m b * f x := by
  have hp : 0 < m := by omega
  obtain ⟨n,⟨F⟩⟩ := Sphere.induction_map (Fintype.card_pos (α := ι)) m hp
  have hn : 0 < m^n := by positivity
  refine ⟨m*m^n,by nlinarith,dvd_mul_right _ _,F.f ∘ enumerate,
    F.cont.comp ((continuous_pi fun i => coord ((Fintype.equivFin ι).symm i)).subtype_mk _),?_⟩
  intro b x
  have he : (m*m^n) • (b • root (m*m^n)) = 0 := by
    rw [smul_comm,root_order (by positivity),smul_zero]
  change F.f (turn _ (enumerate x)) = _
  rw [F.equiv _ he,smul_comm (m^n),Sphere.root_link hp hn]
  rfl

end Katznelson
end
end

/-! ## Katznelson.Pixels -/

/-! Two complex coordinates for each quaternion. -/
section
noncomputable section
namespace Katznelson.Spin

def pixel (q : Spin) (b : Bool) : ℂ := if b then w q else z q

theorem pixel_le (q : Spin) (b : Bool) : ‖pixel q b‖ ≤ 1 := by
  cases b <;> simp [pixel] <;> nlinarith [unit q,sq_nonneg ‖z q‖,sq_nonneg ‖w q‖]

theorem large_pixel (q : Spin) : ∃ b, 1/2 ≤ ‖pixel q b‖ := by
  by_cases h : 1/2 ≤ ‖z q‖
  · exact ⟨false,h⟩
  refine ⟨true,?_⟩
  change 1/2 ≤ ‖w q‖
  by_contra! hn
  nlinarith [unit q,norm_nonneg (z q),norm_nonneg (w q)]

theorem pixel_rotate (s : ℕ) (a : ℤ) (q : Spin) (b : Bool) :
    pixel (twist s a * q) b = ch a (root s) * pixel q b := by
  cases b <;> simp [pixel,twist,z_rot,w_rot,ch]

theorem pixel_dist (q p : Spin) (b : Bool) :
    ‖pixel q b - pixel p b‖ ≤ dist q p := by
  have he : joinQ (z q - z p) (w q - w p) = q.val - p.val := by
    ext <;> rfl
  have hs := joinQ_norm (z q - z p) (w q - w p)
  rw [he,← dist_eq_norm] at hs
  change _ ≤ dist q.val p.val
  cases b <;> simp only [pixel,Bool.false_eq_true,↓reduceIte] <;>
    nlinarith [sq_nonneg ‖z q-z p‖,sq_nonneg ‖w q-w p‖,dist_nonneg (x := q.val) (y := p.val)]

end Katznelson.Spin
end
end

/-! ## Katznelson.Radial -/

/-! Quantitative radial projection, in the sup norm. -/
section
noncomputable section
namespace Katznelson
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def radial (x : E) (hx : x ≠ 0) : Metric.sphere (0:E) 1 :=
  ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Complex.norm_real,
      Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

theorem radial_back (x : E) (hx : x ≠ 0) :
    (‖x‖:ℂ) • (radial x hx).val = x := by
  simp [radial,smul_smul,hx]

theorem radial_dist (x y : E) (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖x‖ * dist (radial y hy) (radial x hx) ≤ 2 * ‖y-x‖ := by
  let a := (radial y hy).val
  let b := (radial x hx).val
  have ha : ‖a‖ = 1 := by simp [a]
  change ‖x‖ * dist a b ≤ _
  rw [dist_eq_norm]
  have he : ‖x‖ * ‖a-b‖ = ‖(‖x‖:ℂ) • (a-b)‖ := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  rw [he,smul_sub,show (‖x‖:ℂ) • b = x from radial_back x hx]
  have he' : (‖x‖:ℂ) • a - x = (↑(‖x‖-‖y‖) : ℂ) • a + (y-x) := by
    rw [Complex.ofReal_sub,sub_smul,show (‖y‖:ℂ) • a = y from radial_back y hy,sub_add_sub_cancel]
  rw [he']
  apply (norm_add_le _ _).trans
  rw [norm_smul,ha,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  linarith [abs_norm_sub_norm_le y x]

end Katznelson
end
end

/-! ## Katznelson.Euclidean -/

/-! Change from sup-sphere coordinates to Euclidean unit-vector
coordinates. -/
section
noncomputable section
namespace Katznelson
open Finset

abbrev Shell (ι : Type) [Fintype ι] := Metric.sphere (0 : ι → ℂ) 1

variable {ι : Type} [Fintype ι]

def size (x : Shell ι) := ∑ i, ‖x.val i‖^2

theorem size_pos (x : Shell ι) : 0 < size x := by
  have hne : x.val ≠ 0 := ne_zero_of_mem_unit_sphere x
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ i,pow_pos (norm_pos_iff.mpr hi) _⟩

def euclid (x : Shell ι) : UnitVector ι :=
  ⟨fun i => x.val i / (Real.sqrt (size x) : ℂ),by
    simp only [norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),div_pow,
      Real.sq_sqrt (size_pos x).le,← sum_div]
    exact div_self (size_pos x).ne'⟩

theorem euclid_cont : Continuous (@euclid ι _) := by
  have hc : Continuous (@size ι _) :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).norm.pow 2
  exact (continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).div
    (Complex.continuous_ofReal.comp hc.sqrt)
    (fun x => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (size_pos x)).ne')).subtype_mk _

theorem spun_ne (s : ℕ) (b : ℤ) {x : ι → ℂ} (hx : x ≠ 0) :
    ch b (root s) • x ≠ 0 := by
  have he : ‖ch b (root s) • x‖ = ‖x‖ := by rw [norm_smul,ch_norm,one_mul]
  exact norm_ne_zero_iff.mp (he.symm ▸ norm_ne_zero_iff.mpr hx)

theorem euclid_radial (s : ℕ) (b : ℤ) (x : ι → ℂ) (hx : x ≠ 0) :
    euclid (radial _ (spun_ne s b hx)) =
      UnitVector.turn (b • root s) (euclid (radial x hx)) := by
  have he (i : ι) : (radial _ (spun_ne s b hx)).val i =
      ch b (root s) * (radial x hx).val i := by
    unfold radial
    simp only [norm_smul,ch_norm,one_mul,Pi.smul_apply,smul_eq_mul]
    ring
  have hs : size (radial _ (spun_ne s b hx)) = size (radial x hx) := by
    simp [size,he]
  apply Subtype.ext
  funext i
  simp only [euclid,UnitVector.turn,hs,he]
  simp only [ch,one_smul,mul_div_assoc]

end Katznelson
end
end

/-! ## Katznelson.Reducer -/

/-! The uniform finite-dimensional reduction used for both random
table values and the assembly of local formulas. -/
section
noncomputable section
namespace Katznelson
open Spin

structure Reducer (ι : Type) [Fintype ι] (m : ℕ) (ε : ℝ) where
  s : ℕ
  order : 2 ≤ s
  tol : ℝ
  pos : 0 < tol
  g : (ι → ℂ) → Spin
  ok : ∀ (b : ℤ) (x y : ι → ℂ), x ≠ 0 → y ≠ 0 →
    (∀ i, ‖y i - ch b (root s) * x i‖ ≤ tol * ‖x‖) →
    dist (g y) (twist m b * g x) < ε

theorem reducer (ι : Type) [Fintype ι] [Nonempty ι] {m : ℕ} (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) : Nonempty (Reducer ι m ε) := by
  classical
  obtain ⟨s,hs,_,f,hf,he⟩ := finite_sphere ι hm
  have hc : UniformContinuous (f ∘ euclid) :=
    CompactSpace.uniformContinuous_of_continuous (hf.comp euclid_cont)
  obtain ⟨ρ,hρ,hco⟩ := Metric.uniformContinuous_iff.mp hc ε hε
  let g (x : ι → ℂ) := if h : x ≠ 0 then f (euclid (radial x h)) else 1
  refine ⟨⟨s,hs,ρ/4,by positivity,g,fun b x y hx hy hb => ?_⟩⟩
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have ht : ‖y - ch b (root s) • x‖ ≤ ρ/4 * ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr hb
  have hr := radial_dist _ _ (spun_ne s b hx) hy
  rw [norm_smul,ch_norm,one_mul] at hr
  have hdist : dist (radial y hy) (radial _ (spun_ne s b hx)) < ρ := by
    apply lt_of_mul_lt_mul_left _ hp.le
    nlinarith
  have heq := hco hdist
  simp only [Function.comp_apply] at heq
  rw [euclid_radial s b x hx,he] at heq
  simpa only [g,dite_eq_left hx,dite_eq_left hy] using heq

end Katznelson
end
end

/-! ## Katznelson.Blend -/

/-! A finite patching lemma. A formula need only be controlled on
pairs of points where both of its weights are positive. -/
section
noncomputable section
namespace Katznelson
open Spin
variable {ι : Type}

def Peaked (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ ∃ i, w i = 1

def blendVec (w : ι → ℝ) (F : ι → Spin) (i : ι × Bool) : ℂ :=
  (w i.1:ℂ) * pixel (F i.1) i.2

theorem Peaked.lower [Fintype ι] {w : ι → ℝ} (h : Peaked w) (F : ι → Spin) :
    1/2 ≤ ‖blendVec w F‖ := by
  obtain ⟨j,hj⟩ := h.2
  obtain ⟨b,hb⟩ := large_pixel (F j)
  apply le_trans _ (norm_le_pi_norm _ (j,b))
  simpa [blendVec,hj] using hb

theorem weight_change (r t : ℝ) (q : Spin) (b : Bool) :
    ‖(t:ℂ) * pixel q b - (r:ℂ) * pixel q b‖ ≤ |t-r| := by
  rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (pixel_le _ _)

theorem weighted_pixel {r t ρ : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hr' : r ≤ 1)
    (hρ : 0 < ρ) (he : |t-r| ≤ ρ) {p q : Spin} (b : Bool)
    (h : 0 < r → 0 < t → dist q p ≤ ρ) :
    ‖(t:ℂ) * pixel q b - (r:ℂ) * pixel p b‖ ≤ 2*ρ := by
  rcases eq_or_lt_of_le hr with h₀|h₀
  · subst r
    simpa using (weight_change 0 t q b).trans (he.trans (by linarith : ρ ≤ 2 * ρ))
  rcases eq_or_lt_of_le ht with h₁|h₁
  · subst t
    simpa using (weight_change r 0 p b).trans (he.trans (by linarith : ρ ≤ 2 * ρ))
  apply (norm_sub_le_norm_sub_add_norm_sub _ ((r:ℂ) * pixel q b) _).trans
  rw [two_mul,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr]
  exact add_le_add ((weight_change r t q b).trans he)
    ((mul_le_of_le_one_left (norm_nonneg _) hr').trans ((pixel_dist _ _ _).trans (h h₀ h₁)))

structure Blender (ι : Type) (m : ℕ) (ε : ℝ) where
  s : ℕ
  order : 2 ≤ s
  tol : ℝ
  pos : 0 < tol
  g : (ι → ℝ) → (ι → Spin) → Spin
  ok : ∀ (a : ℤ) (w v : ι → ℝ) (F G : ι → Spin), Peaked w → Peaked v →
    (∀ i, |v i - w i| ≤ tol) →
    (∀ i, 0 < w i → 0 < v i → dist (G i) (twist s a * F i) ≤ tol) →
    dist (g v G) (twist m a * g w F) ≤ ε

theorem blender (ι : Type) [Fintype ι] [Nonempty ι] {m : ℕ} (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) : Nonempty (Blender ι m ε) := by
  obtain ⟨R⟩ := reducer (ι × Bool) hm hε
  have ht := R.pos
  refine ⟨⟨R.s,R.order,R.tol/4,by positivity,fun w F => R.g (blendVec w F),?_⟩⟩
  intro a w v F G hw hv hweight h
  have hl := hw.lower F
  have hl' := hv.lower G
  refine (R.ok a _ _ (norm_pos_iff.mp (by linarith)) (norm_pos_iff.mp (by linarith)) ?_).le
  rintro ⟨i,b⟩
  have he := weighted_pixel (hw.1 i).1 (hv.1 i).1 (hw.1 i).2 (by positivity)
    (hweight i) b (h i)
  rw [pixel_rotate,mul_left_comm (w i:ℂ)] at he
  exact he.trans (by nlinarith)

end Katznelson
end
end

/-! ## Katznelson.Bump -/

/-! A two-chart cover of the phase circle. Within the overlap of the
same chart, close-to-integral displacement gives *exact* displacement
of the chosen integer. -/
section
noncomputable section
namespace Katznelson.FiniteRotation

def clamp (x : ℝ) := min 1 (max 0 x)

theorem clamp_mem (x : ℝ) : 0 ≤ clamp x ∧ clamp x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem clamp_diff (x y : ℝ) : |clamp y - clamp x| ≤ |y-x| := by
  unfold clamp
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) le_rfl)

def bias (b : Bool) : ℝ := if b then 1/2 else 0

def slot (x : ℝ) (b : Bool) := round (x - bias b)

def wt (x : ℝ) (b : Bool) := clamp (3 - 8 * |x - bias b - (slot x b:ℝ)|)

theorem wt_peak (x : ℝ) : Peaked (wt x) := by
  refine ⟨fun _ => clamp_mem _,?_⟩
  suffices ∃ b, |x - bias b - (slot x b:ℝ)| ≤ 1/4 by
    obtain ⟨b,h⟩ := this
    exact ⟨b,min_eq_left (le_max_of_le_right (by linarith))⟩
  let z := round x
  have hz : |x-(z:ℝ)| ≤ 1/2 := abs_sub_round x
  by_cases he : |x-(z:ℝ)| ≤ 1/4
  · exact ⟨false,by simpa [slot,bias,z] using he⟩
  refine ⟨true,?_⟩
  simp only [slot,bias,↓reduceIte]
  rcases lt_abs.mp (not_le.mp he) with h|h
  · apply (round_le _ z).trans
    rw [abs_le] at hz ⊢
    constructor <;> linarith
  apply (round_le _ (z-1)).trans
  push_cast
  rw [abs_le] at hz ⊢
  constructor <;> linarith

theorem wt_active {x : ℝ} {b : Bool} (h : 0 < wt x b) :
    |x - bias b - (slot x b:ℝ)| < 3/8 := by
  have he := lt_min_iff.mp h
  have hu := (lt_max_iff.mp he.2).resolve_left (lt_irrefl _)
  linarith

theorem wt_change (x y : ℝ) (b : Bool) (k : ℤ) :
    |wt y b - wt x b| ≤ 8 * |y-x-(k:ℝ)| := by
  let u := |x - bias b - (slot x b : ℝ)|
  let v := |y - bias b - (slot y b : ℝ)|
  have hv : v ≤ |y-x-(k:ℝ)| + u := by
    apply (round_le _ (slot x b + k)).trans
    push_cast
    rw [show y - bias b - ((slot x b:ℝ)+k) =
      y-x-(k:ℝ) + (x - bias b - slot x b) by ring]
    exact abs_add_le _ _
  have hu : u ≤ v + |y-x-(k:ℝ)| := by
    apply (round_le _ (slot y b - k)).trans
    push_cast
    rw [show x - bias b - ((slot y b:ℝ)-k) =
      y - bias b - slot y b - (y-x-(k:ℝ)) by ring]
    exact abs_sub _ _
  apply (clamp_diff (3-8*u) (3-8*v)).trans
  rw [abs_le]
  constructor <;> linarith

theorem slot_change {x y : ℝ} {b : Bool} {k : ℤ} (hx : 0 < wt x b) (hy : 0 < wt y b)
    (hh : |y-x-(k:ℝ)| ≤ 1/8) : slot y b = slot x b + k := by
  have hx' := abs_lt.mp (wt_active hx)
  have hy' := abs_lt.mp (wt_active hy)
  have hd := abs_le.mp hh
  have hl : ((slot x b:ℝ) + k - 1) < slot y b := by linarith
  have hu : (slot y b:ℝ) < slot x b + (k:ℝ) + 1 := by linarith
  have hl' : slot x b + k - 1 < slot y b := by exact_mod_cast hl
  have hu' : slot y b < slot x b + k + 1 := by exact_mod_cast hu
  omega

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Phase -/

/-! Bound the selected integer by combining a chart on the unit
circle with a second chart on a long circle. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
abbrev Label := Bool × Bool
variable {P : ℕ} {x y ρ ν : ℝ} {e : ℤ}

def Tracks (P : ℕ) (ν x y : ℝ) (e : ℤ) : Prop :=
  ∃ j : ℤ, |y-x-((j:ℝ)*P+(e:ℝ))| ≤ ν

def mask (P : ℕ) (x : ℝ) (b : Label) :=
  min (wt x b.1) (wt (x / P) b.2)

def pick (P : ℕ) (x : ℝ) (b : Label) : ℤ :=
  slot x b.1 - (P:ℤ) * slot (x/P) b.2

theorem mask_peak (P : ℕ) (x : ℝ) : Peaked (mask P x) := by
  obtain ⟨b,hb⟩ := (wt_peak x).2
  obtain ⟨c,hc⟩ := (wt_peak (x/P)).2
  exact ⟨fun i => ⟨le_min ((wt_peak _).1 _).1 ((wt_peak _).1 _).1,
    (min_le_left _ _).trans ((wt_peak _).1 _).2⟩,⟨b,c⟩,by simp [mask,hb,hc]⟩

theorem slot_error (x : ℝ) (b : Bool) : |x - (slot x b:ℝ)| ≤ 1 := by
  have h := abs_le.mp (abs_sub_round (x - bias b))
  unfold slot
  rw [abs_le]
  cases b <;> simp [bias] at h ⊢ <;> constructor <;> linarith

theorem pick_bound (hp : 0 < P) (x : ℝ) (b : Label) :
    |pick P x b| ≤ (P:ℤ)+1 := by
  have hp' : (0:ℝ) < P := by positivity
  have hh := mul_le_mul_of_nonneg_left (slot_error (x/P) b.2) hp'.le
  rw [← abs_of_pos hp',← abs_mul,abs_of_pos hp',mul_sub,mul_div_cancel₀ _ hp'.ne'] at hh
  have he := abs_le.mp hh
  have hf := abs_le.mp (slot_error x b.1)
  have hu : |(slot x b.1:ℝ) - P*(slot (x/P) b.2:ℝ)| ≤ (P:ℝ)+1 := by
    rw [abs_le]; constructor <;> linarith
  unfold pick
  exact_mod_cast hu

structure Scale (ρ : ℝ) where
  P : ℕ
  hp : 0 < P
  ν : ℝ
  hn : 0 < ν
  small : ν ≤ 1/8
  fine : 8 * ν ≤ ρ
  long : 2 ≤ ν * P

theorem scale_exists (h : 0 < ρ) : Nonempty (Scale ρ) := by
  let ν := min (1/8) (ρ/8)
  have hn : 0 < ν := by unfold ν; positivity
  obtain ⟨p,hp⟩ := exists_nat_gt (2/ν)
  have h₀ : (0:ℝ) < p := lt_trans (by positivity) hp
  rw [div_lt_iff₀ hn,mul_comm] at hp
  exact ⟨⟨p,by exact_mod_cast h₀,ν,hn,min_le_left _ _,
    by linarith [show ν ≤ ρ/8 from min_le_right _ _],hp.le⟩⟩

namespace Scale
variable (S : Scale ρ)

theorem differentials (he : |e| ≤ 1) (h : Tracks S.P S.ν x y e) :
    ∃ j : ℤ, |y-x-((j * S.P+e : ℤ):ℝ)| ≤ S.ν ∧
      |y/S.P-x/S.P-(j:ℝ)| ≤ S.ν := by
  obtain ⟨j,hj⟩ := h
  refine ⟨j,by push_cast; exact hj,?_⟩
  have hp : 0 < (S.P:ℝ) := by exact_mod_cast S.hp
  have he' : |(e:ℝ)| ≤ 1 := by exact_mod_cast he
  rw [← sub_div,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have ha := abs_le.mp he'
  have hb := abs_le.mp hj
  rw [abs_le]
  constructor <;> linarith [S.long,S.small]

theorem weight (he : |e| ≤ 1) (h : Tracks S.P S.ν x y e) (b : Label) :
    |mask S.P y b - mask S.P x b| ≤ ρ := by
  obtain ⟨j,hj,hc⟩ := S.differentials he h
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  exact max_le ((wt_change x y b.1 _).trans ((mul_le_mul_of_nonneg_left hj (by norm_num)).trans S.fine))
    ((wt_change _ _ b.2 _).trans ((mul_le_mul_of_nonneg_left hc (by norm_num)).trans S.fine))

theorem adjust (he : |e| ≤ 1) (h : Tracks S.P S.ν x y e) {b : Label}
    (hx : 0 < mask S.P x b) (hy : 0 < mask S.P y b) :
    pick S.P y b = pick S.P x b + e := by
  obtain ⟨j,hj,hc⟩ := S.differentials he h
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hy
  rw [pick,pick,slot_change h₁ h₃ (hj.trans S.small),slot_change h₂ h₄ (hc.trans S.small)]
  ring

end Scale
end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Light -/

/-! Simultaneous bounded lookup on any finite collection of axes. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset
variable {ι : Type} [Fintype ι] [Nonempty ι] {P : ℕ} {ρ : ℝ}

def light (P : ℕ) (f : ι → ℝ) (v : ι → Label) : ℝ :=
  univ.inf' univ_nonempty (fun i => mask P (f i) (v i))

theorem light_some (P : ℕ) (f : ι → ℝ) : Peaked (light P f) := by
  let i := Classical.arbitrary ι
  have h (v : ι → Label) : light P f v ≤ 1 :=
    (inf'_le _ (mem_univ i)).trans (((mask_peak _ _).1 _).2)
  refine ⟨fun v => ⟨le_inf' _ _ (fun j _ => ((mask_peak _ _).1 _).1),h v⟩,?_⟩
  choose v hv using fun i => (mask_peak P (f i)).2
  exact ⟨v,le_antisymm (h v) (le_inf' _ _ (fun j _ => (hv _).ge))⟩

theorem light_pos {f : ι → ℝ} {v : ι → Label} (h : 0 < light P f v) (i : ι) :
    0 < mask P (f i) (v i) := (lt_inf'_iff _).mp h _ (mem_univ _)

theorem light_change {f g : ι → ℝ} (v : ι → Label)
    (h : ∀ i, |mask P (g i) (v i) - mask P (f i) (v i)| ≤ ρ) :
    |light P g v - light P f v| ≤ ρ := by
  obtain ⟨i,hi,he⟩ := exists_mem_eq_inf' univ_nonempty (fun i => mask P (f i) (v i))
  obtain ⟨j,hj,hj'⟩ := exists_mem_eq_inf' univ_nonempty (fun j => mask P (g j) (v j))
  rw [abs_le,light,light,hj',he]
  have hu := inf'_le (fun i => mask P (f i) (v i)) hj
  have hv := inf'_le (fun j => mask P (g j) (v j)) hi
  rw [he] at hu
  rw [hj'] at hv
  constructor <;> linarith [(abs_le.mp (h i)).2,(abs_le.mp (h j)).1]

def ticks (P : ℕ) (f : ι → ℝ) (v : ι → Label) (i : ι) :=
  pick P (f i) (v i)

theorem tick_change (S : Scale ρ) {f g : ι → ℝ} {e : ι → ℤ} {v : ι → Label}
    (he : ∀ i, |e i| ≤ 1) (h : ∀ i, Tracks S.P S.ν (f i) (g i) (e i))
    (hf : 0 < light S.P f v) (hg : 0 < light S.P g v) (i : ι) :
    ticks S.P g v i = ticks S.P f v i + e i :=
  S.adjust (he i) (h i) (light_pos hf i) (light_pos hg i)

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Shifted -/

/-! Compensate translated indices using a selected integer, which
transforms the multiplier by exactly the corresponding drift. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

theorem spin_left (a b c : Spin) : dist (a*b) (a*c) = dist b c := by
  change dist (a.val*b.val) (a.val*c.val) = dist b.val c.val
  rw [dist_eq_norm,dist_eq_norm,← mul_sub,norm_mul,Spin.norm,one_mul]

theorem spin_right (a b c : Spin) : dist (a*c) (b*c) = dist a b := by
  change dist (a.val*c.val) (b.val*c.val) = dist a.val b.val
  rw [dist_eq_norm,dist_eq_norm,← sub_mul,norm_mul,Spin.norm,mul_one]

theorem shifted {m : ℕ} {p q : Spin} {k l a b : ℤ} {ε : ℝ}
    (he : l = k + b) (hp : dist q (twist m (a-b) * p) ≤ ε) :
    dist (twist m l * q) (twist m a * (twist m k * p)) ≤ ε := by
  rw [← mul_assoc,← twist_add,show a+k = l+(a-b) by omega,
    twist_add,mul_assoc,spin_left]
  exact hp

variable {ι : Type} [Fintype ι] [Nonempty ι]
  {m : ℕ} {ε : ℝ} (B : Blender (ι → Label) m ε) (S : Scale B.tol)

def lookup (f : ι → ℝ) (F : (ι → ℤ) → Spin) : Spin :=
  B.g (light S.P f) (fun v => twist B.s (∑ i, ticks S.P f v i) * F (ticks S.P f v))

def Bounded (P : ℕ) (d : ι → ℤ) := ∀ i, |d i| ≤ (P:ℤ)+1

theorem lookup_ok (a : ℤ) (f g : ι → ℝ) (F G : (ι → ℤ) → Spin) (e : ι → ℤ)
    (he : ∀ i, |e i| ≤ 1) (ht : ∀ i, Tracks S.P S.ν (f i) (g i) (e i))
    (h : ∀ d d', Bounded S.P d → Bounded S.P d' → (∀ i, d' i = d i + e i) →
      dist (G d') (twist B.s (a - ∑ i, e i) * F d) ≤ B.tol) :
    dist (lookup B S g G) (twist m a * lookup B S f F) ≤ ε := by
  refine B.ok _ _ _ _ _ (light_some _ _) (light_some _ _) (fun v =>
    light_change v (fun i => S.weight (he i) (ht i) _)) ?_
  intro v hv hv'
  have heq := tick_change S he ht hv hv'
  have hs : (∑ i, ticks S.P g v i) = (∑ i, ticks S.P f v i) + ∑ i, e i := by
    simp_rw [heq,sum_add_distrib]
  exact shifted hs (h _ _ (fun _ => pick_bound S.hp _ _) (fun _ => pick_bound S.hp _ _) heq)

variable (C : Blender Label m ε) (T : Scale C.tol)

def inspectAt (x : ℝ) (F : ℤ → Spin) : Spin :=
  C.g (mask T.P x) (fun b => twist C.s (pick T.P x b) * F (pick T.P x b))

theorem inspect_ok (a : ℤ) (x y : ℝ) (F G : ℤ → Spin) (e : ℤ)
    (he : |e| ≤ 1) (ht : Tracks T.P T.ν x y e)
    (h : ∀ d d' : ℤ, |d| ≤ (T.P:ℤ)+1 → |d'| ≤ (T.P:ℤ)+1 → d' = d + e →
      dist (G d') (twist C.s (a - e) * F d) ≤ C.tol) :
    dist (inspectAt C T y G) (twist m a * inspectAt C T x F) ≤ ε := by
  refine C.ok _ _ _ _ _ (mask_peak _ _) (mask_peak _ _) (T.weight he ht) ?_
  intro v hv hv'
  have heq := T.adjust he ht hv hv'
  exact shifted heq (h _ _ (pick_bound T.hp _ _) (pick_bound T.hp _ _) heq)

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Layer -/

/-! Two adjacent levels suffice, even when the number of levels is
chosen after the tolerance of the final assembly operation. -/
section
noncomputable section
namespace Katznelson.FiniteRotation

def index (x : ℝ) (b : Bool) : ℤ := 2 * slot (x/2) b + if b then 1 else 0
def layer (x : ℝ) (b : Bool) := (index x b).toNat

theorem index_error {x : ℝ} {b : Bool} (h : 0 < wt (x/2) b) :
    |x - (index x b:ℝ)| < 1 := by
  have he := abs_lt.mp (wt_active h)
  unfold index
  rw [abs_lt]
  cases b <;> simp [bias] at he ⊢ <;> constructor <;> linarith

theorem layer_error {x : ℝ} {n : ℕ} {b : Bool}
    (hx : 0 ≤ x) (hx' : x ≤ n) (h : 0 < wt (x/2) b) :
    layer x b ≤ n ∧ |x - (layer x b:ℝ)| < 1 := by
  have he := abs_lt.mp (index_error h)
  have h₁ : (-1:ℝ) < index x b := by linarith
  have h₂ : (index x b:ℝ) < (n:ℝ)+1 := by linarith
  have ha : (-1:ℤ) < index x b := by exact_mod_cast h₁
  have hb : index x b < (n:ℤ)+1 := by exact_mod_cast h₂
  unfold layer
  refine ⟨by omega,?_⟩
  have hcast : ((index x b).toNat:ℝ) = (index x b:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ index x b)
  rw [hcast]
  exact index_error h

def speed (ρ : ℝ) := min (1/4) (ρ/4)

theorem speed_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < speed ρ := by
  unfold speed
  positivity

theorem layer_change {x y ρ : ℝ} (h : |y-x| ≤ speed ρ) (b : Bool) :
    |wt (y/2) b - wt (x/2) b| ≤ ρ := by
  have ht := wt_change (x/2) (y/2) b 0
  rw [Int.cast_zero,sub_zero,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
  linarith [(le_min_iff.mp h).2]

theorem layer_same {x y ρ : ℝ} {b : Bool} (h : |y-x| ≤ speed ρ)
    (hx : 0 < wt (x/2) b) (hy : 0 < wt (y/2) b) : layer y b = layer x b := by
  have he : |y/2-x/2-((0:ℤ):ℝ)| ≤ 1/8 := by
    rw [Int.cast_zero,sub_zero,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [(le_min_iff.mp h).1]
  rw [layer,layer,index,index,slot_change hx hy he,add_zero]

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Pulse -/

/-! The bookkeeping for translation of the array indices. An elementary
move has either one leading axis or no leading axis. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset
variable {n : ℕ}

abbrev Move (n : ℕ) := Option (Fin n)

def lead (a : Move n) (i : Fin n) : ℤ := if a = some i then 1 else 0
def mult (a : Move n) : ℤ := if a = none then 0 else 1
def early (a : Move n) (k : ℕ) (i : Fin n) : ℤ :=
  if i.val < k then lead a i else 0
def current (a : Move n) (k : ℕ) : ℤ :=
  if hk : k < n then lead a ⟨k,hk⟩ else 0
def later (a : Move n) (k : ℕ) : ℤ :=
  match a with
  | none => 0
  | some i => if k < i.val then 1 else 0

theorem lead_bound (a : Move n) (i : Fin n) : |lead a i| ≤ 1 := by
  unfold lead
  split <;> simp

theorem early_bound (a : Move n) (k : ℕ) (i : Fin n) : |early a k i| ≤ 1 := by
  unfold early
  split
  · exact lead_bound _ _
  simp

theorem current_bound (a : Move n) (k : ℕ) : |current a k| ≤ 1 := by
  unfold current
  split
  · exact lead_bound _ _
  simp

theorem split_pulse (a : Move n) (k : ℕ) :
    mult a - current a k - ∑ i, early a k i = later a k := by
  cases a with
  | none =>
    simp [mult,current,early,lead,later]
  | some i =>
    have he : ∑ j, early (some i) k j = if i.val < k then (1:ℤ) else 0 := by
      rw [sum_eq_single i]
      · simp [early,lead]
      · intro j _ hji
        simp [early,lead,Ne.symm hji]
      simp
    rw [he]
    simp only [mult,current,later,lead,Option.some.injEq,Fin.ext_iff]
    split_ifs <;> simp_all <;> omega

def combine (k : ℕ) (c : ℤ) (d : Fin n → ℤ) (i : Fin n) : ℤ :=
  if i.val < k then d i else if i.val = k then c else 0

theorem combine_shift {a : Move n} {k : ℕ} {c c' : ℤ} {d d' : Fin n → ℤ}
    (hc : c' = c + current a k) (hd : ∀ i, d' i = d i + early a k i)
    (i : Fin n) (hi : i.val ≤ k) :
    combine k c' d' i = combine k c d i + lead a i := by
  rcases lt_or_eq_of_le hi with h|h
  · simp [combine,h,hd,early]
  subst k
  simp [combine,hc,current]

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Rows -/

/-! Specifications of a row address. A test at i reads only a prefix
of the X coordinates and exactly the i-th Y multiplier. Row count
and output dimension are independent parameters. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

structure Rows (n M s : ℕ) where
  D : Fin M → Type
  add : ∀ l, AddCommGroup (D l)
  fd : ∀ l, Fintype (D l)
  cheap : ∀ l, Fintype.card (D l) ≤ M^(12*n)
  push : Fin n → ∀ l, D l
  K : Type
  fk : Fintype K
  key : Fin n → (∀ l, D l) → (Fin n → ℤ) → Fin M → K
  c : Fin n → (∀ l, D l) → Fin M → ℂ
  unit : ∀ i x l, ‖c i x l‖ = 1
  stable : ∀ i x y d l, x l = y l → key i x d l = key i y d l ∧ c i x l = c i y l
  translate : ∀ i j x d d', (∀ a : Fin n, a.val ≤ i.val →
      d' a = d a + lead (some j) a) →
    ∀ l, key i (x+push j) d' l = key i x d l
  phase : ∀ i j x l, ‖c i (x + push j) l -
      ch (later (some j) i.val) (root s) * c i x l‖ ≤ 1/(M:ℝ)
  p : Fin M → Fin n → ℕ
  large : ∀ l i, M^2 < p l i
  addr : ∀ l i, D l →+ ZMod (p l i)
  increment : ∀ l i j, addr l i (push j l) = (lead (some j) i : ℤ)
  read : ∀ k i x y d d' l l', key k x d l = key i y d' l' →
    l = l' ∧ k = i ∧ ∀ j : Fin n, j.val ≤ k.val →
      addr l j (x l) - (d j:ℤ) = addr l j (y l) - (d' j:ℤ)

attribute [instance] Rows.add Rows.fd Rows.fk

namespace Rows
variable {n M s : ℕ} (H : Rows n M s)
abbrev V := ∀ l, H.D l
abbrev Seed (P : ℕ) := Ink (H.K × Fin P)
variable {P : ℕ}

def vec (z : H.Seed P) (i : Fin n) (x : H.V) (d : Fin n → ℤ) (q : Fin P) :=
  probe z (fun l => (H.key i x d l,q)) (H.c i x)

theorem translated (z : H.Seed P) (i j : Fin n) (x : H.V) (d d' : Fin n → ℤ)
    (h : ∀ a : Fin n, a.val ≤ i.val → d' a = d a + lead (some j) a) (q : Fin P) :
    ‖H.vec z i (x+H.push j) d' q -
      ch (later (some j) i.val) (root s) * H.vec z i x d q‖ ≤ 8 := by
  simp only [vec,probe]
  rw [mul_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hm := (show 0 ≤ (M:ℝ) by positivity)
  apply (sum_le_sum (g := fun _ => 1/(M:ℝ) * 4) (fun l _ => ?_)).trans
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
    rcases eq_or_lt_of_le hm with ht | ht
    · rw [← ht]; norm_num
    rw [mul_one_div,div_self ht.ne']
    norm_num
  rw [H.translate i j x d d' h l,← mul_assoc,← sub_mul,norm_mul]
  exact mul_le_mul (H.phase i j x l) (entry_bound _ _) (norm_nonneg _) (by positivity)

theorem touched (z : H.Seed P) (i : Fin n) (x y : H.V) (d : Fin n → ℤ)
    (r : Fin M) (h : ∀ l, l ≠ r → x l = y l) (q : Fin P) :
    ‖H.vec z i y d q - H.vec z i x d q‖ ≤ 8 := by
  simp only [vec,probe]
  rw [← sum_sub_distrib,sum_eq_single r]
  · apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul,H.unit,H.unit,one_mul,one_mul]
    exact (add_le_add (entry_bound _ _) (entry_bound _ _)).trans (by norm_num)
  · intro l _ hl
    obtain ⟨h₁,h₂⟩ := H.stable i x y d l (h _ hl)
    rw [h₁,h₂,sub_self]
  simp

end Rows
end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Drift -/

/-! Local drift estimates give approximate real heights. Use the
largest future profit after charging a cost per move. Paths of
length N have nonpositive profit, so no long-path duality is needed. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

def drift (d : ℕ → ℤ) (k : ℕ) := ∑ i ∈ range k, d i

@[simp] theorem drift_zero (d : ℕ → ℤ) : drift d 0 = 0 := by simp [drift]
theorem drift_succ (d : ℕ → ℤ) (k : ℕ) : drift d (k+1) = drift d k + d k :=
  sum_range_succ d k

def prepend {X : Type} (a : X) (f : ℕ → X) : ℕ → X
  | 0 => a
  | i+1 => f i

theorem drift_prepend (z : ℤ) (d : ℕ → ℤ) (k : ℕ) :
    drift (prepend z d) (k+1) = z + drift d k := by
  induction k with
  | zero => simp [drift,prepend]
  | succ k ih =>
    rw [drift_succ,ih,drift_succ,prepend,add_assoc]

variable {X : Type} {N : ℕ} {ν : ℝ} {J : X → X → ℤ → Prop}

def Travels (J : X → X → ℤ → Prop) (f : ℕ → X) (d : ℕ → ℤ) (k : ℕ) :=
  ∀ i < k, J (f i) (f (i+1)) (d i)

def Limited (J : X → X → ℤ → Prop) (N : ℕ) (ν : ℝ) :=
  ∀ f d, Travels J f d N → (drift d N:ℝ) ≤ ν * N

def profits (J : X → X → ℤ → Prop) (N : ℕ) (ν : ℝ) (x : X) : Set ℝ :=
  {v | ∃ k ≤ N, ∃ f d, f 0 = x ∧ Travels J f d k ∧ v = (drift d k:ℝ) - ν*k}

theorem zero_profit (x : X) : 0 ∈ profits J N ν x :=
  ⟨0,Nat.zero_le _,fun _ => x,fun _ => 0,rfl,by simp [Travels],by simp⟩

theorem drift_bound {d : ℕ → ℤ} {k : ℕ} (h : ∀ i < k, |d i| ≤ 1) :
    |drift d k| ≤ k := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s := range k) (f := fun i => |d i|) (g := fun _ => (1:ℤ))
    (fun i hi => h i (mem_range.mp hi))

theorem bounded_profit (x : X) (hν : 0 < ν)
    (hb : ∀ x y e, J x y e → |e| ≤ 1) : BddAbove (profits J N ν x) := by
  refine ⟨N,?_⟩
  rintro _ ⟨k,hk,f,d,_,ht,rfl⟩
  have hl := (le_abs_self _).trans (drift_bound (fun i hi => hb _ _ _ (ht i hi)))
  apply (sub_le_self _ (show 0 ≤ ν * k by positivity)).trans
  exact_mod_cast (hl.trans (Int.ofNat_le.mpr hk))

theorem travel_prepend {x y : X} {z : ℤ} (h : J x y z)
    {f : ℕ → X} {d : ℕ → ℤ} {k : ℕ} (hf : f 0 = y) (ht : Travels J f d k) :
    Travels J (prepend x f) (prepend z d) (k+1) := by
  intro i hi
  cases i with
  | zero => simpa [prepend,hf] using h
  | succ i => exact ht i (by omega)

def potential (J : X → X → ℤ → Prop) (N : ℕ) (ν : ℝ) (x : X) :=
  -sSup (profits J N ν x)

theorem potential_lower (hN : 0 < N) (hν : 0 < ν)
    (hb : ∀ x y e, J x y e → |e| ≤ 1) (hlim : Limited J N ν)
    {x y : X} {z : ℤ} (h : J x y z) :
    (z:ℝ)-ν ≤ potential J N ν y - potential J N ν x := by
  let P := profits J N ν
  have hc {k : ℕ} (hk : k < N) {f : ℕ → X} {d : ℕ → ℤ}
      (hf : f 0 = y) (ht : Travels J f d k) :
      (drift d k:ℝ) - ν*k ≤ sSup (P x) - (z - ν) := by
    have hm : (drift (prepend z d) (k+1):ℝ) - ν*(k+1:ℕ) ∈ P x :=
      ⟨k+1,hk,_,_,rfl,travel_prepend h hf ht,rfl⟩
    have he := le_csSup (bounded_profit _ hν hb) hm
    rw [drift_prepend] at he
    push_cast at he
    change _ ≤ sSup (profits J N ν x) - _
    linarith
  have hs : sSup (P y) ≤ sSup (P x) - (z - ν) := by
    apply csSup_le ⟨0,zero_profit y⟩
    rintro _ ⟨k,hk,f,d,hf,ht,rfl⟩
    rcases eq_or_lt_of_le hk with hke|hke
    · subst k
      have he := hc hN (f := fun _ => y) (d := fun _ => 0) rfl (by simp [Travels])
      simp only [drift_zero,Int.cast_zero,Nat.cast_zero,mul_zero,sub_zero] at he
      exact (sub_nonpos.mpr (hlim _ _ ht)).trans he
    exact hc hke hf ht
  change _ ≤ -sSup (P y) - -sSup (P x)
  linarith

theorem heights (hN : 0 < N) (hν : 0 < ν) (hb : ∀ x y e, J x y e → |e| ≤ 1)
    (hs : ∀ x y e, J x y e → J y x (-e)) (hlim : Limited J N ν) :
    ∃ h : X → ℝ, ∀ x y e, J x y e → |h y - h x - (e:ℝ)| ≤ ν := by
  refine ⟨potential J N ν,fun x y e h => ?_⟩
  have hu := potential_lower hN hν hb hlim (hs x y e h)
  rw [Int.cast_neg] at hu
  rw [abs_le]
  constructor <;> linarith [potential_lower hN hν hb hlim h]

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Moves -/

/-! Encode a labeled walk using a starting vertex and one letter
per step. A reset may replace a whole row at once. -/
section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset
variable {n M s N : ℕ} (H : Rows n M s)

abbrev Letter := (Bool × Fin n) ⊕ (Σ l, H.D l)

def motion : H.Letter → H.V
  | .inl (true,i) => H.push i
  | .inl (false,i) => -H.push i
  | .inr ⟨l,u⟩ => Pi.single l u

def change (j : Fin n) : H.Letter → ℤ
  | .inl (true,i) => lead (some i) j
  | .inl (false,i) => -lead (some i) j
  | .inr _ => 0

def mark : H.Letter → Finset (Fin M)
  | .inl _ => ∅
  | .inr ⟨l,_⟩ => {l}

theorem change_one (j : Fin n) (a : H.Letter) : |H.change j a| ≤ 1 := by
  rcases a with ⟨b,i⟩|u
  · cases b <;> simpa [change] using lead_bound (some i) j
  simp [change]

theorem motion_addr (l : Fin M) (j : Fin n) (a : H.Letter) (h : l ∉ H.mark a) :
    H.addr l j (H.motion a l) = (H.change j a:ℤ) := by
  rcases a with ⟨b,i⟩|⟨r,u⟩
  · cases b <;> simp [change,motion,H.increment]
  have hr : l ≠ r := by simpa [mark] using h
  simp [motion,change,Pi.single_eq_of_ne hr]

def free (a : Fin N → H.Letter) := univ \ univ.biUnion (fun i => H.mark (a i))

theorem free_card (a : Fin N → H.Letter) : M ≤ (H.free a).card + N := by
  let A := univ.biUnion fun i => H.mark (a i)
  have h : A.card ≤ N := by
    have hh (i : Fin N) : (H.mark (a i)).card ≤ 1 := by
      rcases he : a i with ⟨b,j⟩|⟨l,u⟩ <;> simp [mark]
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s := univ) (fun i _ => hh i)
  have he : (H.free a).card + A.card = M := by
    rw [free,card_sdiff_add_card_eq_card (subset_univ A),card_univ,Fintype.card_fin]
  omega

def location (x : H.V) (a : Fin N → H.Letter) : ℕ → H.V
  | 0 => x
  | t+1 => if ht : t < N then location x a t + H.motion (a ⟨t,ht⟩) else x

end Katznelson.FiniteRotation.Rows
end
end

/-! ## Katznelson.Trace -/

/-! Reading a walk on rows untouched by resets. -/
section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset
variable {n M s N : ℕ} (H : Rows n M s)
    {f : ℕ → H.V} {d : ℕ → ℤ} {j : Fin n} {a : Fin N → H.Letter}

def Follows (j : Fin n) (f : ℕ → H.V) (d : ℕ → ℤ) (a : Fin N → H.Letter) :=
  ∀ t : Fin N, f (t.val+1) = f t + H.motion (a t) ∧ d t = H.change j (a t)

theorem located (h : H.Follows j f d a) (t : ℕ) (ht : t ≤ N) :
    H.location (f 0) a t = f t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [location,dite_eq_left (by omega : t < N),ih (by omega)]
    exact (h ⟨t,by omega⟩).1.symm

theorem reading (h : H.Follows j f d a) {l : Fin M} (hl : l ∈ H.free a)
    (t : ℕ) (ht : t ≤ N) :
    H.addr l j (f t l) = H.addr l j (f 0 l) + (drift d t:ℤ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hu : t < N := ht
    have h₀ : l ∉ H.mark (a ⟨t,hu⟩) :=
      fun he => (mem_sdiff.mp hl).2 (mem_biUnion.mpr ⟨_,mem_univ _,he⟩)
    obtain ⟨hm,hd⟩ := h ⟨t,hu⟩
    change f (t+1) = _ at hm
    change d t = _ at hd
    rw [hm,Pi.add_apply,map_add,ih hu.le,H.motion_addr _ _ _ h₀,
      drift_succ,hd,Int.cast_add,add_assoc]

theorem first_visit {d : ℕ → ℤ} (h : ∀ i < N, |d i| ≤ 1)
    (z : ℤ) (hz : 0 ≤ z) (hgt : z < drift d N) :
    ∃ t : Fin N, drift d t = z := by
  induction N with
  | zero => simp at hgt; omega
  | succ N ih =>
    rw [drift_succ] at hgt
    have hu := (abs_le.mp (h N (by omega))).2
    by_cases he : z < drift d N
    · obtain ⟨t,ht⟩ := ih (fun i hi => h i (by omega)) he
      exact ⟨t.castSucc,ht⟩
    exact ⟨Fin.last _,show drift d N = z by omega⟩

end Katznelson.FiniteRotation.Rows
end
end

/-! ## Katznelson.Avoid -/

/-! A union bound keeping all cardinality comparisons integral. -/
section
namespace Katznelson.FiniteRotation
open Finset

theorem avoid_all {A B : Type} [Fintype A] [Fintype B] [Nonempty B]
    (bad : A → Finset B) {K : ℕ} (hK : Fintype.card A ^ 2 < K)
    (hs : ∀ i, (bad i).card ^ 2 * K ≤ Fintype.card B ^ 2) :
    ∃ b : B, ∀ i, b ∉ bad i := by
  classical
  by_cases ha : Nonempty A
  case neg =>
    obtain ⟨b⟩ := (inferInstance : Nonempty B)
    exact ⟨b,fun i => (ha ⟨i⟩).elim⟩
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => (bad i).card) univ_nonempty
  by_contra! he
  have h : (univ : Finset B) ⊆ univ.biUnion bad := by
    intro b _
    obtain ⟨i,hi⟩ := he b
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  have ht := ((card_le_card h).trans card_biUnion_le).trans (sum_le_sum hi)
  simp only [card_univ,sum_const,nsmul_eq_mul] at ht
  have hp : 0 < (bad i).card := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le ht)
  have hu := Nat.pow_le_pow_left ht 2
  rw [mul_pow,mul_comm] at hu
  exact (Nat.not_lt.mpr ((hs i).trans hu))
    (Nat.mul_lt_mul_of_pos_left hK (by positivity))

end Katznelson.FiniteRotation
end

/-! ## Katznelson.Survey -/

/-! Fix all possible experiments before sampling the table.
A listing need not actually be produced by any bad walk. -/
section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset Classical

abbrev Displacements (n U : ℕ) := Fin n → Fin (2*U+1)
def decode {n U : ℕ} (d : Displacements n U) (i : Fin n) : ℤ :=
  (d i).val - (U:ℤ)

theorem decode_bound {n U : ℕ} (d : Displacements n U) (i : Fin n) : |decode d i| ≤ U := by
  unfold decode
  rw [abs_le]
  have := (d i).isLt
  omega

theorem encode {n U : ℕ} (d : Fin n → ℤ) (h : ∀ i, |d i| ≤ U) :
    ∃ e : Displacements n U, decode e = d := by
  simp only [abs_le] at h
  refine ⟨fun i => ⟨(d i + (U:ℤ)).toNat,by specialize h i; omega⟩,?_⟩
  funext i
  unfold decode
  dsimp
  specialize h i
  omega

variable {n M s N J U P : ℕ} (H : Rows n M s)

abbrev Listing (N J U : ℕ) :=
  H.V × (Fin N → H.Letter) × (Fin J → Fin N × Fin n × Displacements n U)

def seen (b : H.Listing N J U) (t : Fin J) := H.location b.1 b.2.1 (b.2.2 t).1.val

def scan (P : ℕ) (b : H.Listing N J U) (u : Fin J × Fin P) (l : Fin M) :=
  (H.key (b.2.2 u.1).2.1 (H.seen b u.1) (decode (b.2.2 u.1).2.2) l,u.2)

def amplitude (P : ℕ) (b : H.Listing N J U) (u : Fin J × Fin P) :=
  H.c (b.2.2 u.1).2.1 (H.seen b u.1)

def Readable (P : ℕ) (b : H.Listing N J U) :=
  Fresh (H.scan P b) (H.free b.2.1)

def Failed (R : ℕ) (b : H.Listing N J U) (z : H.Seed P) :=
  ∀ t : Fin J, ∀ q : Fin P,
    ‖H.vec z (b.2.2 t).2.1 (H.seen b t) (decode (b.2.2 t).2.2) q‖ ≤ R

def Clean (N J U R : ℕ) (z : H.Seed P) :=
  ∀ b : H.Listing N J U, H.Readable P b → ¬ H.Failed R b z

theorem clean_exists {R K : ℕ}
    (hm : 2*N ≤ M) (hn : (4*R+1)^2*K ≤ N/2+1)
    (hcard : Fintype.card (H.Listing N J U) ^ 2 < K^(J*P)) :
    ∃ z : H.Seed P, H.Clean N J U R z := by
  let A (b : H.Listing N J U) := (univ : Finset (H.Seed P)).filter
    fun z => H.Readable P b ∧ H.Failed R b z
  have he (b : H.Listing N J U) :
      (A b).card ^ 2 * K^(J*P) ≤ (Fintype.card (H.Seed P))^2 := by
    by_cases hb : H.Readable P b
    case neg => simp [A,hb]
    have hd : (4*R+1)^2*K ≤ (H.free b.2.1).card/2 + 1 := by
      have hu := H.free_card b.2.1
      omega
    have hw := probe_saving _ (H.amplitude P b) _ hd hb (fun _ _ => H.unit _ _ _)
      (A b) (fun _ ht u => (mem_filter.mp ht).2.2 u.1 u.2)
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hw
    convert hw using 2
    exact congrArg (fun v : Fintype (H.Seed P) => @Fintype.card (H.Seed P) v)
      (Subsingleton.elim _ _)
  obtain ⟨z,hz⟩ := avoid_all A hcard he
  exact ⟨z,fun b hb ht => hz b (mem_filter.mpr ⟨mem_univ _,hb,ht⟩)⟩

end Katznelson.FiniteRotation.Rows
end
end

/-! ## Katznelson.Visits -/

/-! A succession of disjoint drift intervals yields fresh observations. -/
section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset
variable {n M s N J U P R : ℕ}

def milestone (U : ℕ) (i : Fin J) : ℤ := ↑(i.val * (2*U+1))

theorem apart {p : ℕ} (hp : J*(2*U+1) + 2*U < p)
    {t u : Fin J} {a b : ℤ} (ha : |a| ≤ U) (hb : |b| ≤ U)
    (he : ((milestone U t - a : ℤ) : ZMod p) = ((milestone U u - b : ℤ) : ZMod p)) :
    t = u := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at he
  rw [abs_le] at ha hb
  have ht := Nat.mul_le_mul_right (2*U+1) t.isLt.le
  have hu := Nat.mul_le_mul_right (2*U+1) u.isLt.le
  unfold milestone at he
  have hf := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he (by omega)
  apply Fin.ext
  rcases lt_trichotomy t.val u.val with h|h|h
  · have hm := Nat.mul_le_mul_right (2*U+1) (show t.val+1 ≤ u.val from h)
    rw [Nat.add_mul,one_mul] at hm
    omega
  · exact h
  have hm := Nat.mul_le_mul_right (2*U+1) (show u.val+1 ≤ t.val from h)
  rw [Nat.add_mul,one_mul] at hm
  omega

variable (H : Rows n M s)

def Bad (j : Fin n) (z : H.Seed P) (U R : ℕ) (x : H.V) :=
  ∃ i : Fin n, j.val ≤ i.val ∧ ∃ d : Displacements n U, ∀ q : Fin P,
    ‖H.vec z i x (decode d) q‖ ≤ R

def Jump (j : Fin n) (z : H.Seed P) (U R : ℕ) (x y : H.V) (e : ℤ) :=
  H.Bad j z U R x ∧ H.Bad j z U R y ∧
    ∃ a : H.Letter, y = x + H.motion a ∧ e = H.change j a

variable {j : Fin n} {z : H.Seed P}

theorem jump_bound (x y : H.V) (e : ℤ) (h : H.Jump j z U R x y e) : |e| ≤ 1 := by
  obtain ⟨_,_,a,_,rfl⟩ := h
  exact H.change_one _ a

theorem jump_rev (x y : H.V) (e : ℤ) (h : H.Jump j z U R x y e) :
    H.Jump j z U R y x (-e) := by
  obtain ⟨hx,hy,a,rfl,rfl⟩ := h
  refine ⟨hy,hx,?_⟩
  rcases a with ⟨b,i⟩|⟨l,u⟩
  · refine ⟨.inl (!b,i),?_⟩
    cases b <;> simp [motion,change]
  refine ⟨.inr ⟨l,-u⟩,?_⟩
  simp [motion,change,Pi.single_neg]


theorem limited (hc : H.Clean N J U R z) {ν : ℝ}
    (hm : J*(2*U+1)+2*U ≤ M^2) (hg : (J:ℝ)*(2*U+1) ≤ ν*N)
    (j : Fin n) : Limited (H.Jump j z U R) N ν := by
  intro f d h
  by_contra! hl
  have hd : ∀ t < N, |d t| ≤ 1 := fun t ht => H.jump_bound _ _ _ (h t ht)
  have hgt : (↑(J*(2*U+1)) : ℤ) < drift d N := by
    exact_mod_cast (hg.trans_lt hl)
  choose v hv using fun t : Fin J =>
    first_visit hd (milestone U t) (by unfold milestone; positivity)
      ((Int.ofNat_le.mpr (Nat.mul_le_mul_right _ t.isLt.le)).trans_lt hgt)
  choose a ha using fun t : Fin N => (h t t.isLt).2.2
  have haf : H.Follows j f d a := ha
  choose k hk using fun t : Fin J => (h (v t) (v t).isLt).1
  choose o ho using fun t : Fin J => (hk t).2
  let b : H.Listing N J U := (f 0,a,fun t => (v t,k t,o t))
  have hs (t : Fin J) : H.seen b t = f (v t) := H.located haf _ (v t).isLt.le
  apply hc b
  · rintro ⟨t,q⟩ ⟨u,q'⟩ l l' hfree he
    change (H.key (k t) (H.seen b t) (decode (o t)) l,q) =
      (H.key (k u) (H.seen b u) (decode (o u)) l',q') at he
    rw [hs,hs] at he
    obtain ⟨he₁,rfl⟩ := Prod.mk.inj he
    obtain ⟨rfl,_,hr⟩ := H.read _ _ _ _ _ _ _ _ he₁
    have hu := hr j (hk t).1
    rw [H.reading haf hfree _ (v t).isLt.le,H.reading haf hfree _ (v u).isLt.le,
      hv,hv,add_sub_assoc,add_sub_assoc] at hu
    have ht := apart (hm.trans_lt (H.large l j)) (decode_bound (o t) j)
      (decode_bound (o u) j) (t := t) (u := u)
      (by simp only [Int.cast_sub]; exact add_left_cancel hu)
    exact ⟨Prod.ext ht rfl,rfl⟩
  intro t q
  rw [hs]
  exact ho t q

end Katznelson.FiniteRotation.Rows
end
end

/-! ## Katznelson.Dim -/

/-! The level field. Instead of a shortest-path metric, thicken
small-vector tests by eight per step and enlarge the label range
by one. This produces an integer-valued 1-Lipschitz envelope. -/
section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset
variable {n M s N J U P R : ℕ}

open Classical
variable (H : Rows n M s) {B D L : ℕ} {z : H.Seed P} {x y : H.V} {a : Move n}

def Step (x y : H.V) (a : Move n) : Prop :=
  match a with
  | some j => y = x + H.push j
  | none => ∃ l : Fin M, ∀ r, r ≠ l → x r = y r

theorem step_letter (h : H.Step x y a) (i : Fin n) :
    ∃ l : H.Letter, y = x + H.motion l ∧ lead a i = H.change i l := by
  cases a with
  | some j => exact ⟨.inl (true,j),h,rfl⟩
  | none =>
    obtain ⟨l,hl⟩ := h
    refine ⟨.inr ⟨l,y l - x l⟩,?_,by simp [lead,change]⟩
    funext r
    by_cases hr : r = l
    · subst r; simp [motion]
    simp [motion,Pi.single_eq_of_ne hr,hl r hr]

theorem step_error (h : H.Step x y a) (i : Fin n) (d d' : Fin n → ℤ)
    (he : ∀ j, d' j = d j + lead a j) (q : Fin P) :
    ‖H.vec z i y d' q - ch (later a i.val) (root s) * H.vec z i x d q‖ ≤ 8 := by
  cases a with
  | some j =>
    rw [show y = x + H.push j from h]
    exact H.translated z _ _ _ _ _ (fun t _ => he t) q
  | none =>
    obtain ⟨l,hl⟩ := h
    have hd : d' = d := funext fun j => by simpa [lead] using he j
    rw [hd,later,ch_0,one_mul]
    exact H.touched _ _ _ _ _ _ hl q

def Dim (z : H.Seed P) (D L : ℕ) (x : H.V) (i : Fin n) (h : ℕ) :=
  ∃ d : Fin n → ℤ, (∀ j, |d j| ≤ (D:ℤ)+h) ∧
    ∀ q : Fin P, ‖H.vec z i x d q‖ ≤ (L:ℝ)+8*h

theorem step_norm (h : H.Step x y a) (i : Fin n) (d d' : Fin n → ℤ)
    (he : ∀ j, d' j = d j + lead a j) (q : Fin P) :
    |‖H.vec z i y d' q‖ - ‖H.vec z i x d q‖| ≤ 8 := by
  have hh := (abs_norm_sub_norm_le _ _).trans (H.step_error (z := z) h i d d' he q)
  rwa [norm_mul,ch_norm,one_mul] at hh

theorem dim_next {i : Fin n} {u : ℕ} (h : H.Step x y a) (hx : H.Dim z D L x i u) :
    H.Dim z D L y i (u+1) := by
  obtain ⟨d,hd,he⟩ := hx
  refine ⟨fun j => d j + lead a j,fun j => ?_,fun q => ?_⟩
  · apply (abs_add_le _ _).trans
    rw [Nat.cast_add,Nat.cast_one,← add_assoc]
    exact add_le_add (hd j) (lead_bound a j)
  have hh := (abs_le.mp (H.step_norm (z := z) h i d (fun j => d j + lead a j)
    (fun _ => rfl) q)).2
  push_cast
  linarith [he q]

theorem dim_prev {i : Fin n} {u : ℕ} (h : H.Step x y a) (hy : H.Dim z D L y i u) :
    H.Dim z D L x i (u+1) := by
  obtain ⟨d,hd,he⟩ := hy
  refine ⟨fun j => d j - lead a j,fun j => ?_,fun q => ?_⟩
  · apply (abs_sub _ _).trans
    rw [Nat.cast_add,Nat.cast_one,← add_assoc]
    exact add_le_add (hd j) (lead_bound a j)
  have hh := (abs_le.mp (H.step_norm (z := z) h i (fun j => d j - lead a j) d
    (fun j => (sub_add_cancel _ _).symm) q)).1
  push_cast
  linarith [he q]

end Katznelson.FiniteRotation.Rows
end
end

/-! ## Katznelson.Score -/

/-! Integer scores for the gluing layers. -/
section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset
variable {n M s N J U P R : ℕ}

open Classical
variable (H : Rows n M s) {B D L : ℕ} {z : H.Seed P} {x y : H.V} {a : Move n}

def Scored (z : H.Seed P) (B D L : ℕ) (x : H.V) (v : ℕ) :=
  v = 0 ∨ ∃ (i : Fin n) (u : ℕ), v+u = (i.val+1)*B ∧ H.Dim z D L x i u

def scores (z : H.Seed P) (B D L : ℕ) (x : H.V) :=
  (range (n*B+1)).filter (H.Scored z B D L x)

theorem scored (z : H.Seed P) (B D L : ℕ) (x : H.V) :
    (H.scores z B D L x).Nonempty :=
  ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),Or.inl rfl⟩⟩

def score (z : H.Seed P) (B D L : ℕ) (x : H.V) :=
  (H.scores z B D L x).max' (H.scored z B D L x)

theorem score_ok (z : H.Seed P) (B D L : ℕ) (x : H.V) :
    H.score z B D L x ≤ n*B ∧ H.Scored z B D L x (H.score z B D L x) := by
  obtain ⟨hr,hs⟩ := mem_filter.mp (max'_mem _ (H.scored z B D L x))
  exact ⟨Nat.le_of_lt_succ (mem_range.mp hr),hs⟩

theorem charged {i : Fin n} {u : ℕ} (hx : H.Dim z D L x i u) (B : ℕ) :
    (i.val+1)*B ≤ H.score z B D L x + u := by
  have hb := Nat.mul_le_mul_right B (show i.val+1 ≤ n from i.isLt)
  by_cases hu : (i.val+1)*B ≤ u
  · omega
  have he : (i.val+1)*B-u ∈ H.scores z B D L x :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inr ⟨i,u,by omega,hx⟩⟩
  have hv : (i.val+1)*B-u ≤ H.score z B D L x := le_max' _ _ he
  omega

theorem score_step (z : H.Seed P) (B D L : ℕ) (h : H.Step x y a) :
    H.score z B D L y ≤ H.score z B D L x + 1 ∧
    H.score z B D L x ≤ H.score z B D L y + 1 := by
  constructor
  · rcases (H.score_ok z B D L y).2 with h₀|⟨i,u,he,hy⟩
    · omega
    have := H.charged (H.dim_prev h hy) B
    omega
  rcases (H.score_ok z B D L x).2 with h₀|⟨i,u,he,hx⟩
  · omega
  have := H.charged (H.dim_next h hx) B
  omega

def level (z : H.Seed P) (B D L : ℕ) (x : H.V) := (H.score z B D L x:ℝ)/B

theorem level_high (hb : 0 < B) : H.level z B D L x ≤ n := by
  apply (div_le_iff₀ (by positivity : (0:ℝ) < B)).mpr
  exact_mod_cast (H.score_ok z B D L x).1

theorem level_step (z : H.Seed P) (D L : ℕ) (h : H.Step x y a) (hb : 0 < B) :
    |H.level z B D L y - H.level z B D L x| ≤ 1/(B:ℝ) := by
  obtain ⟨h₁,h₂⟩ := H.score_step z B D L h
  have h₁' : (H.score z B D L y:ℝ) ≤ H.score z B D L x + (1:ℝ) := by exact_mod_cast h₁
  have h₂' : (H.score z B D L x:ℝ) ≤ H.score z B D L y + (1:ℝ) := by exact_mod_cast h₂
  rw [level,level,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < B)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_le]
  constructor <;> linarith

end Katznelson.FiniteRotation.Rows
end
end

/-! ## Katznelson.Listing -/

/-! The table is one global table even though both starts and
reset letters range over large product groups. -/
section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset
variable {n M s N J U P R : ℕ}

variable (H : Rows n M s)
theorem sizeV : Fintype.card H.V ≤ M^(12*n*M) := by
  unfold V
  rw [Fintype.card_pi,pow_mul]
  simpa using prod_le_prod (s := univ) (f := fun l => Fintype.card (H.D l))
    (g := fun _ => M^(12*n)) (fun l _ => H.cheap l)

theorem sizeL (hM : 2 ≤ M) (hn : 2*n ≤ M) : Fintype.card H.Letter ≤ M^(12*n+2) := by
  unfold Letter
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    Fintype.card_sigma]
  have hs : ∑ l, Fintype.card (H.D l) ≤ M*M^(12*n) := by
    simpa using sum_le_sum (s := univ) (g := fun _ => M^(12*n)) (fun l _ => H.cheap l)
  have hu : M ≤ M*M^(12*n) := Nat.le_mul_of_pos_right _ (by positivity)
  calc
    _ ≤ 2 * (M * M^(12*n)) := by omega
    _ ≤ M * (M * M^(12*n)) := Nat.mul_le_mul_right _ hM
    _ = M^(12*n+2) := by ring

theorem sizeListing (hM : 2 ≤ M) (hn : 2*n ≤ M) (hU : 2*U+1 ≤ M) (hN : N ≤ M)
    (hJ : J ≤ M) : Fintype.card (H.Listing N J U) ≤ M^((30*n+10)*M) := by
  have hm : 0 < M := by omega
  have hk : Fintype.card (Fin N × Fin n × Displacements n U) ≤ M^(n+2) := by
    simp only [Displacements,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    apply (Nat.mul_le_mul hN (Nat.mul_le_mul (show n ≤ M by omega)
      (Nat.pow_le_pow_left hU n))).trans
    exact le_of_eq (by ring)
  unfold Listing
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_fin]
  apply (Nat.mul_le_mul H.sizeV (Nat.mul_le_mul (Nat.pow_le_pow_left (H.sizeL hM hn) N)
    (Nat.pow_le_pow_left hk J))).trans
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right hm
  nlinarith [Nat.mul_le_mul_left (12*n+2) hN,Nat.mul_le_mul_left (n+2) hJ]


theorem counted {b C : ℕ} (hb : 2 ≤ b) (hc : 2*C ≤ b) (hc' : 0 < C)
    (hn : 2*n ≤ b) (hu : 2*U+1 ≤ b) (hj : J = b^2) (hN : N = C*J)
    (hM : M = 2*N) (hP : 12*(30*n+10)*C < P) :
    Fintype.card (H.Listing N J U) ^ 2 < b^(J*P) := by
  have hb' : b ≤ J := by rw [hj]; nlinarith
  have hj' : J ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_left _ hc'
  have hm : M ≤ b^3 := by
    rw [hM,hN,hj,← mul_assoc,show b^3=b*b^2 by ring]
    exact Nat.mul_le_mul_right _ hc
  have he := H.sizeListing (by omega) (by omega) (hu.trans (by omega)) (by omega : N ≤ M)
    (by omega : J ≤ M)
  apply lt_of_le_of_lt (Nat.pow_le_pow_left (he.trans
    (Nat.pow_le_pow_left hm _)) 2)
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_lt_pow_right hb
  rw [hM,hN]
  convert Nat.mul_lt_mul_of_pos_left hP (show 0 < J by omega) using 1
  ring

end Katznelson.FiniteRotation.Rows
end
end

/-! ## Katznelson.Guide -/

/-! Parameter order for the random table. The number of complex
probes is chosen before the norm threshold, then the row count
is allowed to grow without bound. -/
section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset
variable {n M s N J U P R : ℕ}

variable (H : Rows n M s)

def Guide (z : H.Seed P) (U R : ℕ) (ν : ℝ) :=
  ∃ g : Fin n → H.V → ℝ, ∀ i x y e, H.Jump i z U R x y e →
    |g i y - g i x - (e:ℝ)| ≤ ν

theorem guided (n U : ℕ) {ν : ℝ} (hν : 0 < ν) :
    ∃ P : ℕ, 0 < P ∧ ∀ R M₀ : ℕ, ∃ M : ℕ, M₀ ≤ M ∧ 3*n ≤ M ∧
      ∀ s : ℕ, ∀ H : Rows n M s, ∃ z : H.Seed P, H.Guide z U R ν := by
  obtain ⟨C,hC⟩ := exists_nat_gt (((2:ℝ)*U+1)/ν)
  have hc : 0 < C := by exact_mod_cast (show (0:ℝ) < C from lt_trans (by positivity) hC)
  have hc' : 2*U+1 < ν*(C:ℝ) := by rw [mul_comm ν]; exact (div_lt_iff₀ hν).mp hC
  let P := 12*(30*n+10)*C+1
  refine ⟨P,Nat.succ_pos _,fun R M₀ => ?_⟩
  let b := 2 + 2*C + 3*n + (2*U+1) + 2*(4*R+1)^2 + M₀
  let J := b^2
  let N := C*J
  let M := 2*N
  have hb : 2 ≤ b := by unfold b; omega
  have hJ : b ≤ J := by unfold J; nlinarith
  have hN : J ≤ N := Nat.le_mul_of_pos_left _ hc
  have hM : b ≤ M := by unfold M; omega
  have hu : 2*U+1 ≤ b := by unfold b; omega
  have hn : 3*n ≤ b := by unfold b; omega
  refine ⟨M,le_trans (show M₀ ≤ b by unfold b; omega) hM,hn.trans hM,fun s H => ?_⟩
  have he := H.counted (J := J) (N := N) hb (by unfold b; omega) hc (by omega)
    hu rfl rfl rfl (show 12*(30*n+10)*C < P by unfold P; omega)
  have hs : (4*R+1)^2*b ≤ N/2+1 := by
    have := Nat.mul_le_mul_right b (show 2*(4*R+1)^2 ≤ b by unfold b; omega)
    rw [mul_assoc,← sq] at this
    change 2*((4*R+1)^2*b) ≤ J at this
    omega
  obtain ⟨z,hz⟩ := H.clean_exists le_rfl hs he
  have hm : J*(2*U+1)+2*U ≤ M^2 := by
    have hu' := hu.trans (hJ.trans hN)
    unfold M
    nlinarith [Nat.mul_le_mul hN hu']
  have hg : (J:ℝ)*(2*U+1) ≤ ν*N := by
    unfold N
    rw [Nat.cast_mul,← mul_assoc,mul_comm _ (J:ℝ)]
    exact mul_le_mul_of_nonneg_left hc'.le (by positivity)
  choose g gh using fun i => heights (show 0 < N by omega) hν
    (H.jump_bound) H.jump_rev (H.limited hz hm hg i)
  exact ⟨z,g,gh⟩

end Katznelson.FiniteRotation.Rows
end
end

/-! ## Katznelson.Divide -/

/-! On the early axes the walk's heights are reliable. On the next
axis the whole selected vector is bounded away from zero. -/
section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset
variable {n M s N J U P R : ℕ}

variable (H : Rows n M s) {B D L : ℕ} {z : H.Seed P} {x y : H.V} {a : Move n}

theorem earlier (hb : 0 < B) {j : Fin n} (hx : j.val < H.level z B D L x) :
    H.Bad j z (D+n*B) (L+8*(n*B)) x := by
  have ht : j.val*B < H.score z B D L x := by
    exact_mod_cast (lt_div_iff₀ (by positivity : (0:ℝ) < B)).mp hx
  rcases (H.score_ok z B D L x).2 with h₀|⟨i,u,he,d,hd,hu⟩
  · omega
  have h₁ : j.val ≤ i.val := by
    by_contra! ha
    have := Nat.mul_le_mul_right B (show i.val+1 ≤ j.val from ha)
    omega
  have h₂ : u ≤ n*B := by
    have := Nat.mul_le_mul_right B (show i.val+1 ≤ n from i.isLt)
    omega
  obtain ⟨e,hd'⟩ := encode (U := D+n*B) d (by intro t; specialize hd t; omega)
  refine ⟨i,h₁,e,fun q => ?_⟩
  rw [hd']
  apply (hu q).trans
  push_cast
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast h₂ : (u:ℝ) ≤ n*(B:ℝ)) (by norm_num)) _

theorem lower (hb : 0 < B) {i : Fin n} (hx : H.level z B D L x < (i.val:ℝ)+1)
    (d : Fin n → ℤ) (hd : ∀ j, |d j| ≤ (D:ℤ)) :
    (L:ℝ) < ‖H.vec z i x d‖ := by
  by_contra! he
  have ht : H.score z B D L x < (i.val+1)*B := by
    exact_mod_cast (div_lt_iff₀ (by positivity : (0:ℝ) < B)).mp hx
  have hf : H.Dim z D L x i 0 :=
    ⟨d,by simpa using hd,by simpa using (pi_norm_le_iff_of_nonneg (by positivity)).mp he⟩
  have := H.charged hf B
  omega

end Katznelson.FiniteRotation.Rows
end
end

/-! ## Katznelson.Layers -/

/-! Parameter choice and the exact list of local estimates needed to
produce the rotation map. The auxiliary scale precedes the axis count. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
variable {m n : ℕ} {κ : ℝ}

structure Outer (m : ℕ) (κ : ℝ) where
  top : Blender Bool m κ
  mid : Blender Label top.s top.tol
  S : Scale mid.tol

structure Inner (O : Outer m κ) (n : ℕ) where
  core : Blender (Fin n → Label) O.mid.s O.mid.tol
  T : Scale core.tol

theorem outer_exists (hm : 2 ≤ m) (hk : 0 < κ) : Nonempty (Outer m κ) := by
  obtain ⟨U⟩ := blender Bool hm hk
  obtain ⟨V⟩ := blender Label U.order U.pos
  obtain ⟨S⟩ := scale_exists V.pos
  exact ⟨⟨U,V,S⟩⟩

theorem inner_exists (O : Outer m κ) (n : ℕ) : Nonempty (Inner O n) := by
  obtain ⟨V⟩ := blender (Fin n → Label) O.mid.order O.mid.pos
  obtain ⟨S⟩ := scale_exists V.pos
  exact ⟨⟨V,S⟩⟩

variable {O : Outer m κ}

def Inner.D (I : Inner O n) := max I.T.P O.S.P + 1

structure Layers {X : Type} (I : Inner O n) (edge : X → X → Move n → Prop) where
  level : X → ℝ
  low : ∀ x, 0 ≤ level x
  high : ∀ x, level x ≤ n
  slow : ∀ x y a, edge x y a → |level y-level x| ≤ speed O.top.tol
  height : ℕ → X → Fin n → ℝ
  aux : ℕ → X → ℝ
  raw : ℕ → X → (Fin n → ℤ) → Spin
  prev : ∀ x y a, edge x y a → ∀ k : ℕ, k ≤ n →
    |level x-k| < 1 → |level y-k| < 1 →
    ∀ i, Tracks I.T.P I.T.ν (height k x i) (height k y i) (early a k i)
  now : ∀ x y a, edge x y a → ∀ k : ℕ, k ≤ n →
    Tracks O.S.P O.S.ν (aux k x) (aux k y) (current a k)
  after : ∀ x y a, edge x y a → ∀ k : ℕ, k ≤ n →
    |level x-k| < 1 → |level y-k| < 1 →
    ∀ d d', (∀ i, |d i| ≤ (I.D:ℤ)) → (∀ i, |d' i| ≤ (I.D:ℤ)) →
      (∀ i : Fin n, i.val ≤ k → d' i = d i + lead a i) →
      dist (raw k y d') (twist I.core.s (later a k) * raw k x d) ≤ I.core.tol

variable {I : Inner O n}

theorem Inner.combine_bound (k : ℕ) {d : Fin n → ℤ} {c : ℤ}
    (hd : Bounded I.T.P d) (hc : |c| ≤ (O.S.P:ℤ)+1) (i : Fin n) :
    |combine k c d i| ≤ (I.D:ℤ) := by
  unfold combine D
  have hu := hd i
  split_ifs
  · omega
  · omega
  · rw [abs_zero]; positivity

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Assembly -/

/-! Assembling the local maps. -/
section
noncomputable section
namespace Katznelson.FiniteRotation.Layers
variable {m n : ℕ} [NeZero n] {κ : ℝ}
  {O : Outer m κ} {I : Inner O n} {X : Type}
  {edge : X → X → Move n → Prop} (L : Layers I edge)

def atLevel (k : ℕ) (x : X) :=
  inspectAt O.mid O.S (L.aux k x) fun c =>
    lookup I.core I.T (L.height k x) fun d => L.raw k x (combine k c d)

theorem level_ok {x y : X} {a : Move n} (h : edge x y a) (k : ℕ) (hk : k ≤ n)
    (hx : |L.level x-k| < 1) (hy : |L.level y-k| < 1) :
    dist (L.atLevel k y) (twist O.top.s (mult a) * L.atLevel k x) ≤ O.top.tol := by
  apply inspect_ok _ _ _ _ _ _ _ _ (current_bound a k) (L.now _ _ _ h k hk)
  intro c c' hc hc' he
  apply lookup_ok _ _ _ _ _ _ _ _ (early_bound a k) (L.prev _ _ _ h k hk hx hy)
  intro d d' hd hd' he'
  rw [split_pulse]
  exact L.after _ _ _ h k hk hx hy _ _ (Inner.combine_bound k hd hc)
    (Inner.combine_bound k hd' hc') (combine_shift he he')

def output (x : X) :=
  O.top.g (wt (L.level x/2)) (fun b => L.atLevel (layer (L.level x) b) x)

theorem output_ok {x y : X} {a : Move n} (h : edge x y a) :
    dist (L.output y) (twist m (mult a) * L.output x) ≤ κ := by
  have hs := L.slow _ _ _ h
  refine O.top.ok _ _ _ _ _ (wt_peak _) (wt_peak _) (layer_change hs) ?_
  intro b hx hy
  obtain ⟨hk,hx'⟩ := layer_error (L.low _) (L.high _) hx
  have hy' := (layer_error (L.low _) (L.high _) hy).2
  simp only [layer_same hs hx hy] at hy' ⊢
  exact L.level_ok h _ hk hx' hy'

end Katznelson.FiniteRotation.Layers
end
end

/-! ## Katznelson.Raw -/

/-! Read the part of the random table attached to a single layer. -/
section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset
variable {n M s N J U P R : ℕ}

variable {m B D L : ℕ} {ρ : ℝ} (F : Reducer (Fin P) m ρ)
    (H : Rows n M F.s) (z : H.Seed P) {x y : H.V} {a : Move n}

def trim (k : ℕ) (d : Fin n → ℤ) (i : Fin n) : ℤ := if i.val ≤ k then d i else 0
theorem trim_bound (k : ℕ) {d : Fin n → ℤ} (hd : ∀ i, |d i| ≤ (D:ℤ))
    (i : Fin n) : |trim k d i| ≤ (D:ℤ) := by
  unfold trim
  split
  · exact hd i
  simp

def raw (k : ℕ) (x : H.V) (d : Fin n → ℤ) :=
  if hk : k < n then F.g (H.vec z ⟨k,hk⟩ x (trim k d)) else 1

theorem raw_ok (hb : 0 < B) (hL : 8 ≤ F.tol * (L:ℝ)) (hρ : 0 < ρ) (h : H.Step x y a)
    (k : ℕ) (hx : |H.level z B D L x-k| < 1) (hy : |H.level z B D L y-k| < 1)
    (d d' : Fin n → ℤ) (hd : ∀ i, |d i| ≤ (D:ℤ)) (hd' : ∀ i, |d' i| ≤ (D:ℤ))
    (he : ∀ i : Fin n, i.val ≤ k → d' i = d i + lead a i) :
    dist (raw F H z k y d') (twist m (later a k) * raw F H z k x d) ≤ ρ := by
  by_cases hk : k < n
  case neg =>
    have hz : later a k = 0 := by
      cases a with
      | none => rfl
      | some j => simp [later,show ¬ k < j.val by omega]
    simpa [raw,hk,hz] using hρ.le
  let i : Fin n := ⟨k,hk⟩
  have h₁ := H.lower (z := z) (i := i) (D := D) (L := L) (x := x) hb
    (by change _ < (k:ℝ)+1; linarith [(abs_lt.mp hx).2]) _ (trim_bound k hd)
  have h₂ := H.lower (z := z) (i := i) (D := D) (L := L) (x := y) hb
    (by change _ < (k:ℝ)+1; linarith [(abs_lt.mp hy).2]) _ (trim_bound k hd')
  rw [raw,raw,dite_eq_left hk,dite_eq_left hk]
  refine (F.ok _ _ _ (norm_pos_iff.mp (lt_of_le_of_lt (by positivity) h₁))
    (norm_pos_iff.mp (lt_of_le_of_lt (by positivity) h₂)) ?_).le
  intro q
  apply le_trans _ (hL.trans (mul_le_mul_of_nonneg_left h₁.le F.pos.le))
  cases a with
  | none =>
    obtain ⟨l,hl⟩ := h
    have heq : trim k d' = trim k d := by
      funext j
      by_cases hj : j.val ≤ k
      · simp [trim,hj,he j hj,lead]
      simp [trim,hj]
    rw [heq,later,ch_0,one_mul]
    exact H.touched _ _ _ _ _ _ hl q
  | some j =>
    rw [show y = x+H.push j from h]
    apply H.translated
    intro r hr
    change r.val ≤ k at hr
    simp [trim,hr,he r hr]

end Katznelson.FiniteRotation.Rows
end
end

/-! ## Katznelson.VecLift -/

/-! A dimension-only bound for the number of coordinates required to
adjust an arbitrary rotation. This proof selects a separated list
of coordinate subgroups and then rounds in a real vector space. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

abbrev Target (d : ℕ) := Fin d → Torus
abbrev RealSpace (d : ℕ) := Fin d → ℝ

variable {d : ℕ}

def modOne (d : ℕ) : RealSpace d →+ Target d where
  toFun x i := x i
  map_zero' := funext fun i => by simp
  map_add' _ _ := funext fun i => by simp

theorem modOne_le (v : RealSpace d) : ‖modOne d v‖ ≤ ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  change ‖(v i : Torus)‖ ≤ _
  apply le_trans _ (norm_le_pi_norm v i)
  by_cases h : |v i| ≤ |(1:ℝ)| / 2
  · rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 h,Real.norm_eq_abs]
  rw [Real.norm_eq_abs]
  exact (AddCircle.norm_le_half_period 1 one_ne_zero).trans (not_le.mp h).le

theorem lift_one (u : Torus) : ∃ x : ℝ, (x : Torus) = u ∧ ‖x‖ = ‖u‖ := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective u
  exact ⟨x - round x,torus_sub_integer _ _,by simp [AddCircle.norm_eq]⟩

theorem lift_vec (u : Target d) : ∃ x : RealSpace d, modOne d x = u ∧ ‖x‖ ≤ ‖u‖ := by
  choose x hx hn using fun i => lift_one (u i)
  refine ⟨x,funext hx,(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_⟩
  rw [hn]
  exact norm_le_pi_norm u i

theorem small_cells (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∃ c : Target d → Fin n, ∀ x y, c x = c y → ‖x-y‖ < δ := by
  obtain ⟨s,_,hf,hs⟩ := (isCompact_univ (X := Target d)).finite_cover_balls (half_pos hδ)
  let := hf.fintype
  have h (x : Target d) : ∃ z : s, dist x z.val < δ / 2 := by
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨⟨y,hy⟩,hxy⟩
  choose w hw using h
  refine ⟨_,fun x => Fintype.equivFin s (w x),fun x y he => ?_⟩
  have he' := (Fintype.equivFin s).injective he
  rw [← dist_eq_norm]
  have hx := hw x
  rw [he'] at hx
  linarith [dist_triangle_right x y (w y).val,hw y]

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Round -/

/-! Controlling all real linear combinations of uniformly small
representatives modulo a closed (in fact arbitrary) subgroup. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset
variable {d : ℕ} {δ : ℝ} {S : AddSubgroup (Target d)}

def CloseTo (S : AddSubgroup (Target d)) (δ : ℝ) (x : Target d) :=
  ∃ y ∈ S, ‖x-y‖ ≤ δ

theorem round_one (v : RealSpace d) (hv : ‖v‖ ≤ δ)
    (h : ∀ n : ℤ, CloseTo S δ (n • modOne d v)) (r : ℝ) :
    CloseTo S (2 * δ) (modOne d (r • v)) := by
  obtain ⟨w,hw,h₁⟩ := h ⌊r⌋
  refine ⟨w,hw,?_⟩
  have hb : ‖modOne d ((r - (⌊r⌋:ℝ)) • v)‖ ≤ δ := by
    apply (modOne_le _).trans
    rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    exact (mul_le_of_le_one_left (norm_nonneg v) (by linarith [Int.lt_floor_add_one r])).trans hv
  rw [sub_smul,Int.cast_smul_eq_zsmul,map_sub,map_zsmul] at hb
  exact (norm_sub_le_norm_sub_add_norm_sub _ (⌊r⌋ • modOne d v) _).trans (by linarith)

theorem round_span {V : Set (RealSpace d)} (hδ : 0 < δ)
    (h : ∀ v ∈ V, ‖v‖ ≤ δ ∧ ∀ n : ℤ, CloseTo S δ (n • modOne d v))
    (v : RealSpace d) (hv : v ∈ Submodule.span ℝ V) :
    CloseTo S (d * (2 * δ)) (modOne d v) := by
  classical
  obtain ⟨b,hb,hs,hi⟩ := exists_linearIndependent ℝ V
  let := hi.finite
  let := Fintype.ofFinite b
  have hk : Fintype.card b ≤ d := by
    simpa [RealSpace,Module.finrank_pi] using hi.fintype_card_le_finrank
  rw [← hs] at hv
  obtain ⟨c,rfl⟩ := Submodule.mem_span_iff_of_fintype.mp hv
  have hc (a : b) := round_one a.val (h _ (hb a.property)).1
    (h _ (hb a.property)).2 (c a)
  unfold CloseTo at hc
  choose w hw he using hc
  refine ⟨∑ a, w a,S.sum_mem fun i _ => hw i,?_⟩
  rw [map_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun a _ => he a)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)

theorem CloseTo.shift {x t : Target d} (h : CloseTo S δ (x-t)) (ht : t ∈ S) :
    CloseTo S δ x := by
  obtain ⟨w,hw,he⟩ := h
  exact ⟨t+w,S.add_mem ht hw,by rw [← sub_sub]; exact he⟩

theorem round_sum {ι : Type} [Fintype ι] (hδ : 0 < δ)
    (u : ι → Target d) (hu : ∀ i, ∀ n : ℤ, CloseTo S δ (n • u i)) :
    CloseTo S (d * (2 * δ)) (∑ i, u i) := by
  have h (i : ι) : CloseTo S δ (u i) := by simpa using hu i 1
  unfold CloseTo at h
  choose w hw he using h
  choose v hv hn using fun i => lift_vec (u i - w i)
  have hc : ∀ a ∈ Set.range v, ‖a‖ ≤ δ ∧ ∀ n : ℤ, CloseTo S δ (n • modOne d a) := by
    rintro _ ⟨i,rfl⟩
    refine ⟨(hn i).trans (he i),fun n => ?_⟩
    obtain ⟨y,hy,ht⟩ := hu i n
    refine ⟨y - n • w i,S.sub_mem hy (S.zsmul_mem (hw i) _),?_⟩
    rw [hv,smul_sub,sub_sub_sub_cancel_right]
    exact ht
  have hr := round_span hδ hc (∑ i, v i)
    (Submodule.sum_mem _ (fun i _ => Submodule.subset_span (Set.mem_range_self _)))
  simp_rw [map_sum,hv,sum_sub_distrib] at hr
  exact hr.shift (S.sum_mem fun i _ => hw i)

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Greedy -/

/-! Packing in the torus gives a small set of coordinates that
approximates every single-axis change. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

variable {ι : Type} {d n : ℕ} {δ : ℝ}

theorem greedy (c : Target d → Fin n) (h : ∀ x y, c x = c y → ‖x-y‖ < δ)
    (G : Finset ι → AddSubgroup (Target d)) (hG : Monotone G) :
    ∃ T : Finset ι, T.card ≤ n ∧ ∀ i, ∀ x ∈ G {i}, CloseTo (G T) δ x := by
  classical
  by_contra! hn
  have build (k : ℕ) (hk : k ≤ n+1) :
      ∃ T : Finset ι, T.card ≤ k ∧ ∃ U : Finset (Fin n), U.card = k ∧
        ∀ u ∈ U, ∃ x ∈ G T, c x = u := by
    induction k with
    | zero => exact ⟨∅,by simp,∅,rfl,by simp⟩
    | succ k ih =>
      obtain ⟨T,hT,U,hU,hu⟩ := ih (by omega)
      obtain ⟨i,x,hx,he⟩ := hn T (by omega)
      have hf : c x ∉ U := by
        intro hm
        obtain ⟨y,hy,hy'⟩ := hu _ hm
        exact he ⟨y,hy,(h x y hy'.symm).le⟩
      refine ⟨insert i T,(card_insert_le _ _).trans (by omega),insert (c x) U,
        by rw [card_insert_of_notMem hf,hU],?_⟩
      intro u hum
      rcases mem_insert.mp hum with rfl | hum
      · exact ⟨x,hG (by simp : ({i} : Finset ι) ⊆ insert i T) hx,rfl⟩
      obtain ⟨y,hy,he'⟩ := hu u hum
      exact ⟨y,hG (subset_insert _ _) hy,he'⟩
  obtain ⟨_,_,U,hU,_⟩ := build (n+1) le_rfl
  have ht := card_le_univ U
  rw [hU,Fintype.card_fin] at ht
  omega

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Adjust -/

/-! Uniformly few coordinate changes suffice for any given torus test. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

variable {ι : Type} {A : ι → Type} [∀ i, AddCommGroup (A i)]

def supported (A : ι → Type) [∀ i, AddCommGroup (A i)] (T : Finset ι) :
    AddSubgroup (∀ i, A i) where
  carrier := {x | ∀ i ∉ T, x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    rw [Pi.add_apply,hx i hi,hy i hi,zero_add]
  neg_mem' := by
    intro x hx i hi
    rw [Pi.neg_apply,hx i hi,neg_zero]

theorem supported_mono (A : ι → Type) [∀ i, AddCommGroup (A i)] :
    Monotone (supported A) :=
  fun _ _ h _ hx i hi => hx i (fun he => hi (h he))

/-- A uniform version of the finite-rotation reset bound. The same
set T of axes works simultaneously for all vectors v. -/
theorem adjust (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ L : ℕ, ∀ {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, AddCommGroup (A i)]
      (γ : (∀ i, A i) →+ Target d), ∃ T : Finset ι, T.card ≤ L ∧
        ∀ v, ∃ w ∈ supported A T, ‖γ (v-w)‖ < η := by
  classical
  let δ := η / (2*d+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨L,c,hc⟩ := small_cells d hδ
  refine ⟨L,?_⟩
  intro ι _ A _ γ
  let G (T : Finset ι) := (supported A T).map γ
  obtain ⟨T,hT,ht⟩ := greedy c hc G (fun _ _ h => AddSubgroup.map_mono (supported_mono A h))
  refine ⟨T,hT,fun v => ?_⟩
  let u (i : ι) := γ (Pi.single i (v i))
  have hu (i : ι) : u i ∈ G {i} := by
    refine AddSubgroup.mem_map.mpr ⟨Pi.single i (v i),?_,rfl⟩
    intro j hj
    exact Pi.single_eq_of_ne (by simpa using hj) _
  obtain ⟨y,hy,he⟩ := round_sum hδ u
    (fun i n => ht i _ ((G {i}).zsmul_mem (hu i) n))
  obtain ⟨w,hw,rfl⟩ := AddSubgroup.mem_map.mp hy
  refine ⟨w,hw,?_⟩
  unfold u at he
  rw [← map_sum,univ_sum_single] at he
  rw [map_sub]
  apply he.trans_lt
  have hmul : δ * (2*d+1) = η := div_mul_cancel₀ _ (by positivity)
  linarith

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Axis -/

/-! The auxiliary component of a main step. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset
variable {n r d : ℕ}

structure Axis (n r : ℕ) where
  lead : Fin n
  rest : Finset (Fin n)
  skip : lead ∉ rest
  size : rest.card = r

def Axis.delta {W : Type} [AddCommGroup W] (p : Axis n r) (w : Fin n → W) :=
  ∑ b ∈ p.rest, (w p.lead - w b)

theorem cluster (d r : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, 0 < n ∧ ∀ w : Fin n → Target d, ∃ p : Axis n r, ‖p.delta w‖ < η := by
  classical
  let δ := η / ((r:ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨L,c,hc⟩ := small_cells d hd
  let n := L*r+1
  refine ⟨n,Nat.succ_pos _,fun w => ?_⟩
  obtain ⟨a,ha⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (c ∘ w)
    (n := r) (by simp [n])
  let U := univ.filter fun i => (c ∘ w) i = a
  change r < U.card at ha
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < U.card from Nat.zero_le _ |>.trans_lt ha)
  have hu : r ≤ (U.erase b).card := by rw [card_erase_of_mem hb]; omega
  obtain ⟨J,hJ,hcard⟩ := exists_subset_card_eq hu
  refine ⟨⟨b,J,fun h => notMem_erase b U (hJ h),hcard⟩,?_⟩
  change ‖∑ j ∈ J, (w b - w j)‖ < η
  apply (norm_sum_le _ _).trans_lt
  apply (sum_le_sum (g := fun _ => δ) (fun i hi => ?_)).trans_lt
  · rw [sum_const,hcard,nsmul_eq_mul]
    have he : δ * ((r:ℝ)+1) = η := div_mul_cancel₀ _ (by positivity)
    linarith
  exact (hc _ _ ((mem_filter.mp hb).2.trans
    (mem_filter.mp (mem_erase.mp (hJ hi)).2).2.symm)).le

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Steps -/

/-! The small-step conclusion, independently of the choice of the
main moves on the resettable part of the group. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset
variable {n r d L : ℕ} {ι : Type} {A : ι → Type} [∀ i, AddCommGroup (A i)]
  {W : Type} [AddCommGroup W]

def Steps (L : ℕ) (v : Fin n → (∀ i, A i)) (w : Fin n → W) (r : ℕ) :
    Set ((∀ i, A i) × W) :=
  {e | ∃ (p : Axis n r) (T : Finset ι) (u : ∀ i, A i),
    T.card ≤ L ∧ u ∈ supported A T ∧ e = (v p.lead - u, p.delta w)}

def Passes {G : Type} [AddCommGroup G] (d : ℕ) (η : ℝ) (E : Set G) :=
  ∀ γ : G →+ Target d, ∃ e ∈ E, ‖γ e‖ < η

theorem steps_pass (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ L : ℕ, ∀ r : ℕ, ∃ n : ℕ, 0 < n ∧
    ∀ {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, AddCommGroup (A i)]
      {W : Type} [AddCommGroup W] (v : Fin n → (∀ i, A i)) (w : Fin n → W),
      Passes d η (Steps L v w r) := by
  obtain ⟨L,hL⟩ := adjust d (half_pos hη)
  refine ⟨L,fun r => ?_⟩
  obtain ⟨n,hn,h⟩ := cluster d r (half_pos hη)
  refine ⟨n,hn,?_⟩
  intro ι _ A _ W _ v w γ
  let α := γ.comp (AddMonoidHom.inl (∀ i, A i) W)
  let β := γ.comp (AddMonoidHom.inr (∀ i, A i) W)
  obtain ⟨p,hp⟩ := h (fun i => β (w i))
  obtain ⟨T,hT,hu⟩ := hL α
  obtain ⟨u,hu,hv⟩ := hu (v p.lead)
  refine ⟨_,⟨p,T,u,hT,hu,rfl⟩,?_⟩
  have hw : ‖β (p.delta w)‖ < η / 2 := by
    unfold Axis.delta at *
    rw [map_sum]
    simp_rw [map_sub]
    exact hp
  have hγ (x y) : γ (x,y) = α x + β y := by
    change γ (x,y) = γ (x,0) + γ (0,y)
    rw [← map_add]; simp
  rw [hγ]
  exact (norm_add_le _ _).trans_lt (by linarith)

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Board -/

/-! Reduction from the finite rotation input to control of elementary
moves: one for each ordered axis and one for each row change. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset Spin

def FiniteInput (m d : ℕ) (η δ : ℝ) : Prop :=
  ∃ Q : ℕ, 2 ≤ Q ∧ ∃ (E : Set (ZMod Q)) (f : ZMod Q → Spin),
    0 ∉ E ∧ Passes d η E ∧ ∀ e ∈ E, ∀ x, dist (f (x+e)) (rot (root m) * f x) < δ

variable {ι : Type} {A : ι → Type} [∀ i, AddCommGroup (A i)]
  {W : Type} [AddCommGroup W] {κ : ℝ}

def SmallReset (f : ((∀ i, A i) × W) → Spin) (κ : ℝ) : Prop :=
  ∀ (i : ι) (x : (∀ i, A i) × W) (u : ∀ i, A i), u ∈ supported A {i} →
    dist (f (x+(u,0))) (f x) ≤ κ

theorem SmallReset.bound {f : ((∀ i, A i) × W) → Spin} (h : SmallReset f κ)
    (T : Finset ι) (x : (∀ i, A i) × W) (u : ∀ i, A i) (hu : u ∈ supported A T) :
    dist (f (x+(u,0))) (f x) ≤ T.card * κ := by
  classical
  induction T using Finset.induction_on generalizing u with
  | empty =>
    have he : u = 0 := funext fun i => hu i (by simp)
    rw [he,show ((0 : (∀ i, A i)), (0:W)) = 0 from rfl,add_zero,dist_self]
    simp
  | @insert a T ha ih =>
    let b : ∀ i, A i := Pi.single a (u a)
    have hb : b ∈ supported A {a} := fun j hj => Pi.single_eq_of_ne (by simpa using hj) _
    have he : u-b ∈ supported A T := by
      intro j hj
      by_cases he : j = a
      · subst j; simp [b]
      rw [Pi.sub_apply,hu j (by simp [hj,he]),hb j (by simp [he]),sub_zero]
    have hw := h a (x+(u-b,0)) b hb
    have heq : ((u-b,0): (∀ i, A i) × W) + (b,0) = (u,0) :=
      Prod.ext (sub_add_cancel _ _) (zero_add _)
    rw [add_assoc,heq] at hw
    rw [card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ κ]
    exact (dist_triangle _ (f (x+(u-b,0))) _).trans (add_le_add hw (ih (u-b) he))

structure Board (m n r : ℕ) (κ : ℝ) where
  I : Type
  fi : Fintype I
  D : I → Type
  ad : ∀ i, AddCommGroup (D i)
  U : Type
  au : AddCommGroup U
  fin : Finite ((∀ i, D i) × U)
  size : 2 ≤ Nat.card ((∀ i, D i) × U)
  cyc : IsAddCyclic ((∀ i, D i) × U)
  v : Fin n → (∀ i, D i)
  w : Fin n → U
  f : ((∀ i, D i) × U) → Spin
  small : SmallReset f κ
  main : ∀ (p : Axis n r) x,
    dist (f (x+(v p.lead,p.delta w))) (rot (root m) * f x) ≤ κ
  nz : ∀ p : Axis n r, p.delta w ≠ 0

attribute [instance] Board.fi Board.ad Board.au

def Available (m : ℕ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ r : ℕ, ∀ n : ℕ, 0 < n → Nonempty (Board m n r κ)

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.ToCyclic -/

/-! Passing from the elementary moves to the finite cyclic group. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset Spin

theorem of_generic {G : Type} [AddCommGroup G] {d m : ℕ} {η δ : ℝ}
    (hs : 2 ≤ Nat.card G) (hc : IsAddCyclic G) (E : Set G) (f : G → Spin)
    (hz : 0 ∉ E) (he : Passes d η E)
    (hf : ∀ e ∈ E, ∀ x, dist (f (x+e)) (rot (root m) * f x) < δ) :
    FiniteInput m d η δ := by
  let π := zmodAddCyclicAddEquiv hc
  refine ⟨_,hs,π ⁻¹' E,f ∘ π,?_,?_,?_⟩
  · simpa using hz
  · intro γ
    obtain ⟨e,he',ht⟩ := he (γ.comp π.symm.toAddMonoidHom)
    exact ⟨π.symm e,by simpa using he',ht⟩
  intro e he' x
  simp only [Function.comp_apply,map_add]
  exact hf _ he' _

theorem input_of_available {m d : ℕ} {η δ : ℝ}
    (ha : Available m) (hη : 0 < η) (hδ : 0 < δ) :
    FiniteInput m d η δ := by
  obtain ⟨L,hL⟩ := steps_pass d hη
  let κ := δ / ((L:ℝ)+2)
  have hk : 0 < κ := by unfold κ; positivity
  obtain ⟨r,hr⟩ := ha κ hk
  obtain ⟨n,hn,hpass⟩ := hL r
  obtain ⟨B⟩ := hr n hn
  refine of_generic B.size B.cyc _ B.f ?_ (hpass B.v B.w) ?_
  · rintro ⟨p,T,u,_,_,h⟩
    exact B.nz p (congrArg Prod.snd h.symm)
  rintro _ ⟨p,T,u,hT,hu,rfl⟩ x
  have heq : (B.v p.lead,p.delta B.w) + (-u,0) = (B.v p.lead-u,p.delta B.w) :=
    Prod.ext (sub_eq_add_neg _ _).symm (add_zero _)
  have h₁ := B.small.bound T (x+(B.v p.lead,p.delta B.w)) (-u) ((supported B.D T).neg_mem hu)
  rw [add_assoc,heq] at h₁
  apply (dist_triangle _ _ _).trans_lt
  apply (add_le_add h₁ (B.main p x)).trans_lt
  have he : κ * ((L:ℝ)+2) = δ := div_mul_cancel₀ _ (by positivity)
  have ht : (T.card:ℝ) * κ ≤ L * κ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hT) hk.le
  linarith

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Meter -/

/-! The auxiliary group need only track the current axis modulo
one long period. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Spin
variable {m n r M P : ℕ} {κ : ℝ} {O : Outer m κ} {I : Inner O n}
    {W : Type} [AddCommGroup W]

structure Meter (O : Outer m κ) (w : Fin n → W) (r : ℕ) where
  value : ℕ → W → ℝ
  step : ∀ (p : Axis n r) k x,
    Tracks O.S.P O.S.ν (value k x) (value k (x+p.delta w)) (current (some p.lead) k)
  nz : ∀ p : Axis n r, p.delta w ≠ 0

variable {w : Fin n → W}
    {F : Reducer (Fin P) I.core.s I.core.tol} {H : Rows n M F.s}

def Linked {s : ℕ} (H : Rows n M s) (w : Fin n → W) (r : ℕ)
    (x y : H.V × W) (a : Move n) : Prop :=
  H.Step x.1 y.1 a ∧ match a with
    | none => y.2 = x.2
    | some i => ∃ p : Axis n r, i = p.lead ∧ y.2 = x.2 + p.delta w


theorem make_layers (A : Meter O w r) {z : H.Seed P} {B L : ℕ}
    (hb : 0 < B) (hslow : 1/(B:ℝ) ≤ speed O.top.tol) (hL : 8 ≤ F.tol*L)
    (hz : H.Guide z (I.D+n*B) (L+8*(n*B)) I.T.ν) :
    Nonempty (Layers I (Linked H w r)) := by
  obtain ⟨g,hg⟩ := hz
  refine ⟨⟨fun x => H.level z B I.D L x.1,fun _ => by unfold Rows.level; positivity,
    fun _ => H.level_high hb,fun _ _ _ h => (H.level_step _ _ _ h.1 hb).trans hslow,
    fun k x i => if i.val < k then g i x.1 else 0,fun k x => A.value k x.2,
    fun k x => Rows.raw F H z k x.1,?_,?_,?_⟩⟩
  · intro x y a h k _ hx hy i
    refine ⟨0,?_⟩
    by_cases hi : i.val < k
    case neg => simpa [hi,early] using I.T.hn.le
    have ht : (i.val:ℝ)+1 ≤ k := by exact_mod_cast hi
    have hx' : (i.val:ℝ) < H.level z B I.D L x.1 := by linarith [(abs_lt.mp hx).1]
    have hy' : (i.val:ℝ) < H.level z B I.D L y.1 := by linarith [(abs_lt.mp hy).1]
    simpa [hi,early] using hg i x.1 y.1 (lead a i)
      ⟨H.earlier hb hx',H.earlier hb hy',H.step_letter h.1 i⟩

  · rintro x y a ⟨_,h⟩ k _
    cases a with
    | some i =>
      obtain ⟨p,rfl,hy⟩ := h
      rw [hy]
      exact A.step _ _ _
    | none =>
      refine ⟨0,?_⟩
      rw [show y.2 = x.2 from h]
      simpa [current,lead] using O.S.hn.le
  intro x y a h k _ hx hy
  exact Rows.raw_ok F H z hb hL I.core.pos h.1 k hx hy


theorem make_board [NeZero n] {s : ℕ} (V : Rows n M s) (A : Meter O w r)
    [Finite (V.V × W)] (hc : IsAddCyclic (V.V × W)) (hm : 2 ≤ Nat.card (V.V × W))
    (L : Layers I (Linked V w r)) : Nonempty (Board m n r κ) := by
  refine ⟨⟨Fin M,inferInstance,V.D,V.add,W,inferInstance,inferInstance,hm,hc,
    V.push,w,L.output,?_,?_,A.nz⟩⟩
  · intro l x u hu
    have h : Linked V w r x (x+(u,0)) none := by
      refine ⟨⟨l,fun j hj => ?_⟩,add_zero x.2⟩
      have h₁ := hu j (by simpa using hj)
      change x.1 j = x.1 j + u j
      rw [h₁,add_zero]
    simpa [mult] using L.output_ok h
  intro p x
  have h : Linked V w r x (x+(V.push p.lead,p.delta w)) (some p.lead) :=
    ⟨rfl,p,rfl,rfl⟩
  simpa [mult] using L.output_ok h

structure Hardware (O : Outer m κ) (n M s r : ℕ) where
  V : Rows n M s
  W : Type
  add : AddCommGroup W
  w : Fin n → W
  meter : Meter O w r
  finite : Finite (V.V × W)
  cyc : IsAddCyclic (V.V × W)
  big : 2 ≤ Nat.card (V.V × W)

attribute [instance] Hardware.add Hardware.finite

def Supply (O : Outer m κ) : Prop :=
  ∃ r M₀ : ℕ, ∀ n M s : ℕ, 0 < n → M₀ ≤ M → 3*n ≤ M → 2 ≤ s →
    Nonempty (Hardware O n M s r)


theorem of_supply {m : ℕ} (hm : 2 ≤ m) (hs : ∀ κ : ℝ, ∀ O : Outer m κ, Supply O) :
    Available m := by
  intro κ hk
  obtain ⟨O⟩ := outer_exists hm hk
  obtain ⟨r,M₀,hh⟩ := hs κ O
  refine ⟨r,fun n hn => ?_⟩
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨I⟩ := inner_exists O n
  have hsp := speed_pos O.top.pos
  obtain ⟨B,hB⟩ := exists_nat_gt (1/speed O.top.tol)
  have hb : (0:ℝ) < B := lt_trans (by positivity) hB
  have hslow : 1/(B:ℝ) ≤ speed O.top.tol :=
    (div_le_iff₀ hb).mpr (by rw [mul_comm]; exact ((div_lt_iff₀ hsp).mp hB).le)
  obtain ⟨P,hP,hg⟩ := Rows.guided n (I.D+n*B) I.T.hn
  let : NeZero P := ⟨hP.ne'⟩
  obtain ⟨F⟩ := reducer (Fin P) I.core.order I.core.pos
  obtain ⟨L,hL⟩ := exists_nat_gt (8/F.tol)
  have hl : 8 ≤ F.tol*L := by rw [mul_comm]; exact ((div_lt_iff₀ F.pos).mp hL).le
  obtain ⟨M,hM,hnM,hz⟩ := hg (L+8*(n*B)) M₀
  obtain ⟨A⟩ := hh n M F.s hn hM hnM F.order
  obtain ⟨z,hz'⟩ := hz F.s A.V
  obtain ⟨U⟩ := make_layers (I := I) (F := F) A.meter (by exact_mod_cast hb) hslow hl hz'
  exact make_board A.V A.meter A.cyc A.big U

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Moduli -/

/-! Rows use two primes per axis. The third set of axes lies in
the auxiliary factor and will carry the meter. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

abbrev Place (n M : ℕ) := (Fin M × Fin n × Bool) ⊕ Fin n

structure Moduli (n M : ℕ) where
  p : Place n M → ℕ
  inj : Function.Injective p
  spec : ∀ i, (p i).Prime ∧ M^2 < p i ∧ p i ≤ M^6

namespace Moduli
variable {n M : ℕ} (A : Moduli n M)

theorem exists_moduli (hM : 6 ≤ M) (hn : 3*n ≤ M) : Nonempty (Moduli n M) := by
  have hp : Fintype.card (Place n M) ≤ M^2 := by
    simp only [Place,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_left M hn]
  obtain ⟨p,hq,hs⟩ := fresh_primes hM hp
  exact ⟨p,hq,hs⟩

instance nz (i : Place n M) : NeZero (A.p i) := ⟨(A.spec i).1.ne_zero⟩
instance nt (i : Place n M) : Nontrivial (ZMod (A.p i)) := by
  have : Fact (1 < A.p i) := ⟨(A.spec i).1.one_lt⟩
  infer_instance

abbrev D (l : Fin M) := ∀ i : Fin n × Bool, ZMod (A.p (.inl (l,i)))
abbrev V := ∀ l, A.D l
abbrev W := ∀ i : Fin n, ZMod (A.p (.inr i))

theorem cheap (l : Fin M) : Fintype.card (A.D l) ≤ M^(12*n) := by
  unfold D
  rw [Fintype.card_pi]
  apply (prod_le_prod (g := fun _ => M^6) (fun i _ => by
    rw [ZMod.card]; exact (A.spec _).2.2)).trans
  rw [prod_const,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    ← pow_mul]
  exact le_of_eq (by ring_nf)

theorem cyclic : IsAddCyclic (A.V × A.W) := by
  refine ⟨(fun _ _ => 1,fun _ => 1),fun x => ?_⟩
  let z : ∀ i, ZMod (A.p i)
    | .inl (l,i) => x.1 l i
    | .inr i => x.2 i
  obtain ⟨k,hk⟩ := Nat.chineseRemainderOfFinset (fun i => (z i).val) A.p univ
    (fun i _ => (A.spec i).1.ne_zero) (fun i _ j _ h =>
      (Nat.coprime_primes (A.spec i).1 (A.spec j).1).mpr (A.inj.ne h))
  have h (i : Place n M) : (k:ZMod (A.p i)) = z i :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (hk i (mem_univ _))).trans
      (ZMod.natCast_zmod_val _)
  refine ⟨k,Prod.ext (funext fun l => funext fun i => ?_) (funext fun i => ?_)⟩
  · change (k:ℤ) • (1 : ZMod (A.p (.inl (l,i)))) = z (.inl (l,i))
    simpa using h (.inl (l,i))
  change (k:ℤ) • (1 : ZMod (A.p (.inr i))) = z (.inr i)
  simpa using h (.inr i)

theorem big [NeZero n] : 2 ≤ Nat.card (A.V × A.W) := Finite.one_lt_card

end Moduli

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Remainder -/

/-! Concrete lifts of increments, with the winding number left visible. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

variable {p : ℕ} [NeZero p]

theorem lift_step {x y : ZMod p} {e : ℤ} (h : y = x + (e : ZMod p)) :
    ∃ j : ℤ, (y.val : ℤ) - x.val = j*p + e := by
  have he : (((x.val:ℤ) + e : ℤ) : ZMod p) = ((y.val:ℤ) : ZMod p) := by
    push_cast
    simpa using h.symm
  obtain ⟨j,hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  exact ⟨j,by rw [mul_comm j]; omega⟩

def signal (x : ZMod p) := ch 1 (x.val • root p)

theorem signal_step (x : ZMod p) (e : ℤ) :
    signal (x+(e : ZMod p)) = ch e (root p) * signal x := by
  obtain ⟨j,hj⟩ := lift_step (x := x) (e := e) rfl
  have he := sub_eq_iff_eq_add.mp hj
  have hu : (x+(e : ZMod p)).val • root p = e • root p + x.val • root p := by
    rw [← natCast_zsmul,he,add_smul,add_smul,mul_smul,natCast_zsmul,
      root_order (NeZero.pos _),smul_zero,zero_add,natCast_zsmul]
  rw [signal,hu,ch_add',signal]
  simp [ch]

omit [NeZero p] in
theorem signal_unit (x : ZMod p) : ‖signal x‖ = 1 := ch_norm _ _

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Ticks -/

/-! Round a tick of size 1/r in a long cyclic meter. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

variable {P p r : ℕ} {ν : ℝ}

def meterUnit (p P r : ℕ) : ℤ := round ((p:ℝ)/(r*P))
def rate (p P r : ℕ) := (meterUnit p P r:ℝ)*P/p

theorem rate_ok (hp : 0 < p) (hP : 0 < P) (hr : 0 < r)
    (hl : (r:ℝ)*P ≤ ν*p) : |(r:ℝ)*rate p P r - 1| ≤ ν := by
  have hc : (0:ℝ) < p := by positivity
  have ht : |(meterUnit p P r:ℝ)-(p:ℝ)/(r*P)| ≤ 1 := by
    rw [abs_sub_comm]
    exact (abs_sub_round _).trans (by norm_num)
  rw [show (r:ℝ)*rate p P r - 1 = ((meterUnit p P r:ℝ)-(p:ℝ)/(r*P)) * (r*P) / p by
    unfold rate; field_simp,abs_div,abs_of_pos hc,abs_mul,
    abs_of_pos (by positivity : 0 < (r:ℝ)*P),div_le_iff₀ hc]
  exact (mul_le_of_le_one_left (by positivity) ht).trans hl

def readout (P r : ℕ) (x : ZMod p) : ℝ := x.val * rate p P r

theorem readout_ok [NeZero p] {x y : ZMod p} {e b : ℤ} (h : y = x + (e:ZMod p))
    (hd : |(e:ℝ)*rate p P r - b| ≤ ν) :
    Tracks P ν (readout P r x) (readout P r y) b := by
  obtain ⟨j,hj⟩ := lift_step h
  have he : (y.val:ℝ)-x.val = j*(p:ℝ)+e := by exact_mod_cast hj
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  refine ⟨j*meterUnit p P r,?_⟩
  rw [readout,readout,← sub_mul,he,Int.cast_mul]
  convert hd using 2
  unfold rate
  field_simp
  ring

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Signal -/

/-! Chord length is bounded by arc length. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

open Real

theorem chord (x y : ℝ) :
    ‖ch 1 (x:Torus) - ch 1 (y:Torus)‖ ≤ 2*π*|x-y| := by
  have he : ch 1 (x:Torus) =
      ch 1 ((x-y:ℝ):Torus) * ch 1 (y:Torus) := by
    rw [← ch_add',← AddCircle.coe_add,sub_add_cancel]
  rw [he,← sub_one_mul,norm_mul,ch_norm,mul_one,ch,one_smul,
    AddCircle.toCircle_apply_mk,Circle.coe_exp,mul_comm _ Complex.I,div_one]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]

def tuning (p s : ℕ) (b : ℤ) : ℤ := round ((p:ℝ)*(b/s))

theorem tuned {p M : ℕ} (hp : M^2 < p) (hM : π ≤ M) (s : ℕ) (b : ℤ) :
    ‖ch (tuning p s b) (root p) - ch b (root s)‖ ≤ 1/(M:ℝ) := by
  have h₀ : (0:ℝ) < M := lt_of_lt_of_le pi_pos hM
  have h : (M:ℝ)^2 < p := by exact_mod_cast hp
  have hp' : (0:ℝ) < p := lt_trans (by positivity) h
  have he (u : ℤ) (q : ℕ) : ch u (root q) = ch 1 (((u:ℝ)/q:ℝ):Torus) := by
    rw [ch,ch,one_smul,root,← AddCircle.coe_zsmul,zsmul_eq_mul,mul_one_div]
  rw [he,he b s]
  apply (chord _ _).trans
  rw [div_sub' hp'.ne',abs_div,abs_of_pos hp',abs_sub_comm,
    ← mul_div_assoc,div_le_div_iff₀ hp' h₀]
  have hs : |(p:ℝ)*(b/s)-(tuning p s b:ℝ)| ≤ 1/2 := abs_sub_round _
  calc
    _ ≤ 2 * π * (1/2) * M := by gcongr
    _ = π * M := by ring
    _ ≤ (M:ℝ) ^ 2 := by rw [sq]; gcongr
    _ ≤ _ := by simpa using h.le

theorem signal_move {p M : ℕ} [NeZero p] (hp : M^2 < p) (hM : π ≤ M) (s : ℕ)
    (b : ℤ) (x : ZMod p) :
    ‖signal (x+(tuning p s b:ZMod p)) - ch b (root s)*signal x‖ ≤ 1/(M:ℝ) := by
  rw [signal_step,← sub_mul,norm_mul,signal_unit,mul_one]
  exact tuned hp hM _ _

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Address -/

/-! Concrete addresses. Separate X-coordinates are used for indices
of the random array and Y-coordinates for the phase of each read. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

namespace Moduli
variable {n M : ℕ} (A : Moduli n M)

abbrev Key := Fin n × (Σ l : Fin M, ∀ i : Fin n, ZMod (A.p (.inl (l,i,false))))

def lookupKey (i : Fin n) (x : A.V) (d : Fin n → ℤ) (l : Fin M) : A.Key :=
  (i,⟨l,fun j => if j.val ≤ i.val then x l (j,false) - d j else 0⟩)

def push (s : ℕ) (j : Fin n) : A.V := fun l u => if u.2 then
  (tuning (A.p (.inl (l,u))) s (later (some j) u.1.val) : ℤ) else
  (lead (some j) u.1:ℤ)

def watch (l : Fin M) (i : Fin n) : A.D l →+ ZMod (A.p (.inl (l,i,false))) :=
  ⟨⟨fun u => u (i,false),rfl⟩,by intros; rfl⟩

def coeff (i : Fin n) (x : A.V) (l : Fin M) := signal (x l (i,true))

theorem same_key {k i : Fin n} {x y : A.V} {d d' : Fin n → ℤ} {l l' : Fin M}
    (h : A.lookupKey k x d l = A.lookupKey i y d' l') :
    l = l' ∧ k = i ∧ ∀ j : Fin n, j.val ≤ k.val →
      A.watch l j (x l) - (d j:ℤ) = A.watch l j (y l) - (d' j:ℤ) := by
  have h₁ : l = l' := congrArg (fun v : A.Key => v.2.1) h
  have h₂ : k = i := congrArg Prod.fst h
  subst l' i
  refine ⟨rfl,rfl,fun j hj => ?_⟩
  have h₃ := eq_of_heq (Sigma.mk.inj (Prod.mk.inj h).2).2
  change x l (j,false) - (d j:ℤ) = y l (j,false) - (d' j:ℤ)
  simpa only [ite_eq_left hj] using congrFun h₃ j

theorem move_key (s : ℕ) (i j : Fin n) (x : A.V) (d d' : Fin n → ℤ)
    (h : ∀ u : Fin n, u.val ≤ i.val → d' u = d u + lead (some j) u) (l : Fin M) :
    A.lookupKey i (x+A.push s j) d' l = A.lookupKey i x d l := by
  unfold lookupKey
  congr 2
  funext u
  by_cases hu : u.val ≤ i.val
  · simp [hu,h u hu,push]
  simp [hu]

def rows (hM : Real.pi ≤ M) (s : ℕ) : Rows n M s where
  D := A.D
  add := fun _ => inferInstance
  fd := fun _ => inferInstance
  cheap := A.cheap
  push := A.push s
  K := A.Key
  fk := inferInstance
  key := A.lookupKey
  c := A.coeff
  unit := fun _ _ _ => signal_unit _
  stable := by intro i x y d l h; simp [lookupKey,coeff,h]
  translate := A.move_key s
  phase := by
    intro i j x l
    exact signal_move (A.spec (.inl (l,i,true))).2.1 hM s (later (some j) i.val) (x l (i,true))
  p := fun l i => A.p (.inl (l,i,false))
  large := fun _ _ => (A.spec _).2.1
  addr := A.watch
  increment := fun _ _ _ => rfl
  read := fun _ _ _ _ _ _ _ _ h => A.same_key h

end Moduli

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.MeterMain -/

/-! The auxiliary factor of the finite rotation lemma. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

namespace Moduli
variable {n M r m : ℕ} {κ : ℝ} (A : Moduli n M)

def w (j : Fin n) : A.W := Pi.single j 1

def tick (p : Axis n r) (i : Fin n) : ℤ :=
  if i = p.lead then (r:ℤ) else if i ∈ p.rest then -1 else 0

theorem delta_at (p : Axis n r) (i : Fin n) :
    p.delta A.w i = ↑(tick p i) := by
  rw [Axis.delta,Finset.sum_apply]
  simp only [Pi.sub_apply,sum_sub_distrib,sum_const,p.size,tick]
  have h : ∑ j ∈ p.rest, A.w j i = if i ∈ p.rest then 1 else 0 := by
    by_cases hi : i ∈ p.rest
    · rw [sum_eq_single_of_mem i hi]
      · simp [w,hi]
      intro j _ hji
      exact Pi.single_eq_of_ne hji.symm _
    rw [ite_eq_right hi]
    exact sum_eq_zero (fun j hj => Pi.single_eq_of_ne (by rintro rfl; contradiction) _)
  rw [h]
  by_cases hi : i = p.lead
  · subst i
    simp [w,p.skip]
  simp [hi,w]
  split <;> simp

theorem nonzero (hr : 0 < r) (hM : r ≤ M^2) (p : Axis n r) :
    p.delta A.w ≠ 0 := by
  intro h
  have he := congrFun h p.lead
  rw [delta_at,tick,ite_eq_left rfl,Int.cast_natCast,Pi.zero_apply] at he
  have ht := congrArg ZMod.val he
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (hM.trans_lt (A.spec _).2.1),
    ZMod.val_zero] at ht
  omega

theorem tick_ok (O : Outer m κ) (hr : 0 < r) (hν : 2 ≤ (r:ℝ)*O.S.ν)
    (hl : (r:ℝ)*O.S.P ≤ O.S.ν*M) (hM : 1 ≤ M)
    (p : Axis n r) (i : Fin n) :
    |(tick p i:ℝ)*rate (A.p (.inr i)) O.S.P r - lead (some p.lead) i| ≤ O.S.ν := by
  let u := A.p (.inr i)
  have hu : M ≤ u := (show M ≤ M^2 by nlinarith).trans (A.spec _).2.1.le
  have he := rate_ok (NeZero.pos u) O.S.hp hr (hl.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) O.S.hn.le))
  by_cases hi : i = p.lead
  · subst i
    simpa [lead,tick,u] using he
  have hb : |rate u O.S.P r| ≤ O.S.ν := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < r by positivity)
    rw [← abs_of_pos (show (0:ℝ) < r by positivity),← abs_mul,
      abs_of_pos (show (0:ℝ) < r by positivity)]
    have ha := abs_le.mp he
    have hs := O.S.small
    rw [abs_le]
    constructor <;> linarith
  by_cases ht : i ∈ p.rest
  · simpa [tick,lead,hi,Ne.symm hi,ht,u] using hb
  simpa [tick,lead,hi,Ne.symm hi,ht] using O.S.hn.le

def meter (O : Outer m κ) (hr : 0 < r) (hν : 2 ≤ (r:ℝ)*O.S.ν)
    (hl : (r:ℝ)*O.S.P ≤ O.S.ν*M) (hM : 1 ≤ M) (hm : r ≤ M^2) : Meter O A.w r where
  value := fun k x => if hk : k < n then readout O.S.P r (x ⟨k,hk⟩) else 0
  step := by
    intro p k x
    by_cases hk : k < n
    · simp only [current,dite_eq_left hk]
      exact readout_ok (by rw [Pi.add_apply,delta_at]) (A.tick_ok O hr hν hl hM p ⟨k,hk⟩)
    refine ⟨0,?_⟩
    simpa [current,hk] using O.S.hn.le
  nz := A.nonzero hr hm

end Moduli

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.FiniteInput -/

/-! End of the finite rotation argument. The proof works for all
orders ≥ 2, without the power-of-two restriction. -/
section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

theorem supply {m : ℕ} (κ : ℝ) (O : Outer m κ) : Supply O := by
  have hν := O.S.hn
  obtain ⟨r,hr⟩ := exists_nat_gt (2/O.S.ν)
  have hr' : 0 < r := by exact_mod_cast (show (0:ℝ) < r from lt_trans (by positivity) hr)
  obtain ⟨b,hb⟩ := exists_nat_gt ((r:ℝ)*O.S.P/O.S.ν)
  obtain ⟨a,ha⟩ := exists_nat_gt Real.pi
  refine ⟨r,6+r+a+b,fun n M s hn hM hnM _ => ?_⟩
  have h₀ : 6 ≤ M := by omega
  have hπ : Real.pi ≤ M := ha.le.trans (Nat.cast_le.mpr (by omega))
  have ht : (r:ℝ)*O.S.P ≤ O.S.ν*M := by
    rw [mul_comm O.S.ν]
    exact (div_le_iff₀ hν).mp (hb.le.trans (Nat.cast_le.mpr (by omega)))
  obtain ⟨A⟩ := Moduli.exists_moduli h₀ hnM
  let : NeZero n := ⟨hn.ne'⟩
  exact ⟨⟨A.rows hπ s,A.W,inferInstance,A.w,A.meter O hr' ((div_lt_iff₀ hν).mp hr).le
    ht (by omega) (by nlinarith),inferInstance,A.cyclic,A.big⟩⟩

/-- Lemma 5.1. The quaternion convention is left complex multiplication. -/
theorem finite_rotations {m d : ℕ} (hm : 2 ≤ m) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    FiniteInput m d η δ := input_of_available (of_supply hm supply) hη hδ

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.GridSpan -/

section
noncomputable section
namespace Katznelson.Spacer
theorem lift (t : Torus) : ∃ x : ℝ, (x:Torus) = t := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1:ℝ)) t
  exact ⟨x,rfl⟩

end Katznelson.Spacer
end
end

/-! ## Katznelson.Signed -/

/-! Lift a successful finite test back to a short signed integer. -/
section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin

variable {Q d : ℕ} {η : ℝ}

theorem torus_bound (x : ℝ) : ‖(x:Torus)‖ ≤ |x| := by
  by_cases h : |x| ≤ |(1:ℝ)| / 2
  · exact ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr h).le
  exact (AddCircle.norm_le_half_period 1 one_ne_zero).trans (not_le.mp h).le

theorem center [NeZero Q] (e : ZMod Q) (ht : ‖e.val • root Q‖ < η) :
    ∃ a : ℤ, (a:ZMod Q) = e ∧ |(a:ℝ)| < η*Q := by
  have hp : (0:ℝ) < Q := by exact_mod_cast NeZero.pos Q
  let j := round (e.val/(Q:ℝ))
  rw [root,← AddCircle.coe_nsmul,nsmul_eq_mul,mul_one_div,AddCircle.norm_eq,inv_one,
    one_mul,mul_one] at ht
  refine ⟨(e.val:ℤ)-j*Q,by push_cast; simp,?_⟩
  have he := mul_lt_mul_of_pos_right ht hp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,sub_mul,div_mul_cancel₀ _ hp.ne'] at he
  push_cast
  exact he

theorem nearest (hq : 0 < Q) (x : Torus) :
    ∃ y : Torus, Q • y = 0 ∧ ‖x-y‖ ≤ 1/(Q:ℝ) := by
  obtain ⟨u,rfl⟩ := Spacer.lift x
  let j := round (u*Q)
  refine ⟨j • root Q,by rw [smul_comm,root_order hq,smul_zero],?_⟩
  rw [root,← AddCircle.coe_zsmul,zsmul_eq_mul,mul_one_div,← AddCircle.coe_sub]
  apply (torus_bound _).trans
  rw [sub_div' (by positivity : (Q:ℝ) ≠ 0),abs_div,abs_of_pos (by positivity : (0:ℝ)<Q)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ht : |u*(Q:ℝ) - (j:ℝ)| ≤ 1 := (abs_sub_round _).trans (by norm_num)
  simpa [mul_comm] using ht

def trials (E : Set (ZMod Q)) (η : ℝ) : Set ℤ :=
  {a | (a : ZMod Q) ∈ E ∧ |(a:ℝ)| < η*Q}

theorem test [NeZero Q] {E : Set (ZMod Q)} (h : Passes (d+1) η E) (x : Target d) :
    ∃ a ∈ trials E η, ∀ i, ‖a • x i‖ < 2*η := by
  choose y hy he using fun i => nearest (NeZero.pos Q) (x i)
  let v : Target (d+1) := Fin.cons (root Q) y
  have hv : Q • v = 0 := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [v,root_order (NeZero.pos Q)]
    simp [v,hy]
  let g : ℤ →+ Target (d+1) := AddMonoidHom.mk' (fun n : ℤ => n • v) (fun _ _ => add_smul ..)
  let G : {g : ℤ →+ Target (d+1) // g Q = 0} :=
    ⟨g,by change (Q:ℤ) • v = 0; rw [natCast_zsmul,hv]⟩
  obtain ⟨e,he',hu⟩ := h (ZMod.lift Q G)
  have hz (b : ℤ) (hb : (b:ZMod Q) = e) (i : Fin (d+1)) : ‖b • v i‖ < η := by
    have hj := (norm_le_pi_norm _ i).trans_lt hu
    rw [← hb,ZMod.lift_coe] at hj
    exact hj
  have heq : ((e.val:ℤ) : ZMod Q) = e := by simp
  obtain ⟨a,ha,hb⟩ := center e (η := η) (by simpa only [v,Fin.cons_zero,natCast_zsmul] using hz _ heq 0)
  refine ⟨a,⟨by rw [ha]; exact he',hb⟩,fun i => ?_⟩
  have ht : ‖a • y i‖ < η := by simpa [v] using hz a ha i.succ
  have hk : ‖a • (x i-y i)‖ < η := by
    apply (norm_zsmul_le _ _).trans_lt
    apply (mul_le_mul_of_nonneg_left (he i) (norm_nonneg _)).trans_lt
    rw [mul_one_div,div_lt_iff₀ (by exact_mod_cast NeZero.pos Q : (0:ℝ)<Q)]
    rwa [Int.norm_eq_abs]
  rw [smul_sub] at hk
  have := norm_le_norm_sub_add (a • x i) (a • y i)
  linarith

end Katznelson.Tower
end
end

/-! ## Katznelson.Stretch -/

/-! A pair of alternating local charts makes a finite cyclic word
slow. Different charts are allowed to choose different labels. -/
section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin

variable {b Q : ℕ} {δ : ℝ}

def weave (A : Blender Bool b δ) (f : ZMod Q → Spin) (x : ℝ) :=
  A.g (wt x) (fun i => f (slot x i))

theorem shift_weave (A : Blender Bool b δ) (f : ZMod Q → Spin)
    {x y : ℝ} (a : ℤ) (b' : ℤ) (ha : |y-x-a| ≤ 1/8)
    (hc : 8*|y-x-a| ≤ A.tol)
    (hf : ∀ i, dist (f (i+a)) (twist A.s b' * f i) ≤ A.tol) :
    dist (weave A f y) (twist b b' * weave A f x) ≤ δ := by
  refine A.ok _ _ _ _ _ (wt_peak _) (wt_peak _)
    (fun i => (wt_change _ _ _ _).trans hc) ?_
  intro i hx hy
  rw [slot_change hx hy ha,Int.cast_add]
  exact hf _

theorem whole_turn (A : Blender Bool b δ) (f : ZMod Q → Spin) (x : ℝ) :
    weave A f (x+Q) = weave A f x := by
  have he (i : Bool) : slot (x+Q) i = slot x i + (Q:ℤ) := by
    unfold slot
    rw [add_sub_right_comm,round_add_natCast]
  have h (i : Bool) : wt (x+Q) i = wt x i := by
    rw [wt,wt,he,Int.cast_add,Int.cast_natCast,
      show x+(Q:ℝ)-bias i-((slot x i:ℝ)+Q) = x-bias i-slot x i by ring]
  unfold weave
  rw [funext h]
  congr 1
  funext i
  simp [he]

theorem shifted_turn (A : Blender Bool b δ) {f : ZMod Q → Spin} (x : ℝ)
    (a : ℤ) (hf : ∀ i, dist (f (i+a)) (rot (root A.s) * f i) < A.tol) :
    dist (weave A f (x+a)) (rot (root b)*weave A f x) ≤ δ := by
  rw [← twist_one]
  apply shift_weave _ _ a
  · simp
  · simpa using A.pos.le
  simpa using fun i => (hf i).le

theorem weave_slow (A : Blender Bool b δ) (f : ZMod Q → Spin) {x y : ℝ}
    (he : |y-x| ≤ min (1/8) (A.tol/8)) :
    dist (weave A f y) (weave A f x) ≤ δ := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp he
  have ht := A.pos
  have h := shift_weave A f (x := x) (y := y) 0 0
    (by simpa using h₁) (by simp; linarith) (by simp; linarith)
  simpa using h

end Katznelson.Tower
end
end

/-! ## Katznelson.Wave -/

/-! Build one long period of the first input. -/
section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin

def UniformTest (d : ℕ) (η : ℝ) (S : Set ℤ) :=
  ∀ x : Target d, ∃ a ∈ S, ∀ i, ‖a • x i‖ < η

theorem multiple_large (T : ℕ) (hT : 0 < T) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ D : ℕ, 0 < D ∧ T ∣ D ∧ (T:ℝ) ≤ ρ*D := by
  obtain ⟨j,hj⟩ := exists_nat_gt (1/ρ)
  have hp : 0 < j := by exact_mod_cast (show (0:ℝ) < j from lt_trans (by positivity) hj)
  refine ⟨T*j,by positivity,dvd_mul_right _ _,?_⟩
  rw [Nat.cast_mul,mul_left_comm]
  exact le_mul_of_one_le_right (by positivity)
    (by rw [mul_comm]; exact ((div_lt_iff₀ hρ).mp hj).le)

end Katznelson.Tower
end
end

/-! ## Glasner.Aut -/

/-! Equip the homeomorphism group with the topology of forward-inverse
pairs. It embeds as a closed subspace because composition is continuous. -/
section
noncomputable section
namespace Katznelson.Glasner
open Topology TopologicalSpace Set

variable {X : Type} [TopologicalSpace X]

def graph (h : X ≃ₜ X) : C(X,X) × C(X,X) :=
  (⟨h,h.continuous⟩,⟨h.symm,h.symm.continuous⟩)

scoped instance autTopology : TopologicalSpace (X ≃ₜ X) :=
  TopologicalSpace.induced graph inferInstance

theorem graph_emb : IsEmbedding (graph (X := X)) :=
  ⟨⟨rfl⟩,fun _ _ h => Homeomorph.ext fun x => congrArg (fun p : C(X,X) × C(X,X) => p.1 x) h⟩

theorem continuous_graph : Continuous (graph (X := X)) := graph_emb.continuous

variable [CompactSpace X]

scoped instance aut_group [T2Space X] : IsTopologicalGroup (X ≃ₜ X) where
  continuous_mul := by
    apply graph_emb.continuous_iff.mpr
    have hf := continuous_graph (X := X)
    exact ((hf.fst.comp continuous_fst).compCM (hf.fst.comp continuous_snd)).prodMk
      ((hf.snd.comp continuous_snd).compCM (hf.snd.comp continuous_fst))
  continuous_inv := graph_emb.continuous_iff.mpr (continuous_graph.snd.prodMk continuous_graph.fst)

theorem eval_cont [T2Space X] : Continuous (fun p : (X ≃ₜ X) × X => p.1 p.2) :=
  (continuous_graph.fst.comp continuous_fst).eval continuous_snd

theorem graph_closed [T2Space X] : IsClosedEmbedding (graph (X := X)) := by
  let Y := C(X,X) × C(X,X)
  let s := {p : Y | p.1.comp p.2 = ContinuousMap.id X ∧ p.2.comp p.1 = ContinuousMap.id X}
  have he : range (graph (X := X)) = s := by
    ext p
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨ContinuousMap.ext h.apply_symm_apply,ContinuousMap.ext h.symm_apply_apply⟩
    rintro ⟨h₁,h₂⟩
    let h : X ≃ₜ X := {
      toFun := p.1
      invFun := p.2
      left_inv := fun x => congrArg (fun f : C(X,X) => f x) h₂
      right_inv := fun x => congrArg (fun f : C(X,X) => f x) h₁
      continuous_toFun := p.1.continuous
      continuous_invFun := p.2.continuous }
    exact ⟨h,rfl⟩
  refine ⟨graph_emb,?_⟩
  rw [he]
  exact (isClosed_eq (continuous_fst.compCM continuous_snd) continuous_const).inter
    (isClosed_eq (continuous_snd.compCM continuous_fst) continuous_const)

theorem aut_complete [MetrizableSpace X] : IsCompletelyMetrizableSpace (X ≃ₜ X) := by
  let := metrizableSpaceMetric X
  exact graph_closed.IsCompletelyMetrizableSpace

end Katznelson.Glasner
end
end

/-! ## Glasner.Hull -/

/-! The closure of a cyclic group in the homeomorphism group is separable,
completely metrizable and commutative. -/
section
noncomputable section
namespace Katznelson.Glasner
open Topology TopologicalSpace Set

variable {X : Type} [TopologicalSpace X]

theorem powers (A : System X) (n : ℤ) :
    A.homeo 1 ^ n = A.homeo n := by
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    exact Homeomorph.ext fun x => (A.zero x).symm
  | succ i ih =>
    rw [zpow_add,ih,zpow_one]
    exact Homeomorph.ext fun x => (A.add _ _ x).symm
  | pred i ih =>
    rw [zpow_sub,ih,zpow_one,sub_eq_add_neg]
    exact Homeomorph.ext fun x => (A.add _ _ x).symm

variable [CompactSpace X] [MetrizableSpace X] (g : X ≃ₜ X)

abbrev hull := (Subgroup.zpowers g).topologicalClosure

def gen : hull g := ⟨g,(Subgroup.zpowers g).le_topologicalClosure (Subgroup.mem_zpowers g)⟩

theorem dense_powers : DenseRange (fun n : ℤ => gen g ^ n) := by
  intro x
  apply closure_subtype.mpr
  rw [← range_comp]
  have hx : x.val ∈ ((hull g) : Set (X ≃ₜ X)) := x.property
  unfold hull at hx
  rw [Subgroup.topologicalClosure_coe,Subgroup.coe_zpowers] at hx
  exact hx

theorem hull_polish : PolishSpace (hull g) := by
  have : IsCompletelyMetrizableSpace (X ≃ₜ X) := aut_complete
  have : IsCompletelyMetrizableSpace (hull g) :=
    (Subgroup.zpowers g).isClosed_topologicalClosure.isCompletelyMetrizableSpace
  have : SeparableSpace (hull g) := (dense_powers g).separableSpace continuous_of_discreteTopology
  infer_instance

theorem hull_comm (x y : hull g) : x * y = y * x := by
  have : PolishSpace (hull g) := hull_polish g
  have hd := dense_powers g
  have hp (n : ℤ) : (fun w : hull g => gen g ^ n * w) = fun w => w * gen g ^ n :=
    hd.equalizer (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
      (funext fun k => zpow_mul_comm _ _ _)
  have he : (fun w : hull g => w * y) = fun w => y * w :=
    hd.equalizer (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
      (funext fun n => congrFun (hp n) y)
  exact congrFun he x

end Katznelson.Glasner
end
end

/-! ## Glasner.Smooth -/

/-! The same reducing map and the same cyclic order work at every accuracy.
This strengthening of Reducer and Blend makes the periodic interpolation continuous. -/
section
noncomputable section
namespace Katznelson.Glasner
open Spin Tower FiniteRotation

theorem stable_reducer (ι : Type) [Fintype ι] [Nonempty ι] {m : ℕ} (hm : 2 ≤ m) :
    ∃ (s : ℕ) (g : (ι → ℂ) → Spin), ∀ ε : ℝ, 0 < ε →
      ∃ R : Reducer ι m ε, R.s = s ∧ R.g = g := by
  classical
  obtain ⟨s,hs,_,f,hf,he⟩ := finite_sphere ι hm
  let g (x : ι → ℂ) := if h : x ≠ 0 then f (euclid (radial x h)) else 1
  refine ⟨s,g,fun ε hε => ?_⟩
  have hc : UniformContinuous (f ∘ euclid) :=
    CompactSpace.uniformContinuous_of_continuous (hf.comp euclid_cont)
  obtain ⟨ρ,hρ,hco⟩ := Metric.uniformContinuous_iff.mp hc ε hε
  refine ⟨⟨s,hs,ρ/4,by positivity,g,fun b x y hx hy hb => ?_⟩,rfl,rfl⟩
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have ht : ‖y - ch b (root s) • x‖ ≤ ρ/4 * ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr hb
  have hr := radial_dist _ _ (spun_ne s b hx) hy
  rw [norm_smul,ch_norm,one_mul] at hr
  have hdist : dist (radial y hy) (radial _ (spun_ne s b hx)) < ρ := by
    apply lt_of_mul_lt_mul_left _ hp.le
    nlinarith
  have heq := hco hdist
  simp only [Function.comp_apply] at heq
  rw [euclid_radial s b x hx,he] at heq
  simpa only [g,dite_eq_left hx,dite_eq_left hy] using heq

def Smooth {m : ℕ} {δ : ℝ} (A : Blender Bool m δ) :=
  ∀ ε : ℝ, 0 < ε → ∃ B : Blender Bool m ε, B.s = A.s ∧ B.g = A.g

theorem smooth {m : ℕ} {δ : ℝ} (hm : 2 ≤ m) (hδ : 0 < δ) :
    ∃ A : Blender Bool m δ, Smooth A := by
  obtain ⟨s,g,hu⟩ := stable_reducer (Bool × Bool) hm
  have aux (ε : ℝ) (hε : 0 < ε) :
      ∃ A : Blender Bool m ε, A.s = s ∧ A.g = fun w F => g (blendVec w F) := by
    obtain ⟨R,hs,hg⟩ := hu ε hε
    have ht := R.pos
    refine ⟨⟨R.s,R.order,R.tol/4,by positivity,fun w F => R.g (blendVec w F),?_⟩,hs,funext fun w => funext fun F => congrFun hg (blendVec w F)⟩
    intro a w v F G hw hv hweight h
    have hl := hw.lower F
    have hl' := hv.lower G
    refine (R.ok a _ _ (norm_pos_iff.mp (by linarith)) (norm_pos_iff.mp (by linarith)) ?_).le
    rintro ⟨i,b⟩
    have he := weighted_pixel (hw.1 i).1 (hv.1 i).1 (hw.1 i).2 (by positivity)
      (hweight i) b (h i)
    rw [pixel_rotate,mul_left_comm (w i:ℂ)] at he
    exact he.trans (by nlinarith)
  obtain ⟨A,h₁,h₂⟩ := aux δ hδ
  exact ⟨A,by unfold Smooth; rw [h₁,h₂]; exact aux⟩

theorem weave_cont {m Q : ℕ} {δ : ℝ} {A : Blender Bool m δ} (h : Smooth A)
    (f : ZMod Q → Spin) : Continuous (weave A f) := by
  apply UniformContinuous.continuous
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨B,_,hB⟩ := h _ (half_pos hε)
  have he : weave A f = weave B f := by unfold weave; rw [hB]
  rw [he]
  have hp := B.pos
  refine ⟨min (1/8) (B.tol/8),by positivity,fun x y hxy => ?_⟩
  rw [Real.dist_eq] at hxy
  exact (weave_slow B f hxy.le).trans_lt (half_lt_self hε)

end Katznelson.Glasner
end
end

/-! ## Glasner.Signal -/

/-! The real-variable version of Tower.wave: the interpolation is
continuous, the period is arbitrary, and the indicated shifts are signed. -/
section
noncomputable section
namespace Katznelson.Glasner
open Spin Tower FiniteRotation

structure Signal (T b d : ℕ) (δ η : ℝ) where
  N : ℕ
  pos : 0 < N
  divides : T ∣ N
  S : Set ℤ
  legal : ∀ a ∈ S, a ≠ 0 ∧ (T:ℤ) ∣ a ∧ |(a:ℝ)| < N
  tests : UniformTest d η S
  z : ℝ → Spin
  cont : Continuous z
  per : Function.Periodic z N
  slow : ∀ (x : ℝ) (t : ℤ), |(t:ℝ)| ≤ T → dist (z (x+t)) (z x) < δ
  act : ∀ x : ℝ, ∀ a ∈ S, dist (z (x+a)) (rot (root b)*z x) < δ

theorem signal {T b : ℕ} (hT : 0 < T) (hb : 2 ≤ b) (d : ℕ) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) : Nonempty (Signal T b d δ η) := by
  obtain ⟨A,hA⟩ := smooth hb (half_pos hδ)
  let ρ := min (1/2) (η/2)
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨Q,hQ,E,f,h0,hp,hf⟩ := finite_rotations (d := d+1) A.order hρ A.pos
  let : NeZero Q := ⟨by omega⟩
  have ht := A.pos
  obtain ⟨D,hD,hd,hb'⟩ := multiple_large T hT
    (show 0 < min (1/8) (A.tol/8) by positivity)
  let S := (fun a : ℤ => (D:ℤ)*a) '' trials E ρ
  let z (x : ℝ) := weave A f (x/(D:ℝ))
  have hd' : (0:ℝ) < D := by positivity
  refine ⟨⟨D*Q,by positivity,dvd_trans hd (dvd_mul_right _ _),S,?_,?_,z,(weave_cont hA f).comp (continuous_id.div_const _),?_,?_,?_⟩⟩
  · rintro _ ⟨a,⟨ha,hb⟩,rfl⟩
    have hne : a ≠ 0 := by rintro rfl; simp [h0] at ha
    refine ⟨mul_ne_zero (by positivity) hne,
      dvd_mul_of_dvd_left (by exact_mod_cast hd) _,?_⟩
    rw [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,abs_mul,abs_of_pos hd']
    apply mul_lt_mul_of_pos_left _ hd'
    exact hb.trans_le (mul_le_of_le_one_left (by positivity)
      ((min_le_left _ _).trans (by norm_num)))
  · intro x
    obtain ⟨a,ha,he⟩ := test hp (fun i => (D:ℤ) • x i)
    refine ⟨_,⟨a,ha,rfl⟩,fun i => ?_⟩
    change ‖((D:ℤ)*a) • x i‖ < η
    rw [mul_comm,mul_smul]
    exact (he i).trans_le (by unfold ρ; linarith [min_le_right ((1:ℝ)/2) (η/2)])
  · intro x
    unfold z
    push_cast
    rw [add_div,mul_div_cancel_left₀ _ hd'.ne',whole_turn]
  · intro x t ht'
    apply lt_of_le_of_lt _ (half_lt_self hδ)
    apply weave_slow
    rw [add_div,add_sub_cancel_left,abs_div,abs_of_pos hd']
    exact (div_le_iff₀ hd').mpr (ht'.trans hb')
  rintro x _ ⟨a,ha,rfl⟩
  unfold z
  push_cast
  rw [add_div,mul_div_cancel_left₀ _ hd'.ne']
  exact (shifted_turn A _ a (fun i => hf _ ha.1 i)).trans_lt (half_lt_self hδ)

end Katznelson.Glasner
end
end

/-! ## Glasner.Clock -/

/-! The fast scalar character and the slowly varying interpolant.
The slow factor supplies exactly one turn at every selected signed time. -/
section
noncomputable section
namespace Katznelson.Glasner
open Spin Tower FiniteRotation

variable {T b d : ℕ} {δ η : ℝ}

theorem slow_lift (V : Signal T b d δ η) :
    ∃ u : Torus → Spin, Continuous u ∧ ∀ x : ℝ, u (x : Torus) = V.z (V.N * x) := by
  let f (x : ℝ) := V.z (V.N * x)
  have hp : Function.Periodic f 1 := by
    intro x
    unfold f
    rw [mul_add,mul_one,V.per]
  refine ⟨hp.lift,?_,hp.lift_coe⟩
  rw [(QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples (1:ℝ))).continuous_iff]
  exact V.cont.comp (continuous_const.mul continuous_id)

theorem clock (V : Signal T b d δ η) (hb : 2 ≤ b) (hbT : b ∣ T) :
    ∃ H : Torus → Spin, Continuous H ∧
      (∀ t : ℤ, |(t:ℝ)| ≤ T → ∀ x : Torus,
        dist (H (t • root V.N + x)) (twist b t * H x) < δ) ∧
      (∀ t ∈ V.S, ∀ x : Torus, dist (H (t • root V.N + x)) (twist b 1 * H x) < δ) := by
  obtain ⟨u,hu,he⟩ := slow_lift V
  obtain ⟨k,hk⟩ := dvd_trans hbT V.divides
  have hN := V.pos
  have hb' : 0 < b := by omega
  have hk' : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hN : 0 < b*k)
  have hc : k • root V.N = root b := by rw [hk,Sphere.root_link hb' hk']
  let H (x : Torus) := rot (k • x) * u x
  have step (t : ℤ) (x : ℝ) : H (t • root V.N + (x:Torus)) =
      twist b t * (rot (k • (x:Torus)) * V.z (V.N * x + t)) := by
    unfold H
    rw [smul_add,smul_comm k t,hc,rot_add,mul_assoc]
    congr 2
    rw [root,← AddCircle.coe_zsmul,← AddCircle.coe_add,he,zsmul_eq_mul,mul_add]
    congr 1
    field_simp
    ring
  refine ⟨H,(rot_cont.comp (continuous_id.nsmul k)).mul hu,?_,?_⟩
  · intro t ht y
    obtain ⟨x,rfl⟩ := Spacer.lift y
    rw [step]
    unfold H
    rw [he,spin_left,spin_left]
    exact V.slow _ t ht
  intro t ht y
  obtain ⟨x,rfl⟩ := Spacer.lift y
  obtain ⟨a,ha⟩ := dvd_trans (show (b:ℤ) ∣ T by exact_mod_cast hbT) (V.legal t ht).2.1
  have hzero : twist b t = 1 := by
    rw [twist,ha,mul_comm,mul_smul,natCast_zsmul,root_order hb',smul_zero,rot_zero]
  rw [step,hzero,one_mul]
  unfold H
  rw [he,twist_one,← mul_assoc,← rot_add,
    add_comm (root b),rot_add,mul_assoc,spin_left]
  exact V.act _ t ht

end Katznelson.Glasner
end
end

/-! ## Glasner.Join -/

/-! Descend two copies of the circle map through the join presentation of the three-sphere.
The value on a collapsed coordinate is immaterial, including at each pole. -/
section
noncomputable section
namespace Katznelson.Glasner
open Spin Tower FiniteRotation Sphere Filter Topology

variable {m : ℕ} {δ : ℝ} {A : Blender Bool m δ}

theorem glue_cont (ha : Smooth A) {X : Type} [TopologicalSpace X]
    {w : X → Bool → ℝ} {v : X → Bool → Spin} (hw : Continuous w) (hv : Continuous v)
    (hp : ∀ x, Peaked (w x)) : Continuous fun x => A.g (w x) (v x) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨B,_,hB⟩ := ha _ (half_pos hε)
  have hx := Metric.tendsto_nhds.mp (hw.continuousAt (x := x)) _ B.pos
  have hy := Metric.tendsto_nhds.mp (hv.continuousAt (x := x)) _ B.pos
  filter_upwards [hx,hy] with y hw' hv'
  rw [← hB]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  simpa using B.ok 0 _ _ _ _ (hp x) (hp y)
    (fun i => by rw [← Real.dist_eq]; exact (dist_le_pi_dist _ _ i).trans hw'.le)
    (fun i _ _ => by simpa using (dist_le_pi_dist _ _ i).trans hv'.le)

theorem glue_eq (ha : Smooth A) {w : Bool → ℝ} (hp : Peaked w)
    {v u : Bool → Spin} (hv : ∀ i, 0 < w i → u i = v i) :
    A.g w u = A.g w v := by
  by_contra hn
  have hd := dist_pos.mpr hn
  obtain ⟨B,_,hB⟩ := ha _ (half_pos hd)
  have he := B.ok 0 _ _ v u hp hp (fun i => by simpa using B.pos.le)
    (fun i hi _ => by simpa [hv i hi] using B.pos.le)
  rw [hB,twist_zero,one_mul] at he
  exact (half_lt_self hd).not_ge he

def weights (x : Params) (i : Bool) :=
  if i then clamp (2*x.1.val) else clamp (2*(1-x.1.val))

theorem peaked (x : Params) : Peaked (weights x) := by
  refine ⟨fun i => by cases i <;> exact clamp_mem _,?_⟩
  rcases le_total (1/2 : ℝ) x.1.val with h|h
  · exact ⟨true,min_eq_left (le_max_of_le_right (by linarith))⟩
  exact ⟨false,min_eq_left (le_max_of_le_right (by linarith))⟩

def points (H : Torus → Spin) (x : Params) (i : Bool) :=
  if i then H x.2.2 else H x.2.1

theorem glue (ha : Smooth A) {H : Torus → Spin} (hH : Continuous H) :
    ∃ P : Spin → Spin, Continuous P ∧ ∀ x, P (flatten x) = A.g (weights x) (points H x) := by
  apply compact_descent flatten_cont flatten_onto
  · refine glue_cont ha ?_ ?_ peaked
    · apply continuous_pi
      intro i
      cases i <;> simp only [weights,Bool.false_eq_true,↓reduceIte,clamp] <;> fun_prop
    apply continuous_pi
    intro i
    cases i
    · exact hH.comp continuous_snd.fst
    exact hH.comp continuous_snd.snd
  intro x y he
  obtain ⟨ht,hu,hv⟩ := flatten_fiber _ _ he
  have hw : weights y = weights x := by unfold weights; rw [ht]
  rw [hw]
  apply glue_eq ha (peaked x)
  intro i hi
  cases i
  · exact congrArg H (hu (fun hx => by norm_num [weights,clamp,hx] at hi))
  exact congrArg H (hv (fun hx => by norm_num [weights,clamp,hx] at hi))

end Katznelson.Glasner
end
end

/-! ## Glasner.Bridge -/

/-! One step: lift all prescribed old powers together, adding an entire Bohr test for the first power. -/
section
noncomputable section
namespace Katznelson.Glasner
open Spin Tower FiniteRotation Sphere

structure Bridge (L m d : ℕ) (δ η : ℝ) where
  n : ℕ
  order : 2 ≤ n
  S : Set ℤ
  bound : ∀ t ∈ S, |(t:ℝ)| ≤ n
  test : UniformTest d η S
  P : Spin → Spin
  cont : Continuous P
  old : ∀ t : ℤ, |(t:ℝ)| ≤ L → ∀ z, dist (P (twist n t * z)) (twist m t * P z) ≤ δ
  fresh : ∀ t ∈ S, ∀ z, dist (P (twist n t * z)) (twist m 1 * P z) ≤ δ

theorem bridge {L m : ℕ} (hL : 0 < L) (hm : 2 ≤ m) (d : ℕ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) : Nonempty (Bridge L m d δ η) := by
  obtain ⟨A,hA⟩ := smooth hm hδ
  have hs := A.order
  have hp : 0 < A.s := by omega
  obtain ⟨V⟩ := signal (mul_pos hp hL) hs d A.pos hη
  obtain ⟨H,hH,ho,hn⟩ := clock V hs (dvd_mul_right _ _)
  obtain ⟨P,hP,he⟩ := glue hA hH
  have h (t a : ℤ) (ht : ∀ x, dist (H (t • root V.N + x)) (twist A.s a * H x) < A.tol)
      (z : Spin) : dist (P (twist V.N t * z)) (twist m a * P z) ≤ δ := by
    obtain ⟨x,rfl⟩ := flatten_onto z
    rw [twist,← flatten_shift,he,he]
    apply A.ok _ _ _ _ _ (peaked _) (peaked _)
    · intro i
      change |weights x i - weights x i| ≤ _
      simpa using A.pos.le
    intro i _ _
    cases i
    · exact (ht _).le
    exact (ht _).le
  have hle : A.s ≤ V.N := Nat.le_of_dvd V.pos (dvd_trans (dvd_mul_right _ _) V.divides)
  refine ⟨⟨V.N,hs.trans hle,V.S,fun t ht => (V.legal t ht).2.2.le,
    V.tests,P,hP,fun t ht => h t t (ho t ?_),fun t ht => h t 1 (hn t ht)⟩⟩
  exact ht.trans (by exact_mod_cast Nat.le_mul_of_pos_left L hp)

end Katznelson.Glasner
end
end

/-! ## Glasner.Stages -/

/-! Construct stages with a decreasing reserve of error. The modulus for
the existing map is chosen before asking for a new period. -/
section
noncomputable section
namespace Katznelson.Glasner
open Spin Tower FiniteRotation Filter Topology

structure Stage where
  m : ℕ
  ord : 2 ≤ m
  L : ℕ
  pos : 0 < L
  F : Spin → Spin
  cont : Continuous F

def start : Stage := ⟨4,by decide,1,by decide,id,continuous_id⟩

def sep : ℝ := dist (twist 4 1) 1

theorem sep_pos : 0 < sep := by
  apply dist_pos.mpr
  intro he
  have h : ch 1 (root 4) = 1 := by
    have hx := pixel_rotate 4 1 1 false
    rw [he,one_mul] at hx
    have hz : pixel 1 false = 1 := rfl
    rwa [hz,mul_one,eq_comm] at hx
  exact ch_one_ne (by simpa using root_nonzero (q := 4) (n := 1) (by decide) (by decide)) h

structure Next (A : Stage) (d : ℕ) (c η : ℝ) where
  B : Stage
  extend : A.L ≤ B.L
  S : Set ℤ
  bound : ∀ t ∈ S, |(t:ℝ)| ≤ B.L
  test : UniformTest d η S
  P : Spin → Spin
  base : ∀ z, B.F z = A.F (P z)
  old : ∀ t : ℤ, |(t:ℝ)| ≤ A.L → ∀ z,
    dist (B.F (twist B.m t * z)) (A.F (twist A.m t * P z)) ≤ c
  fresh : ∀ t ∈ S, ∀ z, dist (B.F (twist B.m t * z)) (A.F (twist A.m 1 * P z)) ≤ c

theorem advance (A : Stage) (d : ℕ) {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    Nonempty (Next A d c η) := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous A.cont) c hc
  obtain ⟨V⟩ := bridge A.pos A.ord d (half_pos hδ) hη
  let B : Stage := ⟨V.n,V.order,max A.L V.n,lt_of_lt_of_le A.pos (le_max_left _ _),
    A.F ∘ V.P,A.cont.comp V.cont⟩
  refine ⟨⟨B,le_max_left _ _,V.S,fun t ht => (V.bound t ht).trans ?_,V.test,V.P,
    fun _ => rfl,fun t ht z => (hu ((V.old t ht z).trans_lt (half_lt_self hδ))).le,
    fun t ht z => (hu ((V.fresh t ht z).trans_lt (half_lt_self hδ))).le⟩⟩
  exact_mod_cast (le_max_right A.L V.n)

structure Ladder where
  r : ℕ → ℝ
  pos : ∀ k, 0 < r k
  dec : StrictAnti r
  small : Tendsto r atTop (𝓝 0)
  init : r 0 = sep/2
  A : ℕ → Stage
  base : A 0 = start
  E : ∀ k, Next (A k) (k+1) (r k - r (k+1)) (r k)
  step : ∀ k, A (k+1) = (E k).B

theorem ladder : Nonempty Ladder := by
  let r (k : ℕ) := sep/2 * (1/2:ℝ)^k
  have hp (k : ℕ) : 0 < r k := by have := sep_pos; unfold r; positivity
  have hm : StrictAnti r := strictAnti_nat_of_succ_lt fun k => by
    have : r (k+1) = r k*(1/2) := by unfold r; rw [pow_succ,mul_assoc]
    rw [this]
    linarith [hp k]
  have hs : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (sep/2)
  let L (k : ℕ) (B : Stage) := Classical.choice
    (advance B (k+1) (sub_pos.mpr (hm (Nat.lt_succ_self k))) (hp k))
  let A : ℕ → Stage := Nat.rec start fun k B => (L k B).B
  exact ⟨r,hp,hm,hs,by simp [r],A,rfl,fun k => L k (A k),fun _ => rfl⟩

end Katznelson.Glasner
end
end

/-! ## Glasner.Bounds -/

/-! Uniform lower and upper bounds, by induction with a telescoping error budget.
The estimates apply at every point of every sphere. -/
section
noncomputable section
namespace Katznelson.Glasner
open Spin Tower FiniteRotation

namespace Ladder
variable (C : Ladder)

theorem long : Monotone (fun k => (C.A k).L) := by
  apply monotone_nat_of_le_succ
  intro k
  change (C.A k).L ≤ (C.A (k+1)).L
  rw [C.step]
  exact (C.E k).extend

theorem one (k : ℕ) : |((1:ℤ):ℝ)| ≤ (C.A k).L := by
  simpa using (show (1:ℝ) ≤ (C.A k).L by exact_mod_cast (C.A k).pos)

theorem apart (n : ℕ) (z : Spin) : sep/2 + C.r n ≤
    dist ((C.A n).F (twist (C.A n).m 1 * z)) ((C.A n).F z) := by
  induction n generalizing z with
  | zero =>
    rw [C.base,C.init,add_halves]
    change sep ≤ dist (twist 4 1 * z) z
    simpa [sep] using (spin_right (twist 4 1) 1 z).ge
  | succ n ih =>
    rw [C.step n,(C.E n).base z]
    have he := (C.E n).old 1 (C.one n) z
    have hi := ih ((C.E n).P z)
    have h := dist_triangle
      ((C.A n).F (twist (C.A n).m 1 * (C.E n).P z))
      ((C.E n).B.F (twist (C.E n).B.m 1 * z))
      ((C.A n).F ((C.E n).P z))
    rw [dist_comm] at he
    linarith

def delta (k n : ℕ) (t : ℤ) (z : Spin) : Prop :=
  dist ((C.A n).F (twist (C.A n).m t * z)) ((C.A n).F (twist (C.A n).m 1 * z))
    ≤ 2 * (C.r k - C.r n)

theorem held {k : ℕ} {t : ℤ} (ht : t ∈ (C.E k).S) {n : ℕ} (hn : k+1 ≤ n)
    (z : Spin) : C.delta k n t z := by
  induction n,hn using Nat.le_induction generalizing z with
  | base =>
    rw [delta,C.step]
    exact (dist_triangle_right _ _ _).trans
      ((add_le_add ((C.E k).fresh t ht z) ((C.E k).old 1 (C.one k) z)).trans (by linarith))
  | succ n hn ih =>
    have hle : |(t:ℝ)| ≤ (C.A n).L := by
      apply le_trans _ (Nat.cast_le.mpr (C.long hn))
      change _ ≤ ((C.A (k+1)).L:ℝ)
      rw [C.step]
      exact (C.E k).bound t ht
    rw [delta,C.step]
    have hi := ih ((C.E n).P z)
    unfold delta at hi
    exact (dist_triangle4_right _ _ _ _).trans
      ((add_le_add (add_le_add ((C.E n).old t hle z) ((C.E n).old 1 (C.one n) z))
        hi).trans (by linarith))

end Ladder

end Katznelson.Glasner
end
end

/-! ## Glasner.Compact -/

/-! Compactness of the two-sided shift limit. Use only the periodic words and their translates. -/
section
noncomputable section
namespace Katznelson.Glasner
open Spin Tower FiniteRotation Set

namespace Ladder
variable (C : Ladder)

abbrev Word := ℤ → Spin

def move : System Word where
  run s p := fun q => p (s+q)
  zero p := by simp
  add s t p := by simp [add_comm s t,add_assoc]
  cont s := continuous_pi fun q => continuous_apply _

def sample (n : ℕ) (x : ℤ) : Word := fun t => (C.A n).F (twist (C.A n).m (t+x))

def tail (k : ℕ) : Set Word := {p | ∃ n ≥ k, ∃ x : ℤ, C.sample n x = p}

def omegaSpace : Set Word := ⋂ k : ℕ, closure (C.tail k)

theorem closed : IsClosed C.omegaSpace := isClosed_iInter fun _ => isClosed_closure

theorem stable : move.Invariant C.omegaSpace := by
  intro i p hp
  refine mem_iInter.mpr fun k => ?_
  have h : MapsTo (move i) (C.tail k) (C.tail k) := by
    rintro _ ⟨n,hn,x,rfl⟩
    exact ⟨n,hn,x+i,by funext t; change _ = (C.A n).F (twist (C.A n).m (i+t+x)); unfold sample; rw [show t+(x+i) = i+t+x by omega]⟩
  exact h.closure (move.cont i) (mem_iInter.mp hp k)

instance inhabited : Nonempty C.omegaSpace := by
  have hn (k : ℕ) : (closure (C.tail k)).Nonempty :=
    ⟨C.sample k 0,subset_closure ⟨k,le_rfl,0,rfl⟩⟩
  have hd (k : ℕ) : closure (C.tail (k+1)) ⊆ closure (C.tail k) := by
    apply closure_mono
    rintro p ⟨n,hn,h⟩
    exact ⟨n,by omega,h⟩
  exact (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
    hd hn isClosed_closure.isCompact (fun _ => isClosed_closure)).to_subtype

instance compactSpace : CompactSpace C.omegaSpace :=
  isCompact_iff_compactSpace.mp C.closed.isCompact

abbrev system := move.Restricted _ C.stable


theorem transfer {D : Set Word} (h : IsClosed D) (k : ℕ)
    (he : ∀ n ≥ k, ∀ x, C.sample n x ∈ D) (p : C.omegaSpace) :
    p.val ∈ D := by
  have ht : C.tail k ⊆ D := by
    rintro _ ⟨n,hn,x,rfl⟩
    exact he _ hn _
  exact closure_minimal ht h (mem_iInter.mp p.property k)


end Ladder

end Katznelson.Glasner
end
end

/-! ## Glasner.Limit -/

/-! Closed displacement inequalities on the limiting subshift. -/
section
noncomputable section
namespace Katznelson.Glasner
open Spin Tower FiniteRotation

namespace Ladder
variable (C : Ladder)

theorem gap (p : C.omegaSpace) : sep/2 ≤ dist (p.val 1) (p.val 0) := by
  refine C.transfer (D := {f | sep/2 ≤ dist (f 1) (f 0)})
    (isClosed_le continuous_const ((continuous_apply _).dist (continuous_apply _))) 0 ?_ p
  intro n _ x
  change sep/2 ≤ dist ((C.sample n x) 1) ((C.sample n x) 0)
  rw [sample,sample,zero_add,twist_add]
  exact (le_add_of_nonneg_right (C.pos n).le).trans (C.apart n _)

theorem free (p : C.omegaSpace) : C.system 1 p ≠ p := by
  intro h
  have he := congrArg (fun q : C.omegaSpace => q.val 0) h
  change p.val (1+0) = p.val 0 at he
  rw [add_zero] at he
  have ht := C.gap p
  rw [he,dist_self] at ht
  exact (half_pos sep_pos).not_ge ht

theorem near {k : ℕ} {t : ℤ} (ht : t ∈ (C.E k).S) (p : C.omegaSpace) (q : ℤ) :
    dist (p.val (t+q)) (p.val (1+q)) ≤ 2*C.r k := by
  refine C.transfer (D := {f | dist (f (t+q)) (f (1+q)) ≤ 2*C.r k})
    (isClosed_le ((continuous_apply _).dist (continuous_apply _)) continuous_const) (k+1) ?_ p
  intro n hn x
  change dist ((C.sample n x) (t+q)) ((C.sample n x) (1+q)) ≤ _
  simp only [sample,add_assoc,twist_add]
  have he := C.held ht hn (twist (C.A n).m (q+x))
  unfold delta at he
  rw [twist_add] at he
  exact he.trans (by linarith [C.pos n])

end Ladder

end Katznelson.Glasner
end
end

/-! ## Glasner.Convergence -/

/-! Uniform coordinate control implies compact-open convergence, including the inverses.
Compactness of the domain rules out escaping counterexamples. -/
section
noncomputable section
namespace Katznelson.Glasner
open Spin Tower FiniteRotation Set Filter Topology

namespace Ladder
variable (C : Ladder)

theorem map_limit {u : ℕ → C(C.omegaSpace,C.omegaSpace)}
    {v : C(C.omegaSpace,C.omegaSpace)} (h : ∀ (n : ℕ) (x : C.omegaSpace) (q : ℤ),
      dist ((v x).val q) ((u n x).val q) ≤ 2*C.r n) :
    Tendsto u atTop (𝓝 v) := by
  apply ContinuousMap.tendsto_nhds_compactOpen.mpr
  intro K hK U hU hv
  by_contra hn
  have hb : ∀ i : ℕ, ∃ n ≥ i, ∃ x ∈ K, u n x ∉ U := by
    intro i
    obtain ⟨n,hi,he⟩ := frequently_atTop.mp (not_eventually.mp hn) i
    unfold MapsTo at he
    push Not at he
    exact ⟨n,hi,he⟩
  choose n hn x hx hbad using hb
  obtain ⟨y,hy,φ,hφ,hlim⟩ := hK.tendsto_subseq hx
  have ha : Tendsto (n ∘ φ) atTop atTop :=
    (tendsto_atTop_mono hn tendsto_id).comp hφ.tendsto_atTop
  have hu : Tendsto (fun j => u (n (φ j)) (x (φ j))) atTop (𝓝 (v y)) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro q
    have hq : Continuous (fun p : C.omegaSpace => (v p).val q) :=
      (continuous_apply q).comp v.continuous.subtype_val
    apply (hq.continuousAt.tendsto.comp hlim).congr_dist
    have hsmall : Tendsto (fun i => 2 * C.r (n (φ i))) atTop (𝓝 0) := by
      simpa only [mul_zero,Function.comp_def] using (C.small.comp ha).const_mul 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsmall
      (fun _ => dist_nonneg) (fun i => h _ _ q)
  obtain ⟨j,hj⟩ := (hu.eventually (hU.mem_nhds (hv hy))).exists
  exact hbad (φ j) hj

theorem converge {u : ℕ → ℤ} (hu : ∀ n, u n ∈ (C.E n).S) :
    Tendsto (fun n => C.system.homeo (u n)) atTop (𝓝 (C.system.homeo 1)) := by
  apply graph_emb.toIsInducing.tendsto_nhds_iff.mpr
  apply Tendsto.prodMk_nhds
  · apply C.map_limit
    intro n x q
    rw [dist_comm]
    exact C.near (hu n) x q
  apply C.map_limit
  intro n x q
  change dist (x.val (-1+q)) (x.val (-u n+q)) ≤ _
  have h := C.near (hu n) x (q-u n-1)
  rw [show u n + (q-u n-1) = -1+q by omega,
      show 1 + (q-u n-1) = -u n+q by omega] at h
  exact h

end Ladder

end Katznelson.Glasner
end
end

/-! ## Glasner.Result -/

/-! The simultaneous limits kill every character of the monothetic Polish group.
Nothing here assumes the existence of a solution to a recurrence problem. -/
section
noncomputable section
namespace Katznelson.Glasner
open Spin Tower FiniteRotation Set Filter Topology TopologicalSpace

namespace Ladder
variable (C : Ladder)

abbrev G := hull (C.system.homeo 1)
abbrev t : C.G := gen (C.system.homeo 1)

theorem simultaneous (α : Torus) :
    ∃ u : ℕ → ℤ, Tendsto (fun k => C.t ^ u k) atTop (𝓝 C.t) ∧
      Tendsto (fun k => u k • α) atTop (𝓝 0) := by
  have ht (k : ℕ) : ∃ n ∈ (C.E k).S, ‖n • α‖ < C.r k := by
    obtain ⟨n,hn,hb⟩ := (C.E k).test (fun _ => α)
    exact ⟨n,hn,hb 0⟩
  choose u hu hs using ht
  refine ⟨u,?_,?_⟩
  · apply tendsto_subtype_rng.mpr
    change Tendsto (fun n => C.system.homeo 1 ^ u n) atTop (𝓝 (C.system.homeo 1))
    simp_rw [powers]
    exact C.converge hu
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds C.small
    (fun _ => dist_nonneg) (fun i => by simpa using (hs i).le)

theorem no_characters (χ : C.G →* Circle) (hc : Continuous χ) : χ = 1 := by
  obtain ⟨α,hα⟩ := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).surjective (χ C.t)
  rw [AddCircle.homeomorphCircle_apply] at hα
  obtain ⟨u,hu,hs⟩ := C.simultaneous α
  have h1 : Tendsto (fun n => χ (C.t ^ u n)) atTop (𝓝 (χ C.t)) :=
    (hc.tendsto C.t).comp hu
  have h2 : Tendsto (fun n => χ (C.t ^ u n)) atTop (𝓝 1) := by
    simp_rw [map_zpow,← hα,← AddCircle.toCircle_zsmul]
    simpa [Function.comp_def] using (AddCircle.continuous_toCircle.tendsto (0 : Torus)).comp hs
  have hχ : χ C.t = 1 := tendsto_nhds_unique h1 h2
  have hd : DenseRange (fun n : ℤ => C.t ^ n) := dense_powers _
  have he : (fun g => χ g) = (fun _ => (1 : Circle)) := by
    apply hd.equalizer hc continuous_const
    funext n
    simp [hχ]
  exact MonoidHom.ext fun g => congrFun he g

def act (g : C.G) (x : C.omegaSpace) := g.val x

theorem act_cont : Continuous (Function.uncurry C.act) :=
  eval_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

end Ladder

/-- Glasner's group. The action is exhibited by a jointly continuous function
satisfying both action laws. Its topological generator has no fixed point. -/
theorem glasner :
    ∃ (G : Type) (_ : TopologicalSpace G) (_ : Group G), IsTopologicalGroup G ∧
      PolishSpace G ∧ (∀ x y : G, x*y = y*x) ∧
      (∀ χ : G →* Circle, Continuous χ → χ = 1) ∧
      ∃ g : G, DenseRange (fun n : ℤ => g ^ n) ∧
        ∃ (X : Type) (_ : TopologicalSpace X), Nonempty X ∧ CompactSpace X ∧
          MetrizableSpace X ∧ ∃ a : G → X → X, Continuous (Function.uncurry a) ∧
            (∀ x, a 1 x = x) ∧ (∀ h k x, a (h*k) x = a h (a k x)) ∧
            ∀ x, a g x ≠ x := by
  obtain ⟨C⟩ := ladder
  exact ⟨C.G,inferInstance,inferInstance,inferInstance,hull_polish _,hull_comm _,
    C.no_characters,C.t,dense_powers _,C.omegaSpace,inferInstance,inferInstance,
    inferInstance,inferInstance,C.act,C.act_cont,fun _ => rfl,fun _ _ _ => rfl,C.free⟩

end Katznelson.Glasner
end
end
