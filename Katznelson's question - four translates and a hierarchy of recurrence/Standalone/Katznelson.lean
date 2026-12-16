module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.Ergodic.Extreme
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Dynamics.Minimal
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Order.Minimal
public import Mathlib.Order.PiLex
public import Mathlib.Order.Zorn
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.UrysohnsLemma

/-! # Katznelson's question - four translates and a hierarchy of recurrence

Local review draft. See the theorem index for scope and hypotheses.
Adapted material in Extreme is credited there; see LICENSE. -/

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

def Returns (R : Set ℕ) (U : Set X) : Prop :=
  ∃ n ∈ R, 0 < n ∧ ∃ x ∈ U, T n x ∈ U

def Recurrent (R : Set ℕ) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → T.Returns R U

def Cover (q : ℕ) (U : Set X) : Prop :=
  ∃ a : Fin q → ℤ, ∀ x, ∃ i, T (a i) x ∈ U

variable {T} {R : Set ℕ} {q : ℕ}

theorem cover_return [Nonempty X] (hc : ¬ Colorable R q)
    (U : Fin q → Set X) (cov : ∀ x, ∃ j, x ∈ U j) :
    ∃ j, T.Returns R (U j) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  choose c h using fun k : ℤ => cov (T k x)
  by_contra hno
  apply hc
  refine ⟨c, fun n hn hpos i he => hno ⟨c i,n,hn,hpos,T i x,h i,?_⟩⟩
  rw [← T.add, add_comm]
  exact he ▸ h (i+n)

theorem cover_translate_return [Nonempty X] {U : Set X} (hc : ¬ Colorable R q)
    (cov : T.Cover q U) : T.Returns R U := by
  obtain ⟨a,ha⟩ := cov
  obtain ⟨j,n,hn,hp,x,hx,hy⟩ := cover_return (T := T) hc (fun j => T (a j) ⁻¹' U) ha
  exact ⟨n,hn,hp,T (a j) x,hx, by rw [T.commute]; exact hy⟩

theorem finite_cover [CompactSpace X] (hm : T.Minimal) {U : Set X}
    (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ F : Finset ℤ, ∀ x : X, ∃ j ∈ F, T j x ∈ U := by
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover
    (fun j => T j ⁻¹' U) (fun j => ho.preimage (T.cont j))
    (fun x _ => mem_iUnion.mpr (hm x U ho hne))
  refine ⟨F,fun x => ?_⟩
  obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp (hF (mem_univ x))
  exact ⟨j,hj,hx⟩

end System

def TopRec (R : Set ℕ) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [Nonempty X] (T : System X), T.Minimal → T.Recurrent R

theorem Colorable.mono {R : Set ℕ} {q r : ℕ} (h : Colorable R q) (hle : q ≤ r) :
    Colorable R r := by
  obtain ⟨c,hc⟩ := h
  exact ⟨fun x => Fin.castLE hle (c x),fun n hn hp i he =>
    hc n hn hp i (Fin.castLE_injective hle he)⟩

theorem Bohr.no_three {R : Set ℕ} (h : Bohr R) {q : ℕ} (hq : q ≤ 3) :
    ¬ Colorable R q :=
  fun hc => tests_not_colorable (h 1 (by decide) (1/3) (by norm_num))
    (by decide) (show 0 < 3 by decide) le_rfl (by norm_num) (hc.mono hq)

end Katznelson
end
end

/-! ## Katznelson.Extreme -/

/- Adapted from Szemeredi/Maximize.lean in the Lean-Certificates project
   (Apache-2.0). Changes: namespace and arbitrary compact restriction-stable
   faces in place of the original clopen objective. -/








section
noncomputable section

open Set MeasureTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal

namespace Katznelson
/-!
## Existence of an extreme maximizer

We work with a family of continuous real coordinates separating points.
This avoids imposing any vector-space structure on probability measures.
A face is a nonempty closed subset of the original compact set which
contains both ends of every proper convex decomposition of one of its points.
-/

private theorem endpoints_at_max {a b x y z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (heq : x = a * y + b * z) (hy : y ≤ x) (hz : z ≤ x) :
    y = x ∧ z = x := by
  have hm : a * x + b * x = x := by rw [← add_mul, hab, one_mul]
  constructor
  · refine hy.antisymm (le_of_not_gt fun h ↦ ?_)
    have hh := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha)
      (mul_le_mul_of_nonneg_left hz hb.le)
    exact hh.ne (heq.symm.trans hm.symm)
  · refine hz.antisymm (le_of_not_gt fun h ↦ ?_)
    have hh := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hy ha.le)
      (mul_lt_mul_of_pos_left h hb)
    exact hh.ne (heq.symm.trans hm.symm)

private theorem extreme_maximizer {Y I : Type*} [TopologicalSpace Y] [T2Space Y]
    (K : Set Y) (hK : IsCompact K) (hne : K.Nonempty)
    (f : I → Y → ℝ) (hc : ∀ i, Continuous (f i))
    (hsep : ∀ x y, (∀ i, f i x = f i y) → x = y) (i₀ : I) :
    ∃ x ∈ K, (∀ y ∈ K, f i₀ y ≤ f i₀ x) ∧
      ∀ y ∈ K, ∀ z ∈ K, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
        (∀ i, f i x = a * f i y + b * f i z) → y = x := by
  let faces : Set (Set Y) := {A | A.Nonempty ∧ IsClosed A ∧ A ⊆ K ∧
    ∀ x ∈ A, ∀ y ∈ K, ∀ z ∈ K, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      (∀ i, f i x = a * f i y + b * f i z) → y ∈ A ∧ z ∈ A}
  have cut : ∀ A ∈ faces, ∀ i : I,
      ∃ B ∈ faces, B ⊆ A ∧ ∀ x ∈ B, ∀ y ∈ A, f i y ≤ f i x := by
    intro A hA i
    obtain ⟨u, hu, hmax⟩ :=
      (hK.of_isClosed_subset hA.2.1 hA.2.2.1).exists_isMaxOn hA.1 (hc i).continuousOn
    have hle := isMaxOn_iff.mp hmax
    refine ⟨A ∩ {x | f i x = f i u}, ⟨⟨u, hu, rfl⟩, hA.2.1.inter
      (isClosed_eq (hc i) continuous_const), inter_subset_left.trans hA.2.2.1, ?_⟩,
      inter_subset_left, ?_⟩
    · intro x hx y hy z hz a b ha hb hab heq
      obtain ⟨hy', hz'⟩ := hA.2.2.2 x hx.1 y hy z hz a b ha hb hab heq
      have hx' : f i x = f i u := hx.2
      obtain ⟨hyx, hzx⟩ := endpoints_at_max ha hb hab (heq i)
        ((hle y hy').trans hx'.ge) ((hle z hz').trans hx'.ge)
      exact ⟨⟨hy', hyx.trans hx'⟩, ⟨hz', hzx.trans hx'⟩⟩
    · intro x hx y hy
      exact (hle y hy).trans (show f i x = f i u from hx.2).ge
  have hbase : K ∈ faces := by
    refine ⟨hne, hK.isClosed, Subset.rfl, ?_⟩
    intro x _ y hy z hz _ _ _ _ _ _
    exact ⟨hy, hz⟩
  obtain ⟨K₀, hK₀, _, hopt⟩ := cut K hbase i₀
  have hchain : ∀ c ⊆ faces, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ B ∈ faces, ∀ A ∈ c, B ⊆ A := by
    intro c hc' hd hn
    refine ⟨⋂₀ c, ⟨?_, isClosed_sInter fun A hA ↦ (hc' hA).2.1, ?_, ?_⟩,
      fun A hA ↦ sInter_subset_of_mem hA⟩
    · have : Nonempty c := hn.to_subtype
      rw [sInter_eq_iInter]
      refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
        (fun A B ↦ ?_) (fun A ↦ (hc' A.property).1)
        (fun A ↦ hK.of_isClosed_subset (hc' A.property).2.1 (hc' A.property).2.2.1)
        (fun A ↦ (hc' A.property).2.1)
      obtain h | h := hd.total A.property B.property
      exacts [⟨A, Subset.rfl, h⟩, ⟨B, h, Subset.rfl⟩]
    · obtain ⟨A, hA⟩ := hn
      exact (sInter_subset_of_mem hA).trans (hc' hA).2.2.1
    · intro x hx y hy z hz a b ha hb hab heq
      have h : ∀ A ∈ c, y ∈ A ∧ z ∈ A := fun A hA ↦
        (hc' hA).2.2.2 x (mem_sInter.mp hx A hA) y hy z hz a b ha hb hab heq
      exact ⟨mem_sInter.mpr (fun A hA ↦ (h A hA).1),
        mem_sInter.mpr (fun A hA ↦ (h A hA).2)⟩
  obtain ⟨F, hF₀, hmin⟩ := zorn_superset_nonempty faces hchain K₀ hK₀
  have hF : F ∈ faces := hmin.prop
  obtain ⟨x, hx⟩ := hF.1
  refine ⟨x, hF.2.2.1 hx, hopt x (hF₀ hx), ?_⟩
  intro y hy z hz a b ha hb hab heq
  have hy' := (hF.2.2.2 x hx y hy z hz a b ha hb hab heq).1
  apply hsep
  intro i
  obtain ⟨B, hB, hBF, hbest⟩ := cut F hF i
  have hFB : F ⊆ B := hmin.2 hB hBF
  exact (hbest x (hFB hx) y hy').antisymm (hbest y (hFB hy') x hx)

/-- Invariant laws form a closed subset of the weak topology. There is no need for
invertibility of the maps or even a multiplication on their index set. -/
theorem invariant_laws_closed {S X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] (T : S → X → X) (hT : ∀ s, Continuous (T s)) :
    IsClosed {μ : ProbabilityMeasure X | ∀ s, MeasurePreserving (T s) (μ : Measure X) μ} := by
  have heq : {μ : ProbabilityMeasure X | ∀ s, MeasurePreserving (T s) (μ : Measure X) μ} =
      ⋂ s, {μ : ProbabilityMeasure X | μ.map (T s) = μ} := by
    ext μ
    rw [mem_iInter, mem_ofPred_eq]
    constructor
    · intro h s
      exact ProbabilityMeasure.toMeasure_injective (h s).map_eq
    · intro h s
      exact ⟨(hT s).measurable, congrArg ProbabilityMeasure.toMeasure
        (show μ.map (T s) = μ from h s)⟩
  rw [heq]
  exact isClosed_iInter fun s ↦ isClosed_eq (ProbabilityMeasure.continuous_map (hT s)) continuous_id

def restrictedLaw {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X)
    (A : Set X) (h : (μ : Measure X) A ≠ 0) : ProbabilityMeasure X :=
  ⟨ProbabilityTheory.cond (μ : Measure X) A, ProbabilityTheory.cond_isProbabilityMeasure h⟩

theorem restrictedLaw_preserving {X : Type*} [MeasurableSpace X]
    {μ : ProbabilityMeasure X} {A : Set X} (h : (μ : Measure X) A ≠ 0) (hA : MeasurableSet A)
    {t : X → X} (ht : MeasurePreserving t (μ : Measure X) μ)
    (hinv : t ⁻¹' A =ᵐ[(μ : Measure X)] A) :
    MeasurePreserving t (restrictedLaw μ A h : Measure X) (restrictedLaw μ A h) := by
  have hp := ht.restrict_preimage hA
  rw [Measure.restrict_congr_set hinv] at hp
  exact hp.smul_measure (((μ : Measure X) A)⁻¹)

theorem restrictedLaw_integral {X : Type*} [MeasurableSpace X]
    {μ : ProbabilityMeasure X} {A : Set X} (h : (μ : Measure X) A ≠ 0) (g : X → ℝ) :
    (μ : Measure X).real A * (∫ x, g x ∂(restrictedLaw μ A h : Measure X)) =
      ∫ x in A, g x ∂(μ : Measure X) := by
  rw [measureReal_def, ← smul_eq_mul, ← integral_smul_measure]
  have heq : (μ : Measure X) A • (restrictedLaw μ A h : Measure X) =
      (μ : Measure X).restrict A := by
    change (μ : Measure X) A • (((μ : Measure X) A)⁻¹ • (μ : Measure X).restrict A) = _
    rw [smul_smul, ENNReal.mul_inv_cancel h (measure_ne_top _ _), one_smul]
  rw [heq]

namespace System
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] (T : System X)

def InvariantLaw (μ : ProbabilityMeasure X) :=
  ∀ j, MeasurePreserving (T j) (μ : Measure X) μ

def ErgodicLaw (μ : ProbabilityMeasure X) :=
  T.InvariantLaw μ ∧ ∀ A : Set X, MeasurableSet A →
    (∀ j, (T j) ⁻¹' A =ᵐ[(μ : Measure X)] A) →
    (μ : Measure X) A = 0 ∨ (μ : Measure X) Aᶜ = 0

def Boundary : Set (ProbabilityMeasure X) := {μ | T.ErgodicLaw μ}

theorem law_closed [MetrizableSpace X] [BorelSpace X] :
    IsClosed {μ | T.InvariantLaw μ} :=
  invariant_laws_closed T.run T.cont

theorem select_ergodic [CompactSpace X] [MetrizableSpace X] [BorelSpace X]
    (K : Set (ProbabilityMeasure X)) (hK : IsCompact K) (hne : K.Nonempty)
    (hiK : ∀ μ ∈ K, T.InvariantLaw μ)
    (hres : ∀ μ ∈ K, ∀ A : Set X, ∀ h : (μ : Measure X) A ≠ 0, MeasurableSet A →
      (∀ j, (T j) ⁻¹' A =ᵐ[(μ : Measure X)] A) → restrictedLaw μ A h ∈ K) :
    ∃ μ ∈ K, T.ErgodicLaw μ := by
  let f := fun (g : X →ᵇ ℝ) (μ : ProbabilityMeasure X) ↦ ∫ x, g x ∂(μ : Measure X)
  have hc : ∀ g, Continuous (f g) :=
    fun g ↦ ProbabilityMeasure.continuous_integral_boundedContinuousFunction g
  have hsep : ∀ μ ν, (∀ g, f g μ = f g ν) → μ = ν :=
    fun _ _ he ↦ ProbabilityMeasure.toMeasure_injective
      (ext_of_forall_integral_eq_of_IsFiniteMeasure he)
  obtain ⟨μ,hμ,_,hext⟩ := extreme_maximizer K hK hne f hc hsep 0
  refine ⟨μ,hμ,hiK μ hμ,?_⟩
  intro A hA hi
  by_cases h₁ : (μ : Measure X) A = 0
  · exact Or.inl h₁
  by_cases h₂ : (μ : Measure X) Aᶜ = 0
  · exact Or.inr h₂
  have hr := hres μ hμ A h₁ hA hi
  have hr' := hres μ hμ Aᶜ h₂ hA.compl (fun i => Filter.EventuallyEqSet.compl (hi i))
  have hsum : (μ : Measure X).real A + (μ : Measure X).real Aᶜ = 1 :=
    (measureReal_add_measureReal_compl hA).trans probReal_univ
  have he : restrictedLaw μ A h₁ = μ := by
    refine hext _ hr _ hr' _ _ (ENNReal.toReal_pos h₁ (measure_ne_top _ _))
      (ENNReal.toReal_pos h₂ (measure_ne_top _ _)) hsum ?_
    intro g
    dsimp only [f]
    rw [← measureReal_def, ← measureReal_def, restrictedLaw_integral h₁, restrictedLaw_integral h₂]
    exact (integral_add_compl hA (g.integrable _)).symm
  have hfull : (μ : Measure X) A = 1 := by
    calc
      _ = (restrictedLaw μ A h₁ : Measure X) A :=
        congrArg (fun ν : ProbabilityMeasure X ↦ (ν : Measure X) A) he.symm
      _ = 1 := ProbabilityTheory.cond_apply_self h₁ (measure_ne_top _ _)
  exact Or.inr (by rw [measure_compl hA (measure_ne_top _ _), measure_univ, hfull, tsub_self])

end System

end Katznelson
end
end

/-! ## Katznelson.Cost -/

/-! A substitute for the appeal to ergodic decomposition in Proposition 8.2.
For a countable family of open tests, the cost is lower semicontinuous
and affine with values in the extended nonnegative reals. A finite minimum
has a compact, restriction-stable set of minimizers. -/
section
noncomputable section
namespace Katznelson
open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal

def testWeight (j : ℕ) : ℝ≥0∞ := (2:ℝ≥0∞)⁻¹ ^ j

theorem weight_pos (j : ℕ) : 0 < testWeight j := by
  unfold testWeight
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_pos.mpr (by norm_num : (2:ℝ≥0∞) ≠ ∞)).ne')

theorem weight_ne_top (j : ℕ) : testWeight j ≠ ∞ := by
  unfold testWeight
  finiteness

variable {X : Type} [MeasurableSpace X]

def cost (E : ℕ → ℕ → Set X) (μ : ProbabilityMeasure X) : ℝ≥0∞ :=
  ∑' j : ℕ, testWeight j * ∑' i : ℕ, (μ : Measure X) (E j i)

theorem restriction_identity (μ : ProbabilityMeasure X) {A : Set X}
    (ha : MeasurableSet A) (hp : (μ : Measure X) A ≠ 0)
    (hp' : (μ : Measure X) Aᶜ ≠ 0) :
    (μ : Measure X) = (μ : Measure X) A • (restrictedLaw μ A hp : Measure X) +
      (μ : Measure X) Aᶜ • (restrictedLaw μ Aᶜ hp' : Measure X) := by
  change _ = _ • (_⁻¹ • (μ : Measure X).restrict A) +
    _ • (_⁻¹ • (μ : Measure X).restrict Aᶜ)
  rw [smul_smul,smul_smul,ENNReal.mul_inv_cancel hp (measure_ne_top _ _),
    ENNReal.mul_inv_cancel hp' (measure_ne_top _ _),one_smul,one_smul,
    Measure.restrict_add_restrict_compl ha]

theorem cost_affine (E : ℕ → ℕ → Set X) {μ ν ρ : ProbabilityMeasure X}
    {a b : ℝ≥0∞} (h : (μ : Measure X) = a • (ν : Measure X) + b • (ρ : Measure X)) :
    cost E μ = a * cost E ν + b * cost E ρ := by
  unfold cost
  simp only [h,Measure.add_apply, Measure.smul_apply,smul_eq_mul, ENNReal.tsum_add,
    ENNReal.tsum_mul_left, mul_add]
  simp only [mul_left_comm (testWeight _) a, mul_left_comm (testWeight _) b,
    ENNReal.tsum_mul_left]

theorem cost_left {w u v a b : ℝ≥0∞} (he : w = a*u + b*v)
    (ha : a ≠ 0) (hs : a+b = 1) (hw : w ≠ ∞) (hv : w ≤ v) : u ≤ w := by
  have ha' : a ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (le_trans le_self_add hs.le)
  have hb' : b ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (le_trans le_add_self hs.le)
  by_contra! hu
  have hlt : w < w := calc
    w = a*w + b*w := by rw [← add_mul,hs,one_mul]
    _ < a*u + b*w := ENNReal.add_lt_add_right (ENNReal.mul_ne_top hb' hw)
      (ENNReal.mul_lt_mul_right ha ha' hu)
    _ ≤ a*u + b*v := add_le_add_right (mul_le_mul_right hv b) _
    _ = w := he.symm
  exact lt_irrefl _ hlt

theorem finite_cost {E : ℕ → ℕ → Set X} {μ : ProbabilityMeasure X} {η : ℕ → ℝ≥0∞}
    (hη : ∑' i, η i ≠ ∞) (h : ∀ j i, (μ : Measure X) (E j i) ≤ η i) :
    cost E μ ≠ ∞ := by
  have hle : cost E μ ≤ (∑' j : ℕ, testWeight j) * ∑' i, η i := by
    rw [← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun j => mul_le_mul_right (ENNReal.tsum_le_tsum (h j)) _
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (by unfold testWeight; rw [ENNReal.tsum_geometric_two]; norm_num) hη) hle

theorem cost_tendsto {E : ℕ → ℕ → Set X} {μ : ProbabilityMeasure X} (h : cost E μ ≠ ∞)
    (j : ℕ) : Tendsto (fun i => (μ : Measure X) (E j i)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_atTop_zero_of_tsum_ne_top
  have hf := ne_top_of_le_ne_top h (ENNReal.le_tsum
    (f := fun j => testWeight j * ∑' i, (μ : Measure X) (E j i)) j)
  intro he
  apply hf
  rw [he, ENNReal.mul_top (weight_pos j).ne']

variable [TopologicalSpace X] [MetrizableSpace X] [BorelSpace X]

theorem law_lsc {U : Set X} (hu : IsOpen U) :
    LowerSemicontinuous (fun μ : ProbabilityMeasure X => (μ : Measure X) U) :=
  lowerSemicontinuous_iff_le_liminf.mpr fun x =>
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      (μs := id) (μ := x) tendsto_id hu

theorem cost_lsc {E : ℕ → ℕ → Set X} (h : ∀ j i, IsOpen (E j i)) :
    LowerSemicontinuous (cost E) := by
  apply lowerSemicontinuous_tsum
  intro j
  exact (ENNReal.continuous_const_mul (weight_ne_top j)).comp_lowerSemicontinuous
    (lowerSemicontinuous_tsum fun i => law_lsc (h j i)) (fun _ _ h' => mul_le_mul_right h' _)

theorem System.ergodic_tests [CompactSpace X] {T : System X}
    {E : ℕ → ℕ → Set X} (ho : ∀ j i, IsOpen (E j i))
    {η : ℕ → ℝ≥0∞} (hη : ∑' i, η i ≠ ∞) {ρ : ProbabilityMeasure X}
    (hi : T.InvariantLaw ρ) (h : ∀ j i, (ρ : Measure X) (E j i) ≤ η i) :
    ∃ μ, T.ErgodicLaw μ ∧ ∀ j, Tendsto (fun i => (μ : Measure X) (E j i)) atTop (𝓝 0) := by
  let K := {μ | T.InvariantLaw μ}
  have hK : IsCompact K := T.law_closed.isCompact
  have hC := cost_lsc ho
  obtain ⟨ν,hν,hmin⟩ := (hC.lowerSemicontinuousOn K).exists_isMinOn ⟨ρ,hi⟩ hK
  have hm := isMinOn_iff.mp hmin
  have hn := ne_top_of_le_ne_top (finite_cost hη h) (hm ρ hi)
  let F := K ∩ cost E ⁻¹' Iic (cost E ν)
  have hc : IsCompact F := hK.inter_right (hC.isClosed_preimage _)
  have hf : F.Nonempty := ⟨ν,hν,le_refl (cost E ν)⟩
  suffices hr : ∀ μ ∈ F, ∀ A : Set X, ∀ hp : (μ : Measure X) A ≠ 0, MeasurableSet A →
      (∀ j, (T j) ⁻¹' A =ᵐ[(μ : Measure X)] A) → restrictedLaw μ A hp ∈ F by
    obtain ⟨μ,hμ,he⟩ := T.select_ergodic F hc hf (fun _ h' => h'.1) hr
    exact ⟨μ,he,cost_tendsto (ne_top_of_le_ne_top hn (show cost E μ ≤ cost E ν from hμ.2))⟩
  intro μ hμ A hp ha hA
  have hi' : T.InvariantLaw μ := hμ.1
  have hw : cost E μ ≤ cost E ν := hμ.2
  refine ⟨fun j => restrictedLaw_preserving hp ha (hi' j) (hA j),?_⟩
  change cost E (restrictedLaw μ A hp) ≤ cost E ν
  by_cases hc' : (μ : Measure X) Aᶜ = 0
  · have hfull : (μ : Measure X) A = 1 := by
      simpa [hc'] using (measure_add_measure_compl (μ := (μ : Measure X)) ha)
    have he : restrictedLaw μ A hp = μ := by
      apply ProbabilityMeasure.toMeasure_injective
      change ((μ : Measure X) A)⁻¹ • (μ : Measure X).restrict A = _
      rw [hfull,inv_one,one_smul,Measure.restrict_eq_self_of_ae_mem hc']
    rwa [he]
  have hi'' : T.InvariantLaw (restrictedLaw μ Aᶜ hc') :=
    fun j => restrictedLaw_preserving hc' ha.compl (hi' j) (Filter.EventuallyEqSet.compl (hA j))
  exact le_trans (cost_left (cost_affine E (restriction_identity μ ha hp hc')) hp
    ((measure_add_measure_compl ha).trans measure_univ) (ne_top_of_le_ne_top hn hw)
    (hw.trans (hm _ hi''))) hw

end Katznelson
end
end

/-! ## Katznelson.Mixtures -/

/-! Finite mixtures with equal weights; used both for empirical laws and
the auxiliary finite graphs. -/
section
noncomputable section
namespace Katznelson
open MeasureTheory Set
open scoped ENNReal BoundedContinuousFunction
variable {ι X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def mix (s : Finset ι) (hs : s.Nonempty) (μ : ι → ProbabilityMeasure X) :
    ProbabilityMeasure X :=
  ⟨(s.card : ℝ≥0∞)⁻¹ • ∑ i ∈ s, (μ i : Measure X), by
    constructor
    rw [Measure.smul_apply,Measure.finsetSum_apply,smul_eq_mul]
    simp only [measure_univ,Finset.sum_const,nsmul_eq_mul,mul_one]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hs.card_pos.ne') (by finiteness)⟩

variable {s : Finset ι} (hs : s.Nonempty) (μ : ι → ProbabilityMeasure X)

theorem mix_coe : (mix s hs μ : Measure X) =
    (s.card : ℝ≥0∞)⁻¹ • ∑ i ∈ s, (μ i : Measure X) := rfl

theorem mix_apply (U : Set X) :
    (mix s hs μ : Measure X) U = (s.card : ℝ≥0∞)⁻¹ * ∑ i ∈ s, (μ i : Measure X) U := by
  simp only [mix_coe, Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]

theorem mix_map {f : X → Y} (hf : Measurable f) :
    (mix s hs μ).map f = mix s hs (fun i => (μ i).map f) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [mix_coe,ProbabilityMeasure.toMeasure_map, Measure.map_smul _ hf.aemeasurable,
    Measure.map_finset_sum hf.aemeasurable]

theorem mix_const (ν : ProbabilityMeasure X) : mix s hs (fun _ => ν) = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  ext U _
  rw [mix_apply,Finset.sum_const,nsmul_eq_mul,← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hs.card_pos.ne') (by finiteness),one_mul]

theorem mix_bound {U : Set X} {b : ℝ≥0∞} (h : ∀ i ∈ s, (μ i : Measure X) U ≤ b) :
    (mix s hs μ : Measure X) U ≤ b := by
  rw [mix_apply]
  refine (mul_le_mul_right (Finset.sum_le_sum h) _).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hs.card_pos.ne') (by finiteness),one_mul]

theorem mix_integral [TopologicalSpace X] [OpensMeasurableSpace X] (g : X →ᵇ ℝ) :
    (∫ x, g x ∂(mix s hs μ : Measure X)) =
      (s.card:ℝ)⁻¹ * ∑ i ∈ s, ∫ x, g x ∂(μ i : Measure X) := by
  change (∫ x, g x ∂((s.card : ℝ≥0∞)⁻¹ • ∑ i ∈ s, (μ i : Measure X))) = _
  rw [integral_smul_measure, integral_finsetSum_measure (fun i _ => g.integrable (μ i : Measure X)),
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

def point (x : X) : ProbabilityMeasure X := ⟨Measure.dirac x,inferInstance⟩

theorem point_apply [MeasurableSingletonClass X] (x : X) (U : Set X) :
    (point x : Measure X) U = U.indicator 1 x := Measure.dirac_apply x U

theorem point_map {f : X → Y} (hf : Measurable f) (x : X) :
    (point x).map f = point (f x) :=
  ProbabilityMeasure.toMeasure_injective (by
    rw [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_dirac' hf x)

end Katznelson
end
end

/-! ## Katznelson.Empirical -/

/-! Long averages of translates of arbitrary laws. The starting law
may depend on the length of the interval. -/
section
noncomputable section
namespace Katznelson.System
open MeasureTheory TopologicalSpace Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : System X)

def translates (μ : ProbabilityMeasure X) (n : ℕ) := μ.map (T n)

theorem trans_step (μ : ProbabilityMeasure X) (n : ℕ) :
    (T.translates μ n).map (T 1) = T.translates μ (n+1) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map,translates,translates,
    ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (T.cont _).measurable (T.cont _).measurable]
  congr 1
  ext x
  simp only [Function.comp_apply, ← T.add, Nat.cast_add, Nat.cast_one,add_comm]

def orbitLaw (μ : ProbabilityMeasure X) (n : ℕ) : ProbabilityMeasure X :=
  mix (Finset.range (n+1)) (by simp) (T.translates μ)

theorem orbit_delta (μ : ProbabilityMeasure X) (n : ℕ) (g : X →ᵇ ℝ) :
    (∫ x, g x ∂((T.orbitLaw μ n).map (T 1) : Measure X)) -
      (∫ x, g x ∂(T.orbitLaw μ n : Measure X)) =
    ((n:ℝ)+1)⁻¹ * ((∫ x, g x ∂(T.translates μ (n+1) : Measure X)) -
      ∫ x, g x ∂(T.translates μ 0 : Measure X)) := by
  unfold orbitLaw
  rw [mix_map _ _ (T.cont _).measurable,mix_integral,mix_integral]
  simp only [T.trans_step, Finset.card_range,Nat.cast_add,Nat.cast_one]
  rw [← mul_sub,← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_range_sub (fun i => ∫ x, g x ∂(T.translates μ i : Measure X)) n.succ)

theorem orbit_invariant {μ : ProbabilityMeasure X} (h : μ.map (T 1) = μ) :
    T.InvariantLaw μ := by
  have hnat (n : ℕ) : T.translates μ n = μ := by
    induction n with
    | zero =>
      have he : T ((0 : ℕ) : ℤ) = id := by simp only [Nat.cast_zero]; exact funext T.zero
      apply ProbabilityMeasure.toMeasure_injective
      rw [translates,ProbabilityMeasure.toMeasure_map,he,Measure.map_id]
    | succ n ih => rw [← T.trans_step,ih,h]
  intro j
  refine ⟨(T.cont j).measurable,?_⟩
  rcases le_total 0 j with hj|hj
  · lift j to ℕ using hj
    exact congrArg ProbabilityMeasure.toMeasure (hnat j)
  have hn : (μ : Measure X).map (T (-j)) = μ := by
    convert congrArg ProbabilityMeasure.toMeasure (hnat (-j).toNat) using 1
    rw [translates, ProbabilityMeasure.toMeasure_map, Int.toNat_of_nonneg (by omega)]
  calc
    _ = ((μ : Measure X).map (T (-j))).map (T j) := by rw [hn]
    _ = _ := by
      rw [Measure.map_map (T.cont _).measurable (T.cont _).measurable,
        show T j ∘ T (-j) = id from funext (T.cancel' j),Measure.map_id]

variable [MetrizableSpace X]

theorem weak_invariant (ρ : ℕ → ProbabilityMeasure X) {μ : ProbabilityMeasure X}
    {φ : ℕ → ℕ} (hp : Tendsto φ atTop atTop)
    (hw : Tendsto (fun n => T.orbitLaw (ρ (φ n)) (φ n)) atTop (𝓝 μ)) :
    T.InvariantLaw μ := by
  apply T.orbit_invariant
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  have hw' := ((ProbabilityMeasure.continuous_map (T.cont 1)).tendsto μ).comp hw
  have hd := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw' g).sub
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw g)
  refine sub_eq_zero.mp (tendsto_nhds_unique hd ?_)
  have hb (ν : ProbabilityMeasure X) : ‖∫ x, g x ∂(ν : Measure X)‖ ≤ ‖g‖ := by
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
      (μ := (ν : Measure X)) (f := g) (ae_of_all _ fun x => g.norm_coe_le_norm x)
  refine squeeze_zero_norm (a := fun n => ((φ n : ℝ)+1)⁻¹ * (‖g‖ + ‖g‖)) ?_ ?_
  · intro n
    simp only [Function.comp_apply,orbit_delta,norm_mul,Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < ((φ n : ℝ)+1)⁻¹)]
    gcongr
    exact (abs_sub _ _).trans (add_le_add (hb _) (hb _))
  · have h' : Tendsto (fun n => (φ n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
        (tendsto_natCast_atTop_iff.mpr hp)
    simpa only [zero_mul,Function.comp_apply] using (tendsto_inv_atTop_zero.comp h').mul_const (‖g‖ + ‖g‖)

theorem weak_limit [CompactSpace X] (ρ : ℕ → ProbabilityMeasure X) :
    ∃ μ, T.InvariantLaw μ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => T.orbitLaw (ρ (φ n)) (φ n)) atTop (𝓝 μ) := by
  have : SeparableSpace X := inferInstance
  obtain ⟨μ,_,φ,hφ,hw⟩ := isCompact_univ.tendsto_subseq
    (x := fun n => T.orbitLaw (ρ n) n) (fun _ => mem_univ _)
  exact ⟨μ,T.weak_invariant ρ hφ.tendsto_atTop hw,φ,hφ,hw⟩

theorem invariant_exists [CompactSpace X] [Nonempty X] : ∃ μ, T.InvariantLaw μ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨μ,hμ,_⟩ := T.weak_limit (fun _ => point x)
  exact ⟨μ,hμ⟩

theorem ergodic_exists [CompactSpace X] [Nonempty X] : ∃ μ, T.ErgodicLaw μ := by
  obtain ⟨μ,hμ⟩ := T.invariant_exists
  obtain ⟨ν,_,hν⟩ := T.select_ergodic _ T.law_closed.isCompact ⟨μ,hμ⟩ (fun _ h => h)
    (fun _ h _ hp ha hi i => restrictedLaw_preserving hp ha (h i) (hi i))
  exact ⟨ν,hν⟩

end Katznelson.System
end
end

/-! ## Katznelson.Lift -/

/-! Existence of a lift through a continuous surjection, by finite
Boolean partitions of the target. No measurable section is assumed. -/
section
noncomputable section
namespace Katznelson
open MeasureTheory Filter Topology Set TopologicalSpace Function
open scoped ENNReal

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

theorem law_eq_of_open [MetrizableSpace Y] {μ ν : ProbabilityMeasure Y}
    (h : ∀ V, IsOpen V → (μ : Measure Y) V ≤ (ν : Measure Y) V) : μ = ν := by
  have ht : Tendsto (fun _ : ℕ => ν) atTop (𝓝 μ) :=
    tendsto_of_forall_isOpen_le_liminf' (μs := fun _ => ν) fun V hv => by
      rw [liminf_const]; exact h V hv
  exact tendsto_nhds_unique ht tendsto_const_nhds

omit [TopologicalSpace X] [BorelSpace X] in
theorem finite_matching {f : X → Y} (hf : Surjective f)
    (s : Finset {U : Set Y // IsOpen U}) :
    ∃ g : Y → X, Measurable g ∧ ∀ U ∈ s, (f ∘ g) ⁻¹' U.val = U.val := by
  classical
  let c (y : Y) (i : s) : Prop := y ∈ i.val.val
  have hc : Measurable c := Measurable.of_eval fun i =>
    measurableSet_setOfPred.mp i.val.property.measurableSet
  let r : Y → range c := fun y => ⟨c y,y,rfl⟩
  have hr : Measurable r := hc.subtype_mk
  have h : ∀ t : range c, ∃ x, c (f x) = t.val := by
    rintro ⟨_,y,rfl⟩
    obtain ⟨x,rfl⟩ := hf y
    exact ⟨x,rfl⟩
  choose l hl using h
  refine ⟨l ∘ r,(measurable_of_finite l).comp hr,?_⟩
  intro U hU
  ext y
  exact Iff.of_eq (congrFun (hl (r y)) ⟨U,hU⟩)

theorem lift_law [MetrizableSpace X] [MetrizableSpace Y] [CompactSpace X]
    {f : X → Y} (hf : Continuous f) (hs : Surjective f) (ν : ProbabilityMeasure Y) :
    ∃ μ : ProbabilityMeasure X, μ.map f = ν := by
  let C (U : {U : Set Y // IsOpen U}) := {μ : ProbabilityMeasure X |
    (μ : Measure X) (f ⁻¹' U.val) ≤ (ν : Measure Y) U.val}
  have hc (U) : IsClosed (C U) :=
    (law_lsc (U.property.preimage hf)).isClosed_preimage _
  have hn (s : Finset {U : Set Y // IsOpen U}) : (⋂ i ∈ s, C i).Nonempty := by
    obtain ⟨g,hg,he⟩ := finite_matching hs s
    refine ⟨ν.map g,mem_iInter₂.mpr fun i hi => ?_⟩
    change (ν.map g : Measure X) (f ⁻¹' i.val) ≤ _
    rw [ProbabilityMeasure.map_apply' _ hg.aemeasurable
      (i.property.measurableSet.preimage hf.measurable),← preimage_comp,he i hi]
  obtain ⟨μ,hμ⟩ := CompactSpace.iInter_nonempty hc hn
  refine ⟨μ,law_eq_of_open fun V hv => ?_⟩
  rw [ProbabilityMeasure.map_apply' _ hf.measurable.aemeasurable hv.measurableSet]
  exact mem_iInter.mp hμ ⟨V,hv⟩

end Katznelson
end
end

/-! ## Katznelson.Ergodic -/

/-! The boundary of the simplex of invariant laws uses precisely Mathlib's
measure-theoretic definition of ergodicity of the generator. -/
section
noncomputable section
namespace Katznelson.System
open MeasureTheory Set Function Filter TopologicalSpace
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {T : System X} {μ : ProbabilityMeasure X}

omit [MeasurableSpace X] in
theorem invariant_set {A : Set X} (h : T 1 ⁻¹' A = A) (i : ℤ) : T i ⁻¹' A = A := by
  have hnat (n : ℕ) : T n ⁻¹' A = A := by
    induction n with
    | zero =>
      rw [Nat.cast_zero,show T 0 = id from funext T.zero,preimage_id]
    | succ n ih =>
      rw [Nat.cast_succ,add_comm,show T (1+n) = T 1 ∘ T n from funext (T.add _ _),
        preimage_comp,h,ih]
  rcases le_total 0 i with hi | hi
  · lift i to ℕ using hi
    exact hnat i
  have h' := hnat (-i).toNat
  rw [Int.toNat_of_nonneg (by omega)] at h'
  calc
    _ = T i ⁻¹' (T (-i) ⁻¹' A) := by rw [h']
    _ = _ := by rw [← preimage_comp,show T (-i) ∘ T i = id from funext (T.cancel i),preimage_id]

theorem ErgodicLaw.generator (h : T.ErgodicLaw μ) : Ergodic (T 1) (μ : Measure X) := by
  refine ⟨h.1 1,PreErgodic.of_preimage_eq (h.1 1).quasiMeasurePreserving ?_⟩
  intro A ha hi
  have ht := h.2 A ha (fun i => by rw [invariant_set hi i])
  rw [eventuallyEmptyOrUniv_iff']
  simpa using ht

theorem ergodic_iff [BorelSpace X] : T.ErgodicLaw μ ↔ Ergodic (T 1) (μ : Measure X) := by
  refine ⟨ErgodicLaw.generator,fun h => ⟨T.orbit_invariant
    (ProbabilityMeasure.toMeasure_injective h.toMeasurePreserving.map_eq),?_⟩⟩
  exact fun A ha hi => h.measure_self_or_compl_eq_zero ha.nullMeasurableSet (hi 1)

theorem ErgodicLaw.eq_of_ac {ν : ProbabilityMeasure X}
    (he : T.ErgodicLaw μ) (hi : T.InvariantLaw ν) (hac : (ν : Measure X) ≪ (μ : Measure X)) :
    ν = μ := by
  obtain ⟨c,hc⟩ := he.generator.eq_smul_of_absolutelyContinuous (hi 1) hac
  have h : (1 : ENNReal) = c := by
    simpa using congrArg (fun m : Measure X => m univ) hc
  rw [← h,one_smul] at hc
  exact ProbabilityMeasure.toMeasure_injective hc

end Katznelson.System
end
end

/-! ## Katznelson.Minimal -/

section
noncomputable section
namespace Katznelson.System
open Set
variable {X : Type} [TopologicalSpace X] {T : System X}

theorem Minimal.full (hm : T.Minimal) {A : Set X} (ha : A.Nonempty)
    (hc : IsClosed A) (hi : T.Invariant A) : A = univ := by
  apply eq_univ_of_forall
  obtain ⟨x,hx⟩ := ha
  intro y
  by_contra hy
  obtain ⟨i,h⟩ := hm x _ hc.isOpen_compl ⟨y,hy⟩
  exact h (hi i hx)

theorem of_no_proper {A : Set X} (hc : IsClosed A) (hi : T.Invariant A)
    (hm : ∀ B ⊆ A, B.Nonempty → IsClosed B → T.Invariant B → A ⊆ B) :
    (T.Restricted A hi).Minimal := by
  intro x U ho hn
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨y,hy⟩ := hn
  by_contra! hx
  let B := A ∩ ⋂ i, T i ⁻¹' Vᶜ
  have hB : IsClosed B := hc.inter (isClosed_iInter fun i =>
    hV.isClosed_compl.preimage (T.cont i))
  have hI : T.Invariant B := by
    intro i z hz
    refine ⟨hi i hz.1,mem_iInter.mpr fun j => ?_⟩
    change T j (T i z) ∉ V
    rw [← T.add]
    exact mem_iInter.mp hz.2 (j+i)
  have hN : B.Nonempty := ⟨x.val,x.property,mem_iInter.mpr hx⟩
  have hyB := hm B inter_subset_left hN hB hI y.property
  have hz : T 0 y ∉ V := mem_iInter.mp hyB.2 0
  rw [T.zero] at hz
  exact hz hy

theorem min_inside [CompactSpace X] {A : Set X}
    (ha : A.Nonempty) (hc : IsClosed A) (hi : T.Invariant A) :
    ∃ B ⊆ A, B.Nonempty ∧ IsClosed B ∧ ∃ h : T.Invariant B, (T.Restricted B h).Minimal := by
  let S := {B : Set X | B.Nonempty ∧ IsClosed B ∧ T.Invariant B}
  have hlim : ∀ c ⊆ S, IsChain (fun a b => a ⊆ b) c → c.Nonempty →
      ∃ b ∈ S, ∀ s ∈ c, b ⊆ s := by
    intro c hs hd hn
    have : Nonempty c := hn.to_subtype
    refine ⟨⋂₀ c,⟨?_,isClosed_sInter (fun _ hb => (hs hb).2.1),?_⟩,
      fun _ hb => sInter_subset_of_mem hb⟩
    · exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        (show IsChain (fun a b => a ⊇ b) c from hd.symm).directedOn (fun _ hb => (hs hb).1)
        (fun _ hb => (hs hb).2.1.isCompact) (fun _ hb => (hs hb).2.1)
    · intro i x hx
      exact mem_sInter.mpr fun b hb => (hs hb).2.2 i (mem_sInter.mp hx b hb)
  obtain ⟨B,hsub,⟨hn,hc',hi'⟩,hm⟩ := zorn_superset_nonempty S hlim A ⟨ha,hc,hi⟩
  exact ⟨B,hsub,hn,hc',hi',of_no_proper hc' hi'
    (fun _ hs hn' hcl hI => hm ⟨hn',hcl,hI⟩ hs)⟩

/-- Shift convention: reading position i after time n reads i+n. -/
def shift (D : Type) [TopologicalSpace D] : System (ℤ → D) where
  run n f i := f (i+n)
  zero f := funext fun i => by simp
  add i j f := funext fun k => by simp [add_assoc]
  cont _ := continuous_pi fun _ => continuous_apply _

end Katznelson.System
end
end

/-! ## Katznelson.Factor -/

/-! Factor maps, pushforwards and ergodic lifts. -/
section
noncomputable section
namespace Katznelson
open MeasureTheory Topology Set TopologicalSpace Function Filter
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {T : System X} {S : System Y}

structure Factor (T : System X) (S : System Y) where
  f : X → Y
  cont : Continuous f
  onto : Surjective f
  intertwine : ∀ j, Semiconj f (T j) (S j)

namespace Factor
variable (π : Factor T S)

include π in
theorem minimal (h : T.Minimal) : S.Minimal := by
  intro y V hv hn
  obtain ⟨x,rfl⟩ := π.onto y
  obtain ⟨z,hz⟩ := hn
  obtain ⟨w,rfl⟩ := π.onto z
  obtain ⟨j,hj⟩ := h x _ (hv.preimage π.cont) ⟨w,hz⟩
  exact ⟨j,by rw [← π.intertwine j x]; exact hj⟩

variable [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

theorem map_power (μ : ProbabilityMeasure X) (j : ℤ) :
    (μ.map (T j)).map π.f = (μ.map π.f).map (S j) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map π.cont.measurable (T.cont _).measurable,
    Measure.map_map (S.cont _).measurable π.cont.measurable,
    show π.f ∘ T j = S j ∘ π.f from funext (π.intertwine _)]

theorem invariant {μ : ProbabilityMeasure X} (hi : T.InvariantLaw μ) :
    S.InvariantLaw (μ.map π.f) := by
  intro j
  refine ⟨(S.cont _).measurable,?_⟩
  have h := π.map_power μ j
  rw [show μ.map (T j) = μ from ProbabilityMeasure.toMeasure_injective (hi j).map_eq] at h
  exact congrArg ProbabilityMeasure.toMeasure h.symm

theorem ergodic {μ : ProbabilityMeasure X} (he : T.ErgodicLaw μ) :
    S.ErgodicLaw (μ.map π.f) := by
  have h : MeasurePreserving π.f (μ : Measure X) (μ.map π.f) := ⟨π.cont.measurable,rfl⟩
  exact System.ergodic_iff.mpr
    (h.ergodic_of_ergodic_semiconj he.generator (S.cont _).measurable (π.intertwine 1))

variable [CompactSpace X] [MetrizableSpace X] [MetrizableSpace Y]

theorem lift_invariant {ν : ProbabilityMeasure Y} (hi : S.InvariantLaw ν) :
    ∃ μ, T.InvariantLaw μ ∧ μ.map π.f = ν := by
  obtain ⟨ρ,hρ⟩ := lift_law π.cont π.onto ν
  obtain ⟨μ,hμ,φ,_,ht⟩ := T.weak_limit (fun _ => ρ)
  refine ⟨μ,hμ,?_⟩
  have he (n : ℕ) : (T.translates ρ n).map π.f = ν := by
    rw [System.translates,π.map_power,hρ]
    exact ProbabilityMeasure.toMeasure_injective (hi n).map_eq
  have ha (n : ℕ) : (T.orbitLaw ρ n).map π.f = ν := by
    rw [System.orbitLaw,mix_map _ _ π.cont.measurable]
    simp_rw [he]
    exact mix_const _ _
  have hp := ((ProbabilityMeasure.continuous_map π.cont).tendsto μ).comp ht
  exact tendsto_nhds_unique hp
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (ha (φ n)).symm))

theorem lift_ergodic {ν : ProbabilityMeasure Y} (he : S.ErgodicLaw ν) :
    ∃ μ, T.ErgodicLaw μ ∧ μ.map π.f = ν := by
  let K := {μ | T.InvariantLaw μ} ∩ {μ : ProbabilityMeasure X | μ.map π.f = ν}
  have hc : IsCompact K := (T.law_closed.inter (isClosed_eq
    (ProbabilityMeasure.continuous_map π.cont) continuous_const)).isCompact
  have hn : K.Nonempty := π.lift_invariant he.1
  have hr (μ : ProbabilityMeasure X) (h : μ ∈ K) (A : Set X)
      (hp : (μ : Measure X) A ≠ 0) (ha : MeasurableSet A)
      (hi : ∀ j, (T j) ⁻¹' A =ᵐ[(μ : Measure X)] A) : restrictedLaw μ A hp ∈ K := by
    have h₁ : T.InvariantLaw (restrictedLaw μ A hp) :=
      fun j => restrictedLaw_preserving hp ha (h.1 j) (hi j)
    refine ⟨h₁,he.eq_of_ac (π.invariant h₁) ?_⟩
    have hν : μ.map π.f = ν := h.2
    rw [← hν,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map]
    exact Measure.AbsolutelyContinuous.map ProbabilityTheory.cond_absolutelyContinuous
      π.cont.measurable
  obtain ⟨μ,hμ,he'⟩ := T.select_ergodic K hc hn (fun _ h => h.1) hr
  exact ⟨μ,he',hμ.2⟩

include π in
theorem boundary_embedding : Nonempty (S.Boundary ↪ T.Boundary) := by
  choose lift hl hp using fun ν : S.Boundary =>
    π.lift_ergodic (ν := ν.val) ν.property
  refine ⟨⟨fun ν => ⟨lift ν,hl ν⟩,?_⟩⟩
  intro ν ρ he
  have he' : lift ν = lift ρ := congrArg Subtype.val he
  exact Subtype.ext ((hp ν).symm.trans ((congrArg (fun μ => μ.map π.f) he').trans (hp ρ)))

end Factor
end Katznelson
end
end

/-! ## Katznelson.Dictionary -/

/-! Three equivalent notions of topological recurrence (Proposition 2.1). -/
section
noncomputable section
namespace Katznelson
open Set
variable {R : Set ℕ} {q : ℕ}

theorem DiffRec.top (h : DiffRec R) : TopRec R := by
  intro X τ c m nx T hm U ho hu
  obtain ⟨x,hx⟩ := hu
  let A : Set ℤ := {i | T i x ∈ U}
  have hs : Syndetic A := by
    obtain ⟨F,hF⟩ := System.finite_cover hm ho ⟨x,hx⟩
    refine ⟨F,fun t => ?_⟩
    obtain ⟨j,hj,hw⟩ := hF (T t x)
    exact ⟨j,hj, show T (t+j) x ∈ U by rw [add_comm,T.add]; exact hw⟩
  by_contra hn
  apply h A hs
  intro n hr hp t ht ht'
  exact hn ⟨n,hr,hp,T t x,ht,by rw [← T.add,add_comm]; exact ht'⟩

theorem ChromaticRec.diff (h : ChromaticRec R) : DiffRec R := by
  intro A hs hi
  obtain ⟨F,hF⟩ := hs
  choose c hc using (show ∀ t : ℤ, ∃ j : F, t + j.val ∈ A from by
    intro t
    obtain ⟨j,hj,ha⟩ := hF t
    exact ⟨⟨j,hj⟩,ha⟩)
  let e := Fintype.equivFin F
  apply h (Fintype.card F)
  refine ⟨e ∘ c,fun n hn hp t he => hi n hn hp _ (hc t) ?_⟩
  have h' := hc (t+n)
  rw [e.injective he,add_right_comm] at h'
  exact h'

/-- The configuration space cannot lose properness upon passing to a limit. -/
theorem proper_closed (R : Set ℕ) (q : ℕ) :
    IsClosed {f : ℤ → Fin q | Proper R f} := by
  let C (n : ℕ) (i : ℤ) := {f : ℤ → Fin q | f (i+n) ≠ f i}
  have hc (n : ℕ) (i : ℤ) : IsClosed (C n i) :=
    by
      let f := fun c : ℤ → Fin q => (c (i+n), c i)
      have h : Continuous f := (continuous_apply _).prodMk (continuous_apply _)
      exact IsClosed.preimage h (isClosed_discrete {p : Fin q × Fin q | p.1 ≠ p.2})
  have he : {f : ℤ → Fin q | Proper R f} =
      ⋂ (n : ℕ) (_ : n ∈ R) (_ : 0 < n) (i : ℤ), C n i := by
    ext f
    simp only [Proper,C,mem_ofPred_eq,mem_iInter]
  rw [he]
  exact isClosed_iInter fun n => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter (hc n)

theorem proper_invariant (R : Set ℕ) (q : ℕ) :
    (System.shift (Fin q)).Invariant {f | Proper R f} := by
  intro j c hc n hn hp x
  change c (x+n+j) ≠ c (x+j)
  rw [add_right_comm]
  exact hc n hn hp (x+j)

/-- For the fixed-color statement we keep *all* q cylinders, including empty ones. -/
theorem Colorable.witness (h : Colorable R q) :
    ∃ Y : Set (ℤ → Fin q), Y.Nonempty ∧ IsClosed Y ∧
    ∃ hi : (System.shift (Fin q)).Invariant Y,
      let S := (System.shift (Fin q)).Restricted Y hi
      S.Minimal ∧ ∃ U : Fin q → Set Y, (∀ j, IsOpen (U j)) ∧
        (∀ y, ∃ j, y ∈ U j) ∧ ∀ j, ¬ S.Returns R (U j) := by
  obtain ⟨Y,hY,hn,hc,hi,hm⟩ := System.min_inside (A := {f : ℤ → Fin q | Proper R f}) h (proper_closed R q) (proper_invariant R q)
  refine ⟨Y,hn,hc,hi,hm,fun j => {y | y.val 0 = j},?_,fun y => ⟨y.val 0,rfl⟩,?_⟩
  · intro j
    have h0 : Continuous (fun y : Y => y.val 0) :=
      (continuous_apply (0 : ℤ)).comp continuous_subtype_val
    exact IsOpen.preimage h0 (isOpen_discrete {j})
  · rintro j ⟨n,hr,hp,y,hx,hy⟩
    change y.val 0 = j at hx
    change y.val (0+n) = j at hy
    exact hY y.property n hr hp 0 (hy.trans hx.symm)

theorem TopRec.chromatic (h : TopRec R) : ChromaticRec R := by
  intro q hc
  obtain ⟨Y,hn,hcl,hi,hm,U,ho,hc',hbad⟩ := hc.witness
  have : Nonempty Y := hn.to_subtype
  have : CompactSpace Y := isCompact_iff_compactSpace.mp hcl.isCompact
  obtain ⟨y⟩ := hn.to_subtype
  obtain ⟨j,hj⟩ := hc' y
  exact hbad j (h _ hm (U j) (ho j) ⟨y,hj⟩)

theorem dictionary (R : Set ℕ) :
    (TopRec R ↔ DiffRec R) ∧ (DiffRec R ↔ ChromaticRec R) :=
  ⟨⟨fun h => h.chromatic.diff, DiffRec.top⟩,⟨fun h => TopRec.chromatic (DiffRec.top h), ChromaticRec.diff⟩⟩

end Katznelson
end
end

/-! ## Katznelson.Binary -/

/-! Minimal binary models. The cylinder at coordinate zero and the exact
set of shifts of a finite cover are retained in the statements. -/
section
noncomputable section
namespace Katznelson
open MeasureTheory Set TopologicalSpace

abbrev Bits := ℤ → Bool
abbrev σ := System.shift Bool

structure Binary where
  states : Set Bits
  ne : states.Nonempty
  closed : IsClosed states
  stable : σ.Invariant states
  minimal : (σ.Restricted states stable).Minimal

namespace Binary
variable (Y : Binary)
instance : Nonempty Y.states := Y.ne.to_subtype
instance : CompactSpace Y.states := isCompact_iff_compactSpace.mp Y.closed.isCompact

abbrev act := σ.Restricted Y.states Y.stable
def one : Set Y.states := {y | y.val 0 = true}

theorem clopen : IsClopen Y.one := by
  have h : Continuous (fun y : Y.states => y.val 0) :=
    (continuous_apply (0 : ℤ)).comp continuous_subtype_val
  exact ⟨IsClosed.preimage h (isClosed_discrete {true}),IsOpen.preimage h (isOpen_discrete {true})⟩

def Avoids (R : Set ℕ) : Prop := Y.one.Nonempty ∧ ¬ Y.act.Returns R Y.one
def Four : Prop := ∀ x : Y.states, ∃ i : Fin 4, Y.act i.val x ∈ Y.one
def Strict : Prop := ∃! μ, Y.act.InvariantLaw μ

end Binary

namespace System
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def prod (T : System X) (S : System Y) : System (X × Y) where
  run i := Prod.map (T i) (S i)
  zero _ := Prod.ext (T.zero _) (S.zero _)
  add _ _ _ := Prod.ext (T.add _ _ _) (S.add _ _ _)
  cont _ := (T.cont _).prodMap (S.cont _)

end System

end Katznelson
end
end

/-! ## Katznelson.Boundary -/

/-! The simultaneous small-boundary argument, using Baire on the
radius line and disjointness of concentric spheres. -/
section
noncomputable section
namespace Katznelson.System
open MeasureTheory Set TopologicalSpace Metric
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {T : System X}

def ThinFrontier (T : System X) (V : Set X) :=
  ∀ μ ∈ T.Boundary, (μ : Measure X) (frontier V) = 0

theorem inside [MetrizableSpace X] (hct : T.Boundary.Countable)
    {U : Set X} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ T.ThinFrontier V := by
  let := metrizableSpaceMetric X
  obtain ⟨x,hx⟩ := hne
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp ho x hx
  let A := {r : ℝ | ∃ μ ∈ T.Boundary, 0 < (μ : Measure X) (sphere x r)}
  have hc : A.Countable := by
    have he : A = ⋃ μ ∈ T.Boundary, {r : ℝ | 0 < (μ : Measure X) (sphere x r)} := by
      ext
      simp [A]
    rw [he]
    apply hct.biUnion
    intro μ _
    apply Measure.countable_meas_pos_of_disjoint_iUnion (fun _ => isClosed_sphere.measurableSet)
    intro a b hab
    exact disjoint_left.mpr fun y hy hy' => hab
      ((mem_sphere.mp hy).symm.trans (mem_sphere.mp hy'))
  have hd := dense_biInter_of_isOpen (S := A)
    (fun _ _ => isOpen_compl_singleton) hc (fun r _ => dense_compl_singleton r)
  obtain ⟨r,⟨hr,hr'⟩,ha⟩ := hd.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hε)
  refine ⟨ball x r,(ball_subset_ball hr'.le).trans hsub,isOpen_ball,⟨x,mem_ball_self hr⟩,?_⟩
  intro μ hμ
  apply measure_mono_null frontier_ball_subset_sphere
  apply nonpos_iff_eq_zero.mp
  exact le_of_not_gt fun h => mem_iInter₂.mp ha r ⟨μ,hμ,h⟩ (mem_singleton r)

end Katznelson.System
end
end

/-! ## Katznelson.Names -/

/-! The graph of the (not necessarily continuous) two-name map. -/
section
noncomputable section
namespace Katznelson
open Set Function MeasureTheory TopologicalSpace

variable {X : Type} [TopologicalSpace X] (T : System X) (V : Set X)
open Classical in
def name (x : X) : Bits := fun i => decide (T i x ∈ V)

theorem name_eq (x : X) (i : ℤ) : name T V x i = true ↔ T i x ∈ V := by
  simp [name]

theorem name_shift (j : ℤ) (x : X) : name T V (T j x) = σ j (name T V x) := by
  funext i
  change name T V (T j x) i = name T V x (i+j)
  simp [name,T.add]

def hull := closure (range (fun x => (x,name T V x)))

theorem hull_invariant : (T.prod σ).Invariant (hull T V) := by
  intro j
  apply MapsTo.closure _ ((T.prod σ).cont j)
  rintro _ ⟨x,rfl⟩
  exact ⟨T j x,Prod.ext rfl (name_shift _ _ _ _)⟩

variable {T V}

theorem local_match {z : X × Bits} (h : z ∈ hull T V) {U : Set X}
    (ho : IsOpen U) (hz : z.1 ∈ U) (F : Finset ℤ) :
    ∃ x ∈ U, ∀ i ∈ F, name T V x i = z.2 i := by
  let C (i : ℤ) := {y : Bits | y i = z.2 i}
  have hc (i : ℤ) : IsOpen (C i) :=
    IsOpen.preimage (f := fun y : Bits => y i) (continuous_apply i) (isOpen_discrete {z.2 i})
  have hg : IsOpen (⋂ i : F, C i.val) := isOpen_iInter_of_finite (fun i => hc i.val)
  obtain ⟨_,⟨hx,hy⟩,x,rfl⟩ := mem_closure_iff.mp h _ (ho.prod hg)
    ⟨hz,mem_iInter.mpr (fun _ => rfl)⟩
  exact ⟨x,hx,fun i hi => mem_iInter.mp hy ⟨i,hi⟩⟩

theorem hull_true {z : X × Bits} (h : z ∈ hull T V) (ho : IsOpen V)
    {i : ℤ} (hi : T i z.1 ∈ V) : z.2 i = true := by
  obtain ⟨x,hx,hy⟩ := local_match h (ho.preimage (T.cont i)) hi {i}
  exact (hy i (by simp)).symm.trans ((name_eq _ _ _ _).mpr hx)

theorem hull_false {z : X × Bits} (h : z ∈ hull T V)
    {i : ℤ} (hi : T i z.1 ∉ closure V) : z.2 i ≠ true := by
  obtain ⟨x,hx,hy⟩ := local_match h (isClosed_closure.isOpen_compl.preimage (T.cont i)) hi {i}
  exact fun he => hx (subset_closure ((name_eq _ _ _ _).mp ((hy i (by simp)).trans he)))

theorem hull_no_pair {z : X × Bits} (h : z ∈ hull T V)
    {R : Set ℕ} (hr : ¬ T.Returns R V) {n : ℕ} (hn : n ∈ R) (hp : 0 < n)
    (hz : z.2 0 = true) : z.2 n ≠ true := by
  intro he
  obtain ⟨x,_,hy⟩ := local_match h isOpen_univ (mem_univ _) {0,(n:ℤ)}
  have hx := (name_eq _ _ _ _).mp ((hy 0 (by simp)).trans hz)
  rw [T.zero] at hx
  exact hr ⟨n,hn,hp,x,hx,(name_eq _ _ _ _).mp ((hy n (by simp)).trans he)⟩

theorem hull_cover {z : X × Bits} (h : z ∈ hull T V)
    {F : Finset ℤ} (hc : ∀ x, ∃ i ∈ F, T i x ∈ V) :
    ∃ i ∈ F, z.2 i = true := by
  obtain ⟨x,_,hy⟩ := local_match h isOpen_univ (mem_univ _) F
  obtain ⟨i,hi,hx⟩ := hc x
  exact ⟨i,hi,(hy i hi).symm.trans ((name_eq _ _ _ _).mpr hx)⟩

end Katznelson
end
end

/-! ## Katznelson.Graph -/

/-! A minimal subsystem of the graph closure. -/
section
noncomputable section
namespace Katznelson
open MeasureTheory Set TopologicalSpace
variable {X : Type} [TopologicalSpace X] {T : System X} {V : Set X}

structure Coding (T : System X) (V : Set X) where
  M : Set (X × Bits)
  ne : M.Nonempty
  closed : IsClosed M
  sub : M ⊆ hull T V
  stable : (T.prod σ).Invariant M
  minimal : ((T.prod σ).Restricted M stable).Minimal

namespace Coding
variable (C : Coding T V)
abbrev move := (T.prod σ).Restricted C.M C.stable
instance : Nonempty C.M := C.ne.to_subtype

variable [CompactSpace X]
instance : CompactSpace C.M := isCompact_iff_compactSpace.mp C.closed.isCompact

theorem exists_code (T : System X) (V : Set X) [Nonempty X] : Nonempty (Coding T V) := by
  obtain ⟨M,hs,hn,hc,hi,hm⟩ := System.min_inside
    ((range_nonempty _).mono subset_closure) isClosed_closure (hull_invariant T V)
  exact ⟨M,hn,hc,hs,hi,hm⟩

def factorX [T2Space X] (hm : T.Minimal) : Factor C.move T where
  f z := z.val.1
  cont := continuous_fst.comp continuous_subtype_val
  onto := by
    have h : Prod.fst '' C.M = univ := by
      apply System.Minimal.full hm (C.ne.image _) (C.closed.isCompact.image continuous_fst).isClosed
      rintro i _ ⟨x,hx,rfl⟩
      exact ⟨_,C.stable i hx,rfl⟩
    intro x
    obtain ⟨z,hz,hx⟩ := show x ∈ Prod.fst '' C.M by rw [h]; trivial
    exact ⟨⟨z,hz⟩,hx⟩
  intertwine _ _ := rfl

def symbols := Prod.snd '' C.M

omit [CompactSpace X] in
theorem sym_stable : σ.Invariant C.symbols := by
  rintro j _ ⟨z,hz,rfl⟩
  exact ⟨_,C.stable j hz,rfl⟩

def second : Factor C.move (σ.Restricted C.symbols C.sym_stable) where
  f z := ⟨z.val.2,z.val,z.property,rfl⟩
  cont := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  onto := by
    rintro ⟨_,z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,rfl⟩
  intertwine _ _ := rfl

def model : Binary where
  states := C.symbols
  ne := C.ne.image _
  closed := (C.closed.isCompact.image continuous_snd).isClosed
  stable := C.sym_stable
  minimal := C.second.minimal C.minimal

theorem avoids [T2Space X] (hm : T.Minimal) (ho : IsOpen V) (hn : V.Nonempty)
    {R : Set ℕ} (hbad : ¬ T.Returns R V) : C.model.Avoids R := by
  constructor
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨z,rfl⟩ := (C.factorX hm).onto x
    exact ⟨C.second.f z,hull_true (C.sub z.property) ho (by rw [T.zero]; exact hx)⟩
  · rintro ⟨n,hr,hpos,⟨_,z,hz,rfl⟩,hy,he⟩
    change z.2 (0+(n:ℤ)) = true at he
    rw [zero_add] at he
    exact hull_no_pair (C.sub hz) hbad hr hpos hy he

theorem cover {F : Finset ℤ} (hc : ∀ x, ∃ i ∈ F, T i x ∈ V) :
    ∀ y : C.model.states, ∃ i ∈ F, C.model.act i y ∈ C.model.one := by
  rintro ⟨_,z,hz,rfl⟩
  obtain ⟨i,hi,hz'⟩ := hull_cover (C.sub hz) hc
  exact ⟨i,hi,show z.2 (0+i) = true by rw [zero_add]; exact hz'⟩

end Coding
end Katznelson
end
end

/-! ## Katznelson.Coding -/

/-! Uniqueness of lifts away from the boundary, and the coding lemma. -/
section
noncomputable section
namespace Katznelson
open MeasureTheory Set TopologicalSpace Filter
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : System X} {V : Set X}

theorem name_measurable (T : System X) (ho : IsOpen V) :
    Measurable (fun x => (x,name T V x)) := by
  classical
  apply measurable_id.prodMk
  apply Measurable.of_eval
  intro j
  have he : (fun x => name T V x j) = fun x => if T j x ∈ V then true else false := by
    funext x
    by_cases hx : T j x ∈ V <;> simp [name,hx]
  rw [he]
  exact Measurable.ite (ho.measurableSet.preimage (T.cont _).measurable)
    measurable_const measurable_const

namespace Coding
variable [CompactSpace X] [MetrizableSpace X] (C : Coding T V) (hm : T.Minimal)
    (ho : IsOpen V)

include ho in
theorem lift_eq (μ : ProbabilityMeasure C.M) (hi : C.move.InvariantLaw μ)
    (hz : (μ.map (C.factorX hm).f : Measure X) (frontier V) = 0) :
    (μ : Measure C.M).map Subtype.val =
      (μ.map (C.factorX hm).f : Measure X).map (fun x => (x,name T V x)) := by
  let π := C.factorX hm
  have hp : T.InvariantLaw (μ.map π.f) := π.invariant hi
  have hg : ∀ᵐ z ∂(μ : Measure C.M), ∀ i : ℤ, T i z.val.1 ∉ frontier V := by
    refine ae_all_iff.mpr fun i => ?_
    have hu : MeasurableSet (frontier V) := isClosed_frontier.measurableSet
    have hh : (μ.map π.f : Measure X) (T i ⁻¹' frontier V) = 0 :=
      ((hp i).measure_preimage hu.nullMeasurableSet).trans hz
    rw [ProbabilityMeasure.map_apply' _ π.cont.measurable.aemeasurable
      (hu.preimage (T.cont i).measurable)] at hh
    rw [ae_iff]
    simp only [not_not]
    exact hh
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_map (name_measurable _ ho)
    (C.factorX hm).cont.measurable]
  apply Measure.map_congr
  filter_upwards [hg] with z hz'
  refine Prod.ext rfl (funext fun i => ?_)
  change z.val.2 i = name T V z.val.1 i
  by_cases hx : T i z.val.1 ∈ V
  · exact (hull_true (C.sub z.property) ho hx).trans ((name_eq _ _ _ _).mpr hx).symm
  · have hc : T i z.val.1 ∉ closure V := by
      rw [ho.frontier_eq] at hz'
      exact fun h => hz' i ⟨h,hx⟩
    exact (Bool.eq_false_iff.mpr (hull_false (C.sub z.property) hc)).trans
      (Bool.eq_false_iff.mpr (fun h => hx ((name_eq _ _ _ _).mp h))).symm

include ho hm in
theorem at_most (hz : T.ThinFrontier V) : Nonempty (C.model.act.Boundary ↪ T.Boundary) := by
  obtain ⟨f⟩ := C.second.boundary_embedding
  let π := C.factorX hm
  have inj : Function.Injective (fun μ : C.move.Boundary =>
      (⟨μ.val.map π.f,π.ergodic μ.property⟩ : T.Boundary)) := by
    intro μ ν he
    have he' : μ.val.map π.f = ν.val.map π.f := congrArg Subtype.val he
    have hμ := C.lift_eq hm ho μ.val μ.property.1 (hz _ (π.ergodic μ.property))
    have hν := C.lift_eq hm ho ν.val ν.property.1 (hz _ (π.ergodic ν.property))
    unfold π at he'
    rw [he'] at hμ
    exact Subtype.ext (ProbabilityMeasure.toMeasure_injective
      ((MeasurableEmbedding.subtype_coe C.closed.measurableSet).map_injective
        (hμ.trans hν.symm)))
  exact ⟨f.trans ⟨_,inj⟩⟩

end Coding

variable [CompactSpace X] [MetrizableSpace X] {R : Set ℕ}

def Preserve (T : System X) (V : Set X) (Y : Binary) :=
  ∀ F : Finset ℤ, (∀ x, ∃ i ∈ F, T i x ∈ V) →
    ∀ y : Y.states, ∃ i ∈ F, Y.act i y ∈ Y.one

theorem code_fixed (hm : T.Minimal) (ho : IsOpen V) (hn : V.Nonempty)
    (hbad : ¬ T.Returns R V) (hz : T.ThinFrontier V) :
    ∃ Y : Binary, Y.Avoids R ∧ Nonempty (Y.act.Boundary ↪ T.Boundary) ∧ Preserve T V Y := by
  have : Nonempty X := hn.to_subtype.map Subtype.val
  obtain ⟨C⟩ := Coding.exists_code T V
  exact ⟨C.model,C.avoids hm ho hn hbad,C.at_most hm ho hz,fun _ h => C.cover h⟩

theorem coding (hm : T.Minimal) (ho : IsOpen V) (hn : V.Nonempty)
    (hbad : ¬ T.Returns R V) (hct : T.Boundary.Countable) :
    ∃ Y : Binary, Y.Avoids R ∧ Nonempty (Y.act.Boundary ↪ T.Boundary) := by
  obtain ⟨U,hs,hu,hu',hz⟩ := System.inside hct ho hn
  have hno : ¬ T.Returns R U := by
    rintro ⟨n,hr,hp,x,hx,hx'⟩
    exact hbad ⟨_,hr,hp,x,hs hx,hs hx'⟩
  obtain ⟨Y,hy,hb,_⟩ := code_fixed hm hu hu' hno hz
  exact ⟨Y,hy,hb⟩

theorem coding_preserving (hm : T.Minimal) (ho : IsOpen V) (hn : V.Nonempty)
    (hbad : ¬ T.Returns R V) (hz : ∀ μ, T.InvariantLaw μ →
      (μ : Measure X) (frontier V) = 0) :
    ∃ Y : Binary, Y.Avoids R ∧ Nonempty (Y.act.Boundary ↪ T.Boundary) ∧ Preserve T V Y :=
  code_fixed hm ho hn hbad (fun μ he => hz μ he.1)

end Katznelson
end
end

/-! ## Katznelson.Relations -/

/-! Section 8: graphs of integer powers and their closed tail relations.
We count questions from zero. Keeping a record's endpoints prevents
a later approximation from being chosen too early. -/
section
noncomputable section
namespace Katznelson
open Set Topology

structure Record where
  d : ℤ
  first : ℕ
  last : ℕ
  bit : Bool
  lt : first < last

structure Archive where
  question : ℕ → ℕ
  records : Set Record

namespace Archive
variable (D : Archive)

def Compatible (a b : Record) : Prop :=
  a ∈ D.records ∧ b ∈ D.records ∧ a.last < b.first ∧
    D.question a.first = D.question b.first ∧ a.bit ≠ b.bit

def forbidden : Set ℕ :=
  {n | ∃ a b, D.Compatible a b ∧ n = (a.d - b.d).natAbs}

def Has (k : ℕ) (bit : Bool) (u : ℕ) (d : ℤ) : Prop :=
  ∃ a ∈ D.records, D.question a.first = k ∧ a.bit = bit ∧ u ≤ a.first ∧ a.d = d

variable {X : Type} [TopologicalSpace X] (T : System X)

def powers (k : ℕ) (bit : Bool) (u : ℕ) : Set (X × X) :=
  {z | ∃ d, D.Has k bit u d ∧ T d z.1 = z.2}

def relation (k : ℕ) (bit : Bool) : Set (X × X) :=
  ⋂ u : ℕ, closure (D.powers T k bit u)

theorem relation_closed (k : ℕ) (bit : Bool) : IsClosed (D.relation T k bit) :=
  isClosed_iInter fun _ => isClosed_closure

theorem relation_invariant (k : ℕ) (bit : Bool) (i : ℤ) :
    MapsTo (fun z => (T i z.1,T i z.2)) (D.relation T k bit) (D.relation T k bit) := by
  intro z hz
  refine mem_iInter.mpr fun u => ?_
  have h : MapsTo (fun z => (T i z.1,T i z.2)) (D.powers T k bit u) (D.powers T k bit u) := by
    rintro ⟨x,y⟩ ⟨d,hd,he⟩
    change T d x = y at he
    exact ⟨d,hd,(T.commute d i x).trans (congrArg (T i) he)⟩
  exact h.closure (((T.cont i).comp continuous_fst).prodMk
    ((T.cont i).comp continuous_snd)) (mem_iInter.mp hz u)

theorem approximate {k : ℕ} {bit : Bool} {x y : X} {V U : Set X}
    (h : (x,y) ∈ D.relation T k bit) (hv : IsOpen V) (hu : IsOpen U)
    (hx : x ∈ V) (hy : y ∈ U) (u : ℕ) :
    ∃ a ∈ D.records, D.question a.first = k ∧ a.bit = bit ∧ u ≤ a.first ∧
      ∃ z ∈ V, T a.d z ∈ U := by
  obtain ⟨⟨z,w⟩,⟨hz,hw⟩,d,⟨a,ha,ho,hb,hl,rfl⟩,he⟩ :=
    mem_closure_iff.mp (mem_iInter.mp h u) _ (hv.prod hu) ⟨hx,hy⟩
  exact ⟨a,ha,ho,hb,hl,z,hz,show T a.d z ∈ U from (show T a.d z = w from he).symm ▸ hw⟩
end Archive

end Katznelson
end
end

/-! ## Katznelson.Freeze -/

/-! A triangular product rule for finite directed graphs.
The target for an early coordinate may be chosen before any of the
later coordinates are known. -/
section
noncomputable section
namespace Katznelson
open Function
variable {m : ℕ}

def High {A : Type} (G : A → A → Prop) (K : ℕ) : Prop :=
  ∀ c : A → Fin K, ∃ x y, G x y ∧ c x = c y

theorem High.any {A : Type} {G : A → A → Prop} {K : ℕ} (h : High G K)
    {C : Type} [Fintype C] (hcard : Fintype.card C ≤ K) (f : A → C) :
    ∃ x y, G x y ∧ f x = f y := by
  let e := Fintype.equivFin C
  obtain ⟨x,y,he,hf⟩ := h (fun x => Fin.castLE hcard (e (f x)))
  exact ⟨x,y,he,e.injective (Fin.castLE_injective hcard hf)⟩

abbrev Later (A : Fin m → Type) (i : Fin m) := (j : {j : Fin m // i < j}) → A j.val

variable {A : Fin m → Type}
def splice (x : ∀ i, A i) (i : Fin m) (z : Later A i) : ∀ j, A j :=
  fun j => if h : i < j then z ⟨j,h⟩ else x j

def After (j : ℕ) (x y : ∀ i, A i) := ∀ i : Fin m, i.val < j → x i = y i

theorem splice_eq {x y : ∀ i, A i} {i : Fin m}
    (h : After i.val x y) (v : A i) :
    splice (update x i v) i (fun j => y j.val) = update y i v := by
  funext j
  by_cases hji : j = i
  · subst j
    simp [splice]
  rw [splice, update_of_ne hji, update_of_ne hji]
  split
  · rfl
  · apply h
    omega

variable [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

theorem freeze {C : Type} [Fintype C] {G : ∀ i, A i → A i → Prop}
    (h : ∀ i, High (G i) (Fintype.card C ^ Fintype.card (Later A i)))
    (f : (∀ i, A i) → C) :
    ∃ x : ∀ i, A i, ∀ i, ∃ v, G i (x i) v ∧ f x = f (update x i v) := by
  classical
  have claim (n : ℕ) (hn : n ≤ m) :
      ∃ x : ∀ i, A i, ∀ i : Fin m, i.val < n →
        ∃ v, G i (x i) v ∧ ∀ y, After n x y → f y = f (update y i v) := by
    induction n with
    | zero =>
      exact ⟨fun i => Classical.choice (inferInstance : Nonempty (A i)),fun _ hi => by omega⟩
    | succ n ih =>
      obtain ⟨x,hx⟩ := ih (by omega)
      let i : Fin m := ⟨n,hn⟩
      let g (v : A i) (z : Later A i) := f (splice (update x i v) i z)
      obtain ⟨a,b,hab,hg⟩ := (h i).any (C := Later A i → C) (by rw [Fintype.card_fun]) g
      refine ⟨update x i a, fun j hj => ?_⟩

      have hprev (y : ∀ i, A i) (hy : After (n+1) (update x i a) y) : After n x y := by
        intro k hk
        have hk' := hy k (by omega)
        rwa [update_of_ne (show k ≠ i by intro e; subst k; exact (lt_irrefl n) hk)] at hk'
      by_cases hji : j = i
      · subst j
        rw [update_self]
        refine ⟨b,hab,fun y hy => ?_⟩
        have hya := hy i (Nat.lt_succ_self n)
        rw [update_self] at hya
        have he := congrFun hg (fun j => y j.val)
        dsimp only [g] at he
        rw [splice_eq (hprev y hy) a,splice_eq (hprev y hy) b] at he
        have key : update y i a = y := by rw [hya,update_eq_self]
        rwa [key] at he
      · rw [update_of_ne hji]
        have hj' : j.val < n := by
          have : j.val ≠ n := fun he => hji (Fin.ext he)
          omega
        obtain ⟨v,hv,hy⟩ := hx j hj'
        exact ⟨v,hv,fun y h' => hy y (hprev y h')⟩
  obtain ⟨x,hx⟩ := claim m le_rfl
  refine ⟨x,fun i => ?_⟩
  obtain ⟨v,hv,he⟩ := hx i i.isLt
  exact ⟨v,hv,he x (fun _ _ => rfl)⟩

end Katznelson
end
end

/-! ## Katznelson.ThinSlices -/

/-! A counting lemma for the independence-ratio side of the diagrams. -/
section
noncomputable section
namespace Katznelson
open Function MeasureTheory
open scoped ENNReal

def Thin {B : Type} [Fintype B] (G : B → B → Prop) (η : ℝ≥0∞) : Prop :=
  ∀ s : Finset B, (∀ u ∈ s, ∀ v ∈ s, ¬ G u v) →
    (s.card : ℝ≥0∞) ≤ Fintype.card B * η

variable {m : ℕ} {B : Fin m → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]

abbrev Tuple (B : Fin m → Type) := ∀ i, B i

def swap (i : Fin m) (p : Tuple B × B i) : Tuple B × B i :=
  (update p.1 i p.2,p.1 i)

omit [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] in
theorem twice (i : Fin m) : Involutive (swap (B := B) i) := by
  rintro ⟨y,u⟩
  simp [swap]

omit [∀ i, Nonempty (B i)] in
theorem swap_sum (i : Fin m) (w : Tuple B → ℝ≥0∞) :
    (Fintype.card (B i) : ℝ≥0∞) * ∑ y, w y =
      ∑ y : Tuple B, ∑ u : B i, w (update y i u) := by
  have h := Fintype.sum_equiv (Involutive.toPerm _ (twice (B := B) i))
    (fun z => w (update z.1 i z.2)) (fun z => w z.1) (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  dsimp only at h
  rw [h,Finset.sum_comm,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem thin_count {i : Fin m} {G : B i → B i → Prop} {η : ℝ≥0∞}
    (h : Thin G η) (P : Tuple B → Prop) [DecidablePred P]
    (hi : ∀ y : Tuple B, ∀ u v, G u v → P (update y i u) → ¬ P (update y i v)) :
    (∑ y : Tuple B, if P y then (1:ℝ≥0∞) else 0) ≤ Fintype.card (Tuple B) * η := by
  apply (ENNReal.mul_le_mul_iff_right (a := (Fintype.card (B i) : ℝ≥0∞))
    (by exact_mod_cast (Fintype.card_pos (α := B i)).ne') (by finiteness)).mp
  rw [swap_sum,mul_left_comm]
  have he : (Fintype.card (Tuple B) : ℝ≥0∞) * (Fintype.card (B i) * η) =
      ∑ _ : Tuple B, Fintype.card (B i) * η := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [he]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [Finset.sum_boole]
  apply h
  intro u hu v hv he'
  exact hi y u v he' (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2

def sample {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace X] (p : A → X) :
    ProbabilityMeasure X :=
  mix Finset.univ Finset.univ_nonempty (fun i => point (p i))

theorem thin_sample {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    {i : Fin m} {G : B i → B i → Prop} {η : ℝ≥0∞} (h : Thin G η)
    (p : Tuple B → X) (U : Set X)
    (hi : ∀ y : Tuple B, ∀ u v, G u v → p (update y i u) ∈ U → p (update y i v) ∉ U) :
    (sample p : Measure X) U ≤ η := by
  classical
  rw [sample,mix_apply,Finset.card_univ]
  simp only [point_apply,Set.indicator,Pi.one_apply]
  have hcard : (Fintype.card (Tuple B) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Tuple B)).ne'
  apply (mul_le_mul_right (thin_count h (fun y => p y ∈ U) hi) _).trans
  rw [← mul_assoc,ENNReal.inv_mul_cancel hcard (by finiteness),one_mul]

end Katznelson
end
end

/-! ## Katznelson.Diagram -/

/-! Section 8, simultaneous tests. All indices start at zero; a diagram
of size m uses roles 0,...,m-1. -/
section
noncomputable section
namespace Katznelson
open Function MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal

abbrev Profile := ℕ → Bool

def Archive.step (D : Archive) (L : ℕ → ℕ) (p : Profile) (i : ℕ) (z : ℤ) : Prop :=
  ∃ a ∈ D.records, a.first = i ∧ a.bit = p (D.question i) ∧ a.d = (L i : ℤ) + z

structure Diagram (D : Archive) (L : ℕ → ℕ) (η : ℕ → ℝ≥0∞) (p : Profile) (m : ℕ) where
  A : Fin m → Type
  B : Fin m → Type
  [finA : ∀ i, Fintype (A i)]
  [finB : ∀ i, Fintype (B i)]
  [neA : ∀ i, Nonempty (A i)]
  [neB : ∀ i, Nonempty (B i)]
  high : ∀ i, A i → A i → Prop
  aux : ∀ i, B i → B i → Prop
  label : Tuple A → Tuple B → ℤ
  size : ∀ i, High (high i)
    (2 ^ (m ^ 3 * Fintype.card (Tuple B) * Fintype.card (Later A i)))
  thin : ∀ i, Thin (aux i) (η i.val)
  realize : ∀ (x : Tuple A) (y : Tuple B) i a b, high i (x i) a → aux i (y i) b →
    D.step L p i.val (label (update x i a) (update y i b) - label x y)

attribute [instance] Diagram.finA Diagram.finB Diagram.neA Diagram.neB


variable {D : Archive} {L : ℕ → ℕ} {η : ℕ → ℝ≥0∞} {p : Profile} {m : ℕ}
variable {X : Type} [TopologicalSpace X] {T : System X}

def Avoids (D : Archive) (L : ℕ → ℕ) (p : Profile) (T : System X)
    (E : ℕ → ℕ → Set X) : Prop :=
  ∀ j i t, D.step L p i t → ∀ x ∈ E j i, T t x ∉ E j i

namespace Diagram

theorem common (d : Diagram D L η p m) (T : System X) (w : X)
    (E : ℕ → ℕ → Set X) (ha : Avoids D L p T E) :
    ∃ x : Tuple d.A, ∀ (j i s : Fin m) (y : Tuple d.B) (u v : d.B i),
      d.aux i u v →
      T (d.label x (update y i u) + s.val) w ∈ E j i →
      T (d.label x (update y i v) + s.val) w ∉ E j i := by
  classical
  let ListType := Tuple d.B → Fin m → Fin m → Fin m → Bool
  let f : Tuple d.A → ListType := fun x y j i s =>
    decide (T (d.label x y + s.val) w ∈ E j i)
  have hsize (i : Fin m) : High (d.high i)
      (Fintype.card ListType ^ Fintype.card (Later d.A i)) := by
    have he : Fintype.card ListType = 2 ^ (m^3 * Fintype.card (Tuple d.B)) := by
      simp only [ListType,Fintype.card_fun, Fintype.card_bool,Fintype.card_fin,← pow_mul]
      congr 1
      ring
    rw [he,← pow_mul]
    exact d.size i
  obtain ⟨x,hx⟩ := freeze hsize f
  refine ⟨x,?_⟩
  intro j i s y u v he hu hv
  obtain ⟨a,ha',hf⟩ := hx i
  have hr := d.realize x (update y i u) i a v ha' (by rw [update_self]; exact he)
  rw [update_idem] at hr
  have hg := congrFun (congrFun (congrFun (congrFun hf (update y i v)) j) i) s
  simp only [f,decide_eq_decide] at hg
  apply ha j i _ hr _ hu
  rw [← T.add,← add_assoc, sub_add_cancel]
  exact hg.mp hv

variable [MeasurableSpace X] [BorelSpace X] [MetrizableSpace X]

theorem start {n : ℕ} (d : Diagram D L η p (n+1)) (T : System X) (w : X)
    (E : ℕ → ℕ → Set X) (ha : Avoids D L p T E) :
    ∃ μ : ProbabilityMeasure X, ∀ j ≤ n, ∀ i ≤ n,
      (T.orbitLaw μ n : Measure X) (E j i) ≤ η i := by
  obtain ⟨x,hx⟩ := d.common T w E ha
  let pt (y : Tuple d.B) := T (d.label x y) w
  refine ⟨sample pt, fun j hj i hi => ?_⟩
  apply mix_bound
  intro s hs
  let i' : Fin (n+1) := ⟨i,by omega⟩
  let j' : Fin (n+1) := ⟨j,by omega⟩
  let s' : Fin (n+1) := ⟨s,Finset.mem_range.mp hs⟩
  let dest := fun y => T (d.label x y + s) w
  have he : T.translates (sample pt) s = sample dest := by
    unfold System.translates sample
    rw [mix_map _ _ (T.cont _).measurable]
    have he' (y : Tuple d.B) : (point (pt y)).map (T s) = point (dest y) := by
      rw [point_map (T.cont _).measurable, show T s (pt y) = dest y by
        unfold pt dest; rw [← T.add,add_comm]]
    simp_rw [he']
  rw [he]
  exact thin_sample (d.thin i') dest _ (hx j' i' s')
end Diagram

def Available (D : Archive) (L : ℕ → ℕ) (η : ℕ → ℝ≥0∞) (p : Profile) :=
  ∀ m, 0 < m → Nonempty (Diagram D L η p m)

theorem Available.test [MeasurableSpace X] [BorelSpace X] [MetrizableSpace X]
    [CompactSpace X] [Nonempty X] (hd : Available D L η p) (hη : ∑' i, η i ≠ ∞)
    {E : ℕ → ℕ → Set X} (ho : ∀ j i, IsOpen (E j i)) (ha : Avoids D L p T E) :
    ∃ μ, T.ErgodicLaw μ ∧ ∀ j, Tendsto (fun i => (μ : Measure X) (E j i)) atTop (𝓝 0) := by
  obtain ⟨w⟩ := ‹Nonempty X›
  choose ρ hρ using fun n =>
    (Classical.choice (hd (n+1) (by omega))).start T w E ha
  obtain ⟨limit,hi,φ,hφ,hw⟩ := T.weak_limit ρ
  apply System.ergodic_tests ho hη hi
  intro j i
  apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw (ho j i)).trans
  refine liminf_le_of_frequently_le ?_
  exact Eventually.frequently ((hφ.tendsto_atTop.eventually (eventually_ge_atTop (max j i))).mono
    (fun n hn => hρ (φ n) j ((le_max_left _ _).trans hn) i ((le_max_right _ _).trans hn)))

end Katznelson
end
end

/-! ## Katznelson.Rectangles -/

/-! Countable rectangle tests for the graph laws. -/
section
noncomputable section
namespace Katznelson
open TopologicalSpace Filter Topology MeasureTheory Set
open scoped ENNReal
variable {X : Type} [TopologicalSpace X]

structure Rectangles (X : Type) [TopologicalSpace X] where
  V : ℕ → Set X
  W : ℕ → Set X
  left : ∀ j, IsOpen (V j)
  right : ∀ j, IsOpen (W j)
  basis : ∀ z : X × X, ∀ U ∈ 𝓝 z, ∃ j, z ∈ (V j ×ˢ W j) ∧ V j ×ˢ W j ⊆ U

theorem rectangles (X : Type) [TopologicalSpace X] [SecondCountableTopology X]
    [Nonempty X] : Nonempty (Rectangles X) := by
  obtain ⟨b,hb,_,hB⟩ := exists_countable_basis X
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨A,hA,_⟩ := hB.exists_subset_of_mem_open (mem_univ x) isOpen_univ
  have : Nonempty b := ⟨⟨A,hA⟩⟩
  have : Countable b := hb.to_subtype
  obtain ⟨f,hf⟩ := exists_surjective_nat (b × b)
  refine ⟨fun j => (f j).1.val,fun j => (f j).2.val,fun j => hB.isOpen (f j).1.property,
    fun j => hB.isOpen (f j).2.property,?_⟩
  rintro ⟨x,y⟩ U hU
  obtain ⟨v,hv,w,hw,hvw⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨V,hV,hx,hV'⟩ := hB.mem_nhds_iff.mp hv
  obtain ⟨W,hW,hy,hW'⟩ := hB.mem_nhds_iff.mp hw
  obtain ⟨j,hj⟩ := hf (⟨V,hV⟩,⟨W,hW⟩)
  refine ⟨j,?_⟩
  rw [hj]
  exact ⟨⟨hx,hy⟩,(prod_mono hV' hW').trans hvw⟩

variable (D : Archive) (T : System X) (p : Profile) (L : ℕ → ℕ) (B : Rectangles X)

def Rectangles.box (j : ℕ) := B.V j ×ˢ B.W j

theorem Rectangles.open_box (j : ℕ) : IsOpen (B.box j) := (B.left j).prod (B.right j)

open Classical in
def bad (j i : ℕ) : Set X :=
  if Disjoint (B.box j) (D.powers T (D.question i) (p (D.question i)) i) then
    B.V j ∩ (T (L i) ⁻¹' B.W j)
  else ∅

theorem bad_open (j i : ℕ) : IsOpen (bad D T p L B j i) := by
  unfold bad
  split
  · exact (B.left j).inter ((B.right j).preimage (T.cont _))
  · exact isOpen_empty

theorem bad_avoids : Avoids D L p T (bad D T p L B) := by
  rintro j i z ⟨a,ha,hi,hb,hd⟩ x hx hy
  unfold bad at hx hy
  split at hx
  · rename_i hw
    rw [ite_eq_left hw] at hy
    apply disjoint_left.mp hw (show (x,T (L i) (T z x)) ∈ B.box j from ⟨hx.1,hy.2⟩)
    exact ⟨a.d,⟨a,ha,congrArg D.question hi,hb,hi.ge,rfl⟩,by simp [hd,T.add]⟩
  · exact hx

variable [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
def graphLaw (μ : ProbabilityMeasure X) (l : ℕ) : ProbabilityMeasure (X × X) :=
  μ.map (fun x => (x,T l x))

theorem graphLaw_apply (μ : ProbabilityMeasure X) (l j : ℕ) :
    (graphLaw T μ l : Measure (X × X)) (B.box j) =
      (μ : Measure X) (B.V j ∩ (T l ⁻¹' B.W j)) := by
  exact μ.map_apply' (continuous_id.prodMk (T.cont _)).measurable.aemeasurable
    (B.open_box j).measurableSet

def Carries (D : Archive) (T : System X) (L : ℕ → ℕ) (p : Profile)
    (μ : ProbabilityMeasure X) : Prop :=
  ∀ k, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → (∀ᶠ n in atTop, D.question (φ n) = k) →
    ∀ ν : ProbabilityMeasure (X × X),
      Tendsto (fun n => graphLaw T μ (L (φ n))) atTop (𝓝 ν) →
      ∀ᵐ z ∂(ν : Measure (X × X)), z ∈ D.relation T k (p k)

variable [MetrizableSpace X]

theorem supports {μ : ProbabilityMeasure X}
    (ht : ∀ j, Tendsto (fun i => (μ : Measure X) (bad D T p L B j i)) atTop (𝓝 0)) :
    Carries D T L p μ := by
  intro k φ hφ hk ν hw
  have hn (j u : ℕ) (hd : Disjoint (B.box j) (D.powers T k (p k) u)) :
      (ν : Measure (X × X)) (B.box j) = 0 := by
    have he : Tendsto (fun n => (graphLaw T μ (L (φ n)) : Measure (X × X)) (B.box j))
        atTop (𝓝 0) := by
      apply ((ht j).comp hφ).congr'
      filter_upwards [hk,hφ.eventually (eventually_ge_atTop u)] with n hnk hnu
      rw [Function.comp_apply,bad,graphLaw_apply,hnk,ite_eq_left]
      apply hd.mono_right
      rintro z ⟨d,⟨a,ha,hq,hb,hi,hv⟩,hz⟩
      exact ⟨d,⟨a,ha,hq,hb,hnu.trans hi,hv⟩,hz⟩
    exact nonpos_iff_eq_zero.mp ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      hw (B.open_box j)).trans he.liminf_eq.le)

  have hh : ∀ᵐ z ∂(ν : Measure (X × X)), ∀ j u : ℕ,
      Disjoint (B.box j) (D.powers T k (p k) u) → z ∉ B.box j := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun u => ?_
    by_cases hs : Disjoint (B.box j) (D.powers T k (p k) u)
    · simp only [hs,true_implies,ae_iff,not_not]
      exact hn j u hs
    · simp [hs]
  filter_upwards [hh] with z hz
  apply mem_iInter.mpr
  intro u
  by_contra h
  obtain ⟨j,hj,hs⟩ := B.basis z _ (isClosed_closure.isOpen_compl.mem_nhds h)
  exact hz j u (disjoint_left.mpr fun _ he hf => hs he (subset_closure hf)) hj

theorem force [CompactSpace X] [Nonempty X] {η : ℕ → ℝ≥0∞}
    (hη : ∑' i, η i ≠ ∞) (h : Available D L η p) :
    ∃ μ, T.ErgodicLaw μ ∧ Carries D T L p μ := by
  obtain ⟨b⟩ := rectangles X
  obtain ⟨μ,he,ht⟩ := h.test hη (bad_open D T p L b) (bad_avoids D T p L b)
  exact ⟨μ,he,supports D T p L b ht⟩

end Katznelson
end
end

/-! ## Katznelson.Cross -/

/-! Proof of the disjointness criterion in Section 8. -/
section
noncomputable section
namespace Katznelson
open Set Topology
namespace System

variable {X : Type} [TopologicalSpace X] {T : System X}

theorem covers_interior [Nonempty X] {E : Set X} (hc : IsClosed E)
    (F : Finset ℤ) (h : ∀ x, ∃ j ∈ F, T j x ∈ E) : (interior E).Nonempty := by
  by_contra he
  have hd (j : ℤ) : Dense (T j ⁻¹' Eᶜ) := by
    refine dense_iff_inter_open.mpr fun U hu hn => ?_
    by_contra hem
    have hi : T j '' U ⊆ E := by
      rintro _ ⟨x,hx,rfl⟩
      exact by_contra fun hx' => hem ⟨x,hx,hx'⟩
    exact he ((hn.image _).mono (interior_maximal hi ((T.homeo j).isOpenMap U hu)))
  have hF (G : Finset ℤ) : Dense (⋂ j ∈ G, T j ⁻¹' Eᶜ) := by
    induction G using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih =>
      rw [Finset.set_biInter_insert]
      exact (hd a).inter_of_isOpen_left ih (hc.isOpen_compl.preimage (T.cont a))
  obtain ⟨x,hx⟩ := (hF F).nonempty
  obtain ⟨j,hj,hx'⟩ := h x
  exact mem_iInter₂.mp hx j hj hx'

theorem projection_open [CompactSpace X] [T2Space X]
    (hm : T.Minimal) {M : Set (X × X)} (hn : M.Nonempty) (hc : IsClosed M)
    (hi : ∀ j, MapsTo (fun z => (T j z.1,T j z.2)) M M)
    {U : Set X} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ ∀ x ∈ V, ∃ y ∈ U, (x,y) ∈ M := by
  obtain ⟨u,he⟩ := hu
  have : Nonempty X := ⟨u⟩
  obtain ⟨C,hnc,hcl,hsub⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds he)
  let E := Prod.fst '' (M ∩ (Prod.snd ⁻¹' C))
  have hE : IsClosed E :=
    ((hc.inter (hcl.preimage continuous_snd)).isCompact.image continuous_fst).isClosed
  have hs : Prod.fst '' M = univ := by
    apply Minimal.full hm (hn.image _) (hc.isCompact.image continuous_fst).isClosed
    rintro j _ ⟨z,hz,rfl⟩
    exact ⟨_,hi j hz,rfl⟩
  obtain ⟨F,hF⟩ := finite_cover hm isOpen_interior ⟨u,mem_interior_iff_mem_nhds.mpr hnc⟩
  have hw (x : X) : ∃ j ∈ F, T j x ∈ E := by
    obtain ⟨⟨x',y⟩,hz,hx⟩ := show x ∈ Prod.fst '' M by rw [hs]; trivial
    change x' = x at hx
    subst x'
    obtain ⟨j,hj',hj⟩ := hF y
    exact ⟨j,hj',_,⟨hi j hz,show T j y ∈ C from interior_subset hj⟩,rfl⟩
  refine ⟨_,isOpen_interior,covers_interior hE F hw,fun x hx => ?_⟩
  obtain ⟨⟨v,w⟩,⟨hm',hw'⟩,hv⟩ := show x ∈ E from interior_subset hx
  change v = x at hv
  subst v
  exact ⟨w,hsub hw',hm'⟩

theorem return_abs {R : Set ℕ} {U : Set X} {a b : ℤ}
    (hr : (a-b).natAbs ∈ R) (h0 : 0 ∉ R) {x : X} (ha : T a x ∈ U)
    (hb : T b x ∈ U) : T.Returns R U := by
  have hp : 0 < (a-b).natAbs := Nat.pos_of_ne_zero (by rintro h; rw [h] at hr; exact h0 hr)
  refine ⟨_,hr,hp,?_⟩
  rcases le_total b a with h|h
  · exact ⟨_,hb,by rw [← T.add, Int.natCast_natAbs, abs_of_nonneg (sub_nonneg.mpr h),
      sub_add_cancel]; exact ha⟩
  · exact ⟨_,ha,by rw [← T.add, Int.natCast_natAbs, abs_of_nonpos (sub_nonpos.mpr h),
      neg_sub, sub_add_cancel]; exact hb⟩
end System

theorem Archive.cross {D : Archive} (h0 : 0 ∉ D.forbidden)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {T : System X} (hm : T.Minimal) (hbad : ¬ T.Recurrent D.forbidden) (k : ℕ) :
    Disjoint (D.relation T k false) (D.relation T k true) := by
  apply disjoint_iff_forall_ne.mpr
  rintro p hp _ hq rfl
  apply hbad
  intro U ho hu
  obtain ⟨V,hv,⟨x,hx⟩,hproj⟩ := System.projection_open (M := D.relation T k false ∩ D.relation T k true) hm ⟨p,hp,hq⟩
    ((D.relation_closed T k false).inter (D.relation_closed T k true))
    (fun j _ h => ⟨D.relation_invariant T k false j h.1,D.relation_invariant T k true j h.2⟩)
    ho hu
  obtain ⟨y,hy,hm0,_⟩ := hproj x hx
  obtain ⟨a,ha,ka,ba,_,x',hx',hu'⟩ := D.approximate T hm0 hv ho hx hy 0
  obtain ⟨w,hw,_,hm1⟩ := hproj x' hx'
  obtain ⟨b,hb,kb,bb,hl,z,⟨_,hz⟩,ht⟩ := D.approximate T hm1
    (hv.inter (ho.preimage (T.cont a.d))) ho ⟨hx',hu'⟩ hw (a.last+1)
  have hab : D.Compatible a b := ⟨ha,hb,hl,ka.trans kb.symm,by simp [ba,bb]⟩
  exact System.return_abs (a := a.d) (b := b.d) (x := z) ⟨a,b,hab,rfl⟩ h0 hz ht

end Katznelson
end
end

/-! ## Katznelson.Force -/

/-! The injection of profiles into the genuine ergodic probabilities,
not into tuples of formal labels. -/
section
noncomputable section
namespace Katznelson
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

def Archive.Repeats (D : Archive) := ∀ k n, ∃ i ≥ n, D.question i = k

variable {D : Archive} {L : ℕ → ℕ} {X : Type} [TopologicalSpace X]
  [CompactSpace X] [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
  {T : System X}

theorem graph_cluster (h : D.Repeats) (T : System X) (μ : ProbabilityMeasure X)
    (L : ℕ → ℕ) (k : ℕ) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ (∀ᶠ n in atTop, D.question (φ n) = k) ∧
      ∃ ν, Tendsto (fun n => graphLaw T μ (L (φ n))) atTop (𝓝 ν) := by
  choose ψ hψ hi using h k
  have hψ' : Tendsto ψ atTop atTop := tendsto_atTop_mono hψ tendsto_id
  obtain ⟨ν,_,φ,hφ,hv⟩ := isCompact_univ.tendsto_subseq
    (x := fun n => graphLaw T μ (L (ψ n))) (fun _ => mem_univ _)
  exact ⟨ψ ∘ φ,hψ'.comp hφ.tendsto_atTop,Eventually.of_forall fun n => hi _,ν,hv⟩

theorem profile_unique (hm : T.Minimal) (hbad : ¬ T.Recurrent D.forbidden)
    (h0 : 0 ∉ D.forbidden) (hr : D.Repeats) {p q : Profile} {μ : ProbabilityMeasure X}
    (hp : Carries D T L p μ) (hq : Carries D T L q μ) : p = q := by
  funext k
  obtain ⟨φ,hφ,hk,ν,hv⟩ := graph_cluster hr T μ L k
  obtain ⟨z,hz,hz'⟩ := ((hp k φ hφ hk ν hv).and (hq k φ hφ hk ν hv)).exists
  have hd := disjoint_left.mp (Archive.cross h0 hm hbad k)
  cases hh : p k <;> cases hh' : q k <;> rw [hh] at hz <;> rw [hh'] at hz'
  · exact False.elim (hd hz hz')
  · exact False.elim (hd hz' hz)

theorem force_cardinal [Nonempty X] {P : Set Profile} (hm : T.Minimal)
    (hbad : ¬ T.Recurrent D.forbidden) (h0 : 0 ∉ D.forbidden) (hr : D.Repeats)
    {η : ℕ → ℝ≥0∞} (hη : ∑' i, η i ≠ ∞) (h : ∀ p ∈ P, Available D L η p) :
    Nonempty (P ↪ T.Boundary) := by
  choose f hf hc using fun p : P => force D T p.val L hη (h p.val p.property)
  refine ⟨⟨fun p => ⟨f p,hf p⟩,?_⟩⟩
  intro p q he
  have he' : f p = f q := congrArg Subtype.val he
  have hs := hc p
  rw [he'] at hs
  exact Subtype.ext (profile_unique hm hbad h0 hr hs (hc q))

end Katznelson
end
end

/-! ## Katznelson.Statements -/

/-! The two main targets and the quantifiers in the cardinal hierarchy.
All Borel laws carry Mathlib's topology of weak convergence. -/
section
namespace Katznelson
open TopologicalSpace

def FourWitness (R : Set ℕ) (Y : Binary) : Prop :=
  0 ∉ R ∧ (∀ r ∈ R, 4 ∣ r) ∧ Bohr R ∧ Y.Strict ∧ Y.Four ∧ Y.Avoids R

def FourTranslates : Prop := ∃ R Y, FourWitness R Y

def Necessary (R : Set ℕ) (P : Set Profile) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X] (T : System X),
    T.Minimal → ¬ T.Recurrent R → Nonempty (P ↪ T.Boundary)

def Prescribes (R : Set ℕ) (P : Set Profile) : Prop :=
  0 ∉ R ∧ Necessary R P ∧
    ∃ Y : Binary, Y.Avoids R ∧ Nonempty (P ≃ₜ Y.act.Boundary)

def Prescription : Prop :=
  ∀ P : Set Profile, P.Nonempty → IsClosed P → ∃ R, Prescribes R P

def TestClass (Q : Type → Prop) (R : Set ℕ) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X] (T : System X),
    T.Minimal → Q T.Boundary → T.Recurrent R

def TRn (n : ℕ) := TestClass (fun A => Nonempty (A ↪ Fin n))
def TRfin := TestClass (fun A => Finite A)
def TRcount := TestClass (fun A => Countable A)

end Katznelson
end

/-! ## Katznelson.Profiles -/

/-! The three specific compact parameter spaces. Position i in the Lean
word is position i+1 in the manuscript. -/
section
noncomputable section
namespace Katznelson
open Filter Topology Set Function TopologicalSpace

def spot (j : ℕ) : Profile := fun i => decide (i+1 = j)
def finiteProfiles (n : ℕ) : Set Profile := range (fun i : Fin (n+1) => spot i.val)
def limitProfiles : Set Profile := range spot

theorem spot_inj : Injective spot := by
  intro j k he
  cases j with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      have h := congrFun he k
      simp [spot] at h
  | succ j =>
    have h := congrFun he j
    simpa [spot] using h

theorem spot_limit : Tendsto spot atTop (𝓝 (spot 0)) := by
  refine tendsto_pi_nhds.mpr fun j => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (j+1)] with i hi
  simp [spot,hi.ne]

theorem limit_closed : IsClosed limitProfiles := by
  have he : insert (spot 0) (range spot) = limitProfiles :=
    insert_eq_of_mem (mem_range_self 0)
  rw [← he]
  exact spot_limit.isCompact_insert_range.isClosed

def finEq (n : ℕ) : Fin (n+1) ≃ finiteProfiles n :=
  Equiv.ofInjective _ (spot_inj.comp Fin.val_injective)

def limEq : ℕ ≃ limitProfiles := Equiv.ofInjective _ spot_inj

theorem limEq_tendsto : Tendsto limEq atTop (𝓝 (limEq 0)) :=
  tendsto_subtype_rng.mpr spot_limit

theorem uncountable_profiles : ¬ Countable Profile := by
  intro hc
  obtain ⟨f,hf⟩ := exists_surjective_nat Profile
  obtain ⟨n,he⟩ := hf (fun i => !f i i)
  have h := congrFun he n
  change f n n = !f n n at h
  cases hh : f n n <;> simp [hh] at h

/-- An explicit Cantor upper bound for every second-countable Hausdorff space. -/
theorem embeds_profiles (Y : Type) [TopologicalSpace Y] [T1Space Y]
    [SecondCountableTopology Y] : Nonempty (Y ↪ Profile) := by
  classical
  obtain ⟨b,hb,_,hb'⟩ := exists_countable_basis Y
  let c := b ∪ {univ}
  have hc : c.Countable := hb.union (countable_singleton _)
  obtain ⟨f,hf⟩ := hc.exists_eq_range ⟨univ,Or.inr rfl⟩
  refine ⟨⟨fun y n => decide (y ∈ f n),?_⟩⟩
  intro x y he
  by_contra hne
  obtain ⟨B,hb,hx,hy⟩ := hb'.exists_subset_of_mem_open
    (show x ∈ ({y}ᶜ : Set Y) from hne) isOpen_compl_singleton
  obtain ⟨j,rfl⟩ := show B ∈ range f by rw [← hf]; exact Or.inl hb
  have hy' : y ∉ f j := fun h => hy h (mem_singleton y)
  have hh := congrFun he j
  simp [hx,hy'] at hh

end Katznelson
end
end

/-! ## Katznelson.Thresholds -/

/-! Section 14. We give the exact three conclusions as a reduction
to the single closed-profile existence assertion. -/
section
noncomputable section
namespace Katznelson
open Filter Topology Set Function TopologicalSpace
variable {R : Set ℕ} {P : Set Profile}

theorem Necessary.test {Q : Type → Prop} (h : Necessary R P)
    (avoid : ∀ A : Type, Q A → (P ↪ A) → False) : TestClass Q R := by
  intro X t c m a b ne T hm hq
  by_contra hbad
  obtain ⟨e⟩ := h T hm hbad
  exact avoid _ hq e

theorem Binary.Avoids.no_test {Y : Binary} (h : Y.Avoids R) {Q : Type → Prop}
    (hQ : Q Y.act.Boundary) : ¬ TestClass Q R :=
  fun h' => h.2 (h' Y.act Y.minimal hQ Y.one Y.clopen.isOpen h.1)

theorem Binary.Avoids.no_top {Y : Binary} (h : Y.Avoids R) : ¬ TopRec R :=
  fun h' => h.2 (h' Y.act Y.minimal Y.one Y.clopen.isOpen h.1)

theorem consecutive (h : Prescription) (n : ℕ) :
    ∃ R : Set ℕ, 0 ∉ R ∧ TRn n R ∧ ¬ TRn (n+1) R ∧
      ∃ Y : Binary, Y.Avoids R ∧ Nonempty (Fin (n+1) ≃ Y.act.Boundary) := by
  obtain ⟨R,h0,hmin,Y,hy,⟨e⟩⟩ := h (finiteProfiles n) (range_nonempty _)
    (finite_range _).isClosed
  let g := (finEq n).trans e.toEquiv
  refine ⟨R,h0,hmin.test (Q := fun A => Nonempty (A ↪ Fin n)) ?_,
    hy.no_test (Q := fun A => Nonempty (A ↪ Fin (n+1))) ⟨g.symm.toEmbedding⟩,Y,hy,⟨g⟩⟩
  rintro A ⟨f⟩ j
  have hcard := Fintype.card_le_of_injective _ (((finEq n).toEmbedding.trans j).trans f).injective
  simp only [Fintype.card_fin] at hcard
  omega

theorem finite_countable (h : Prescription) :
    ∃ R : Set ℕ, 0 ∉ R ∧ TRfin R ∧ ¬ TRcount R ∧
      ∃ Y : Binary, Y.Avoids R ∧ ∃ e : ℕ ≃ Y.act.Boundary,
        Tendsto e atTop (𝓝 (e 0)) := by
  obtain ⟨R,h0,hmin,Y,hy,⟨e⟩⟩ := h limitProfiles (range_nonempty _) limit_closed
  let g := limEq.trans e.toEquiv
  have hc : Countable Y.act.Boundary := g.symm.injective.countable
  refine ⟨R,h0,hmin.test (Q := Finite) ?_,hy.no_test (Q := Countable) hc,Y,hy,g,?_⟩
  · intro A ha j
    have : Finite A := ha
    have hf : Finite ℕ := Finite.of_injective _ (limEq.toEmbedding.trans j).injective
    exact _root_.not_finite ℕ
  · exact (e.continuous.tendsto _).comp limEq_tendsto

def HasContinuumWitnesses (R : Set ℕ) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X] (T : System X),
    T.Minimal → ¬ T.Recurrent R → Nonempty (Profile ≃ T.Boundary)

theorem countable_continuum (h : Prescription) :
    ∃ R : Set ℕ, 0 ∉ R ∧ TRcount R ∧ ¬ TopRec R ∧ HasContinuumWitnesses R ∧
      ∃ Y : Binary, Y.Avoids R ∧ Nonempty (Profile ≃ₜ Y.act.Boundary) := by
  obtain ⟨R,h0,hmin,Y,hy,⟨e⟩⟩ := h univ univ_nonempty isClosed_univ
  refine ⟨R,h0,hmin.test (Q := Countable) ?_,hy.no_top,?_,Y,hy,⟨(Homeomorph.Set.univ Profile).symm.trans e⟩⟩
  · intro A hA j
    have : Countable A := hA
    exact uncountable_profiles ((Equiv.Set.univ Profile).symm.toEmbedding.trans j).injective.countable
  · intro X τ c m a b ne T hm hnr
    obtain ⟨j⟩ := hmin T hm hnr
    obtain ⟨k⟩ := embeds_profiles T.Boundary
    exact Embedding.antisymm ((Equiv.Set.univ Profile).symm.toEmbedding.trans j) k

end Katznelson
end
end

/-! ## Katznelson.SmallTests -/

/-! The sharp finite examples at the first two dimensions. -/
section
namespace Katznelson

theorem torus_half (x : Torus) : ‖x‖ ≤ (1:ℝ)/2 := by
  simpa only [abs_one] using AddCircle.norm_le_half_period 1 (x := x) one_ne_zero

theorem double_at_half {x : Torus} (h : ¬ ‖x‖ < (1:ℝ)/2) :
    (2 : ℕ) • x = 0 := by
  have he := (torus_half x).antisymm (not_lt.mp h)
  clear h
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective x
  change ‖(a : Torus)‖ = (1:ℝ)/2 at he
  change (2 : ℕ) • (a : Torus) = 0
  rw [AddCircle.norm_eq] at he
  generalize round ((1 : ℝ)⁻¹ * a) = z at he
  rw [← torus_sub_integer a z,← AddCircle.coe_nsmul, nsmul_eq_mul]
  apply (AddCircle.coe_eq_zero_iff _).2
  rcases (abs_eq (by norm_num : 0 ≤ (1:ℝ)/2)).mp he with h | h
  · exact ⟨1, by norm_num; linarith⟩
  · exact ⟨-1, by norm_num; linarith⟩

theorem tests_one : Tests {1} 1 1 := by
  intro α
  refine ⟨1,rfl,by decide,fun j => ?_⟩
  rw [one_smul]
  linarith [torus_half (α j)]

theorem tests_two : Tests {1,2,4} 2 (1/2) := by
  intro α
  by_contra hn
  have bad (n : ℕ) (h : n ∈ ({1,2,4} : Set ℕ)) (hp : 0 < n) :
      ∃ i, ¬ ‖n • α i‖ < (1:ℝ)/2 :=
    not_forall.mp (fun hh => hn ⟨n,h,hp,hh⟩)
  obtain ⟨i,hi⟩ := bad 1 (by simp) (by decide)
  obtain ⟨j,hj⟩ := bad 2 (by simp) (by decide)
  obtain ⟨k,hk⟩ := bad 4 (by simp) (by decide)
  rw [one_smul] at hi
  have h2 := double_at_half hi
  have h4 (l : Fin 2) (hl : (2:ℕ) • (2:ℕ) • α l = 0) : (4:ℕ) • α l = 0 := by
    rw [← mul_smul] at hl
    exact hl
  have ij : i ≠ j := by
    rintro rfl
    rw [h2] at hj
    norm_num at hj
  have ik : i ≠ k := by
    rintro rfl
    rw [h4 i (by rw [h2,smul_zero])] at hk
    norm_num at hk
  have jk : j ≠ k := by
    rintro rfl
    rw [h4 j (double_at_half hj)] at hk
    norm_num at hk
  omega

theorem example_one : Colorable {1} 2 := by
  refine ⟨fun x => ⟨(x % 2).toNat,by omega⟩,?_⟩
  rintro n (rfl : n = 1) hp x hx
  have he := congrArg Fin.val hx
  change ((x+(1 : ℕ)) % 2).toNat = (x % 2).toNat at he
  omega

theorem example_two : Colorable {1,2,4} 3 := by
  refine ⟨fun x => ⟨(x % 3).toNat,by omega⟩,?_⟩
  intro n hn hp x hx
  have he := congrArg Fin.val hx
  change ((x+n) % 3).toNat = (x % 3).toNat at he
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  omega

end Katznelson
end

/-! ## Katznelson.Tests -/

/-! Exact minima in the finite rotation questions. The upper bound four is
localized to one explicitly named input, a four-colorable Bohr set. -/
section
namespace Katznelson
open Set
variable {R S : Set ℕ} {d q : ℕ} {ε : ℝ}

theorem Colorable.subset (h : Colorable R q) (hs : S ⊆ R) : Colorable S q := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun n hn => hc n (hs hn)⟩

theorem open_hits (d : ℕ) (ε : ℝ) (n : ℕ) :
    IsOpen {α : Fin d → Torus | Hits α ε n} := by
  let U (j : Fin d) := {α : Fin d → Torus | ‖n • α j‖ < ε}
  have ho (j : Fin d) : IsOpen (U j) :=
    isOpen_lt ((continuous_nsmul n).comp (continuous_apply j)).norm continuous_const
  have he : {α : Fin d → Torus | Hits α ε n} = ⋂ j, U j := by
    ext
    simp only [Hits, U, mem_iInter, mem_ofPred_eq]
  exact he ▸ isOpen_iInter_of_finite ho

theorem Tests.finite (h : Tests R d ε) :
    ∃ S ⊆ R, S.Finite ∧ 0 ∉ S ∧ Tests S d ε := by
  let I := {r : ℕ // r ∈ R ∧ 0 < r}
  let U (r : I) := {α : Fin d → Torus | Hits α ε r.val}
  have hu : univ ⊆ ⋃ r : I, U r := by
    intro α _
    obtain ⟨r,hr,hp,ha⟩ := h α
    exact mem_iUnion.mpr ⟨⟨r,hr,hp⟩,ha⟩
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover U (fun _ => open_hits _ _ _) hu
  refine ⟨Subtype.val '' (↑F : Set I),?_,F.finite_toSet.image _,?_,?_⟩
  · rintro _ ⟨r,_,rfl⟩
    exact r.property.1
  · rintro ⟨r,_,hr⟩
    exact r.property.2.ne' hr
  · intro α
    obtain ⟨r,hr,ha⟩ := mem_iUnion₂.mp (hF (mem_univ α))
    exact ⟨r,⟨r,hr,rfl⟩,r.property.2,ha⟩

def LeastColors (P : Set ℕ → Prop) (q : ℕ) : Prop :=
  (∃ R, 0 ∉ R ∧ P R ∧ Colorable R q) ∧
  ∀ k < q, ∀ R : Set ℕ, P R → ¬ Colorable R k

def FiniteTest (d : ℕ) (R : Set ℕ) := R.Finite ∧ Tests R d (1/(d:ℝ))

theorem lower_finite (hd : 0 < d) (k : ℕ) (hk : k < min (d+1) 4)
    (S : Set ℕ) (h : FiniteTest d S) : ¬ Colorable S k := by
  rcases Nat.eq_zero_or_pos k with he | hp
  · subst k
    rintro ⟨c,_⟩
    exact Fin.elim0 (c 0)
  have h₁ : 0 < (k : ℝ) := by positivity
  have h₂ : (k : ℝ) ≤ d := by exact_mod_cast (show k ≤ d by omega)
  exact tests_not_colorable h.2 hd hp (by omega) (one_div_le_one_div_of_le h₁ h₂)

theorem least_one : LeastColors (FiniteTest 1) 2 := by
  refine ⟨⟨{1},by simp,⟨finite_singleton _,?_⟩,example_one⟩,lower_finite (d := 1) (by decide)⟩
  simpa using tests_one

theorem least_two : LeastColors (FiniteTest 2) 3 := by
  refine ⟨⟨{1,2,4},by simp,⟨by simp,?_⟩,example_two⟩,lower_finite (d := 2) (by decide)⟩
  simpa using tests_two

theorem chromatic_minima (h : Bohr R) (hc : Colorable R 4) (h0 : 0 ∉ R)
    (hd : 0 < d) :
    LeastColors (fun S => BohrRank S d) 4 ∧ LeastColors (FiniteTest d) (min (d+1) 4) := by
  refine ⟨⟨⟨R,h0,h d hd,hc⟩,?_⟩,?_⟩
  · intro k hk S hs hco
    exact tests_not_colorable (hs (1/3) (by norm_num)) hd
      (show 0 < 3 by decide) le_rfl (by norm_num) (hco.mono (by omega))
  · rcases (show d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with rfl | rfl | hl
    · exact least_one
    · exact least_two
    obtain ⟨S,hs,hf,hz,ht⟩ := (h d hd (1/d) (by positivity)).finite
    exact ⟨⟨S,hz,⟨hf,ht⟩,(hc.subset hs).mono (by omega)⟩,lower_finite hd⟩

end Katznelson
end

/-! ## Katznelson.Tetrahedron -/

/-! The regular tetrahedron as four unnormalised linear forms.
Using coordinates ±1 avoids square roots. -/
section
namespace Katznelson

abbrev Vec := Fin 3 → ℝ
def UnitVec (x : Vec) := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1
def Near (x y : Vec) := ∀ j, |x j - y j| ≤ 1/16

noncomputable def score (i : Fin 4) (x : Vec) : ℝ :=
  if i = 0 then x 0 + x 1 + x 2
  else if i = 1 then x 0 - x 1 - x 2
  else if i = 2 then -x 0 + x 1 - x 2
  else -x 0 - x 1 + x 2

theorem score_cont (i : Fin 4) : Continuous (score i) := by
  unfold score
  split_ifs <;> fun_prop

theorem score_neg (i : Fin 4) (x : Vec) : score i (-x) = -score i x := by
  unfold score
  simp only [Pi.neg_apply]
  split_ifs <;> ring

theorem near_score (i : Fin 4) {x y : Vec} (h : Near x y) : score i x - score i y ≤ 3/16 := by
  have h0 := abs_le.mp (h 0)
  have h1 := abs_le.mp (h 1)
  have h2 := abs_le.mp (h 2)
  unfold score
  split_ifs <;> linarith

theorem tetrahedron {x : Vec} (h : UnitVec x) : ∃ i : Fin 4, 9/16 ≤ score i x := by
  by_contra! he
  let a := score 0 x
  let b := score 1 x
  let c := score 2 x
  let d := score 3 x
  have hab : 0 < 9/16 - a := sub_pos.mpr (he 0)
  have hbb : 0 < 9/16 - b := sub_pos.mpr (he 1)
  have hcb : 0 < 9/16 - c := sub_pos.mpr (he 2)
  have hdb : 0 < 9/16 - d := sub_pos.mpr (he 3)
  have hz : a + b + c + d = 0 := by
    norm_num [a,b,c,d,score]
    ring
  have hq : a^2 + b^2 + c^2 + d^2 = 4 := by
    unfold UnitVec at h
    norm_num [a,b,c,d,score]
    linarith
  have hzz : (a+b+c+d)^2 = 0 := by rw [hz]; norm_num
  linarith only [hz,hzz,hq,mul_pos hab hbb,mul_pos hab hcb,mul_pos hab hdb,
    mul_pos hbb hcb,mul_pos hbb hdb,mul_pos hcb hdb]

end Katznelson
end

/-! ## Katznelson.Strict -/

/-! Almost one-to-one coding of the four-translate construction. -/
section
noncomputable section
namespace Katznelson
open MeasureTheory TopologicalSpace Set Filter
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X] {T : System X} {V : Set X}

theorem Coding.strict (C : Coding T V) (hm : T.Minimal) (ho : IsOpen V)
    {μ : ProbabilityMeasure X} (he : ∀ ν, T.InvariantLaw ν → ν = μ)
    (hz : (μ : Measure X) (frontier V) = 0) : C.model.Strict := by
  have same (ρ : ProbabilityMeasure C.M) (hi : C.move.InvariantLaw ρ) :
      (ρ : Measure C.M).map Subtype.val = (μ : Measure X).map (fun x => (x,name T V x)) := by
    have hp := he _ ((C.factorX hm).invariant hi)
    rw [C.lift_eq hm ho ρ hi (by rw [hp]; exact hz),hp]
  obtain ⟨ν,hν⟩ := C.model.act.invariant_exists
  refine ⟨ν,hν,fun ν' hν' => ?_⟩
  let s : Factor C.move C.model.act := C.second
  obtain ⟨ρ,hρ,hp⟩ := s.lift_invariant hν
  obtain ⟨ρ',hρ',hp'⟩ := s.lift_invariant hν'
  have hi : ρ = ρ' := ProbabilityMeasure.toMeasure_injective
    ((MeasurableEmbedding.subtype_coe C.closed.measurableSet).map_injective
      ((same _ hρ).trans (same _ hρ').symm))
  rw [← hp,← hp',hi]

theorem four_from_open [Nonempty X] {R : Set ℕ} (h0 : 0 ∉ R)
    (h4 : ∀ r ∈ R, 4 ∣ r) (hb : Bohr R) (hm : T.Minimal) (ho : IsOpen V)
    (hc : ∀ x, ∃ i : Fin 4, T i.val x ∈ V)
    (hno : ¬ T.Returns R V) {μ : ProbabilityMeasure X}
    (he : ∀ ν, T.InvariantLaw ν → ν = μ) (hz : (μ : Measure X) (frontier V) = 0) :
    ∃ Y, FourWitness R Y := by
  obtain ⟨C⟩ := Coding.exists_code T V
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨i,hi⟩ := hc x
  refine ⟨C.model,h0,h4,hb,C.strict hm ho he hz,?_,C.avoids hm ho ⟨_,hi⟩ hno⟩
  let F := Finset.univ.image (fun i : Fin 4 => (i.val:ℤ))
  have hF (x : X) : ∃ j ∈ F, T j x ∈ V := by
    obtain ⟨i,hi⟩ := hc x
    exact ⟨_,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩,hi⟩
  intro y
  obtain ⟨j,hj,hy⟩ := C.cover hF y
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
  exact ⟨i,hy⟩

end Katznelson
end
end

/-! ## Katznelson.Reversal -/

/-! Section 7. A continuous vector reversing on the forbidden steps,
together with a cycling counter, yields a four-translate binary witness. -/
section
noncomputable section
namespace Katznelson
open Set MeasureTheory TopologicalSpace

variable {X : Type} [TopologicalSpace X] {T : System X} {R : Set ℕ}

structure Reversal (T : System X) (R : Set ℕ) where
  v : X → Vec
  c : X → Fin 4
  cv : Continuous v
  cc : Continuous c
  unit : ∀ x, UnitVec (v x)
  cycles : ∀ x j, ∃ i : Fin 4, c (T i.val x) = j
  fixed : ∀ r ∈ R, 0 < r → ∀ x, c (T r x) = c x
  slow : ∀ x (i : Fin 4), Near (v x) (v (T i.val x))
  flip : ∀ r ∈ R, 0 < r → ∀ x, Near (v (T r x)) (-v x)

namespace Reversal
variable (H : Reversal T R)
def g (x : X) := score (H.c x) (H.v x)

theorem continuous : Continuous H.g := by
  have hc : Continuous (fun p : Fin 4 × Vec => score p.1 p.2) :=
    continuous_prod_of_discrete_left.mpr fun i => score_cont i
  exact hc.comp (H.cc.prodMk H.cv)

theorem covers (x : X) : ∃ i : Fin 4, 1/3 < H.g (T i.val x) := by
  obtain ⟨j,hj⟩ := tetrahedron (H.unit x)
  obtain ⟨i,hi⟩ := H.cycles x j
  refine ⟨i,?_⟩
  unfold g
  rw [hi]
  linarith [near_score j (H.slow x i)]

theorem forbids {t : ℝ} (ht : 1/5 < t) : ¬ T.Returns R {x | t < H.g x} := by
  rintro ⟨n,hn,hp,x,hx,hy⟩
  change t < score (H.c x) (H.v x) at hx
  change t < score (H.c (T n x)) (H.v (T n x)) at hy
  rw [H.fixed n hn hp x] at hy
  have he := near_score (H.c x) (H.flip n hn hp x)
  rw [score_neg] at he
  linarith

def restrict {A : Set X} (hi : T.Invariant A) : Reversal (T.Restricted A hi) R where
  v x := H.v x
  c x := H.c x
  cv := H.cv.comp continuous_subtype_val
  cc := H.cc.comp continuous_subtype_val
  unit x := H.unit x
  cycles x := H.cycles x
  fixed r hr hp x := H.fixed r hr hp x
  slow x := H.slow x
  flip r hr hp x := H.flip r hr hp x

variable [MeasurableSpace X] [BorelSpace X]

theorem threshold (μ : ProbabilityMeasure X) :
    ∃ t ∈ Ioo (1/5:ℝ) (1/3), (μ : Measure X) (frontier {x | t < H.g x}) = 0 := by
  have hc := Measure.countable_meas_level_set_pos (μ := (μ : Measure X)) H.continuous.measurable
  have hd := dense_biInter_of_isOpen (fun _ _ => isOpen_compl_singleton)
    hc (fun r _ => dense_compl_singleton r)
  obtain ⟨t,ht,hs⟩ := hd.inter_open_nonempty _ isOpen_Ioo
    (nonempty_Ioo.mpr (by norm_num : (1:ℝ)/5 < 1/3))
  refine ⟨t,ht,?_⟩
  have hz : (μ : Measure X) {x | H.g x = t} = 0 :=
    nonpos_iff_eq_zero.mp (le_of_not_gt fun h => mem_iInter₂.mp hs t h (mem_singleton t))
  refine measure_mono_null ?_ hz
  intro x hx
  exact (show t = H.g x from frontier_lt_subset_eq continuous_const H.continuous hx).symm

include H in
theorem binary [CompactSpace X] [Nonempty X] [MetrizableSpace X]
    (hm : T.Minimal) (hu : ∃! μ, T.InvariantLaw μ)
    (h0 : 0 ∉ R) (h4 : ∀ r ∈ R, 4 ∣ r) (hb : Bohr R) :
    ∃ Y, FourWitness R Y := by
  obtain ⟨μ,_,he⟩ := hu
  obtain ⟨t,ht,hz⟩ := H.threshold μ
  refine four_from_open h0 h4 hb hm (isOpen_lt continuous_const H.continuous)
    ?_ (H.forbids ht.1) he hz
  intro x
  obtain ⟨i,hi⟩ := H.covers x
  exact ⟨i,ht.2.trans hi⟩

end Reversal
end Katznelson
end
end

/-! ## Katznelson.Terminal -/

/-! Reduction of the sharp four-color conclusion to the compact system,
without assuming that this auxiliary system is minimal. -/
section
noncomputable section
namespace Katznelson
open MeasureTheory Set TopologicalSpace Function

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] {T : System X} {R : Set ℕ}

theorem System.restrict_unique (hu : ∃! μ, T.InvariantLaw μ)
    {A : Set X} (hn : A.Nonempty) (hc : IsClosed A) (hi : T.Invariant A) :
    ∃! μ, (T.Restricted A hi).InvariantLaw μ := by
  have : Nonempty A := hn.to_subtype
  have : CompactSpace A := isCompact_iff_compactSpace.mp hc.isCompact
  have h (μ : ProbabilityMeasure A) (hm : (T.Restricted A hi).InvariantLaw μ) :
      T.InvariantLaw (μ.map Subtype.val) := by
    intro j
    refine ⟨(T.cont j).measurable,?_⟩
    have hj := (hm j).map_eq
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_map (T.cont _).measurable
      measurable_subtype_coe]
    have he : T j ∘ (Subtype.val : A → X) =
        Subtype.val ∘ (T.Restricted A hi) j := rfl
    rw [he,← Measure.map_map measurable_subtype_coe
      ((T.Restricted A hi).cont _).measurable,hj]
  obtain ⟨ν,hν⟩ := (T.Restricted A hi).invariant_exists
  refine ⟨ν,hν,fun ρ hρ => ?_⟩
  have he := hu.unique (h ρ hρ) (h ν hν)
  exact ProbabilityMeasure.toMeasure_injective
    ((MeasurableEmbedding.subtype_coe hc.measurableSet).map_injective
      (congrArg ProbabilityMeasure.toMeasure he))

theorem reversal_implies_four [Nonempty X] (H : Reversal T R)
    (hu : ∃! μ, T.InvariantLaw μ) (h0 : 0 ∉ R)
    (h4 : ∀ r ∈ R, 4 ∣ r) (hb : Bohr R) : ∃ Y, FourWitness R Y := by
  have hi : T.Invariant univ := fun _ _ _ => trivial
  obtain ⟨A,_,hn,hc,hA,hm⟩ := System.min_inside univ_nonempty isClosed_univ hi
  have : Nonempty A := hn.to_subtype
  have : CompactSpace A := isCompact_iff_compactSpace.mp hc.isCompact
  exact (H.restrict hA).binary hm (System.restrict_unique hu hn hc hA) h0 h4 hb

theorem FourWitness.exactly_four {Y : Binary} (h : FourWitness R Y) : ChromaticNumber R 4 := by
  obtain ⟨_,_,hb,_,hc,_,hr⟩ := h
  refine ⟨?_,fun q hq => hb.no_three (by omega)⟩
  by_contra hco
  exact hr (System.cover_translate_return hco ⟨fun i => i.val,hc⟩)

/-- Corollary 4.1 given the sharp four-translate construction. -/
theorem exact_minima_of_four (h : FourTranslates) {d : ℕ} (hd : 0 < d) :
    LeastColors (fun S => BohrRank S d) 4 ∧ LeastColors (FiniteTest d) (min (d+1) 4) := by
  obtain ⟨R,Y,hY⟩ := h
  exact chromatic_minima hY.2.2.1 hY.exactly_four.1 hY.1 hd

end Katznelson
end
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

/-! ## Katznelson.Weights -/

/-! The finite spectral weights and normalization. -/
section
noncomputable section
namespace Katznelson
open Finset
open scoped ComplexConjugate

def weight (F : Finset ℕ) (t : Torus) : ℝ :=
  ‖∑ j ∈ F, ch j t‖ ^ 2

theorem weight_nonneg (F : Finset ℕ) (t : Torus) : 0 ≤ weight F t := sq_nonneg _

theorem weight_zero (F : Finset ℕ) : weight F 0 = (F.card:ℝ)^2 := by
  simp [weight]

theorem weight_mul (F : Finset ℕ) (n : ℤ) (t : Torus) :
    (weight F t : ℂ) * ch n t =
      ∑ i ∈ F, ∑ j ∈ F, ch ((i:ℤ)-j+n) t := by
  rw [weight,Complex.sq_norm,← Complex.mul_conj,map_sum,Finset.sum_mul,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [ch_add,sub_eq_add_neg,ch_add,ch_neg]

theorem weight_expand (F : Finset ℕ) (q : ℕ) (n : ℤ) :
    ∑ k ∈ range q, (weight F (k • root q) : ℂ) * ch n (k • root q) =
      ∑ i ∈ F, ∑ j ∈ F, ∑ k ∈ range q, ch ((i:ℤ)-j+n) (k • root q) := by
  simp_rw [weight_mul]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

def period (m : ℕ) := 2*(m+1)

theorem total_weight {F : Finset ℕ} {m : ℕ} (hs : F ⊆ range (m+1)) :
    ∑ k ∈ range (period m), weight F (k • root (period m)) =
      (F.card:ℝ) * period m := by
  have ht := weight_expand F (period m) 0
  simp only [ch_0,mul_one,add_zero] at ht
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,ht,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast]
  have he (i : ℕ) (hi : i ∈ F) :
      ∑ j ∈ F, ∑ k ∈ range (period m), ch ((i:ℤ)-j) (k • root (period m)) = (period m:ℂ) := by
    rw [sum_eq_single_of_mem i hi]
    · simp
    · intro j hj hji
      have hi' := mem_range.mp (hs hi)
      have hj' := mem_range.mp (hs hj)
      exact finite_orthogonal (by unfold period; omega) (by omega)
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]

theorem zero_weight {F : Finset ℕ} {m : ℕ} (hs : F ⊆ range (m+1))
    {n : ℤ} (hn : n.natAbs ≤ m) (ha : ∀ i ∈ F, ∀ j ∈ F, (i:ℤ) + n ≠ j) :
    ∑ k ∈ range (period m), (weight F (k • root (period m)) : ℂ) *
      ch n (k • root (period m)) = 0 := by
  rw [weight_expand]
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  have hi' := mem_range.mp (hs hi)
  have hj' := mem_range.mp (hs hj)
  have h := ha i hi j hj
  exact finite_orthogonal (by unfold period; omega) (by omega)

end Katznelson
end
end

/-! ## Katznelson.Spectral -/

/-! Normalized discrete spectral probabilities. -/
section
noncomputable section
namespace Katznelson
open MeasureTheory Finset
open scoped ENNReal

def fourier (μ : Measure Torus) (n : ℤ) := ∫ t, ch n t ∂μ

structure Block (m : ℕ) where
  F : Finset ℕ
  inside : F ⊆ range (m+1)
  ne : F.Nonempty
namespace Block
variable {m : ℕ} (B : Block m)

def mass (k : ℕ) : ℝ := weight B.F (k • root (period m)) / (B.F.card * (period m:ℝ))

theorem mass_nn (k : ℕ) : 0 ≤ B.mass k :=
  div_nonneg (weight_nonneg _ _) (by positivity)

theorem mass_sum : ∑ k ∈ range (period m), B.mass k = 1 := by
  have h := B.ne.card_pos
  unfold mass
  rw [← Finset.sum_div,total_weight B.inside,div_self]
  unfold period
  positivity

def atom (k : ℕ) := ENNReal.ofReal (B.mass k) • Measure.dirac (k • root (period m))

def law : ProbabilityMeasure Torus :=
  ⟨∑ k ∈ range (period m), B.atom k, by
    constructor
    rw [Measure.finsetSum_apply]
    simp only [atom,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => B.mass_nn k),B.mass_sum,
      ENNReal.ofReal_one]⟩

theorem law_coe : (B.law : Measure Torus) = ∑ k ∈ range (period m), B.atom k := rfl

theorem lower_atom : ENNReal.ofReal (B.F.card / (period m:ℝ)) ≤ (B.law : Measure Torus) {0} := by
  rw [law_coe,Measure.finsetSum_apply]
  have h := B.ne.card_pos
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => B.atom k {0}) (fun _ _ => bot_le)
    (show 0 ∈ range (period m) by simp [period]))
  simp only [atom,Measure.smul_apply,smul_eq_mul,zero_smul,Measure.dirac_apply,
    Set.indicator_of_mem (Set.mem_singleton _),Pi.one_apply,mul_one,mass,weight_zero]
  apply ENNReal.ofReal_le_ofReal
  have hq : 0 < period m := by unfold period; omega
  apply le_of_eq
  field_simp

theorem law_zero {n : ℤ} (hn : n.natAbs ≤ m) (ha : ∀ i ∈ B.F, ∀ j ∈ B.F, (i:ℤ)+n ≠ j) :
    fourier B.law n = 0 := by
  rw [fourier,law_coe]
  have hint (k : ℕ) (_ : k ∈ range (period m)) : Integrable (ch n) (B.atom k) :=
    (integrable_dirac (f := ch n) (enorm_lt_top)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure hint]
  have he (k : ℕ) : (∫ t, ch n t ∂B.atom k) =
      ((weight B.F (k • root (period m)) : ℂ) * ch n (k • root (period m))) /
        ((B.F.card * (period m:ℝ) : ℝ) : ℂ) := by
    rw [atom,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (B.mass_nn k),
      Complex.real_smul,mass,Complex.ofReal_div,div_mul_eq_mul_div]
  simp_rw [he]
  rw [← Finset.sum_div,zero_weight B.inside hn ha,zero_div]

end Block
end Katznelson
end
end

/-! ## Katznelson.Intervals -/

/-! Positive upper Banach density is expressed by a fixed positive
proportion on intervals of arbitrarily large lengths m+1. -/
section
noncomputable section
namespace Katznelson
open MeasureTheory Filter Topology

open Classical in
def offsets (A : Set ℤ) (a : ℤ) (m : ℕ) :=
  (Finset.range (m+1)).filter fun i : ℕ => a+i ∈ A

theorem mem_offsets {A : Set ℤ} {a : ℤ} {m i : ℕ} :
    i ∈ offsets A a m ↔ i < m+1 ∧ a+i ∈ A := by
  simp [offsets]

def Positive (A : Set ℤ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ m ≥ N, ∃ a : ℤ,
    δ * ((m:ℝ)+1) ≤ (offsets A a m).card

def Diff (A : Set ℤ) := {n : ℤ | ∃ a ∈ A, a+n ∈ A}

theorem Positive.blocks {A : Set ℤ} (h : Positive A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ (m : ℕ) (B : Block m), N ≤ m ∧
      δ ≤ (B.F.card:ℝ) / period m ∧
      ∀ n ∉ Diff A, ∀ i ∈ B.F, ∀ j ∈ B.F, (i:ℤ)+n ≠ j := by
  classical
  obtain ⟨δ,hδ,h⟩ := h
  refine ⟨δ/2,by positivity,fun N => ?_⟩
  obtain ⟨m,hm,a,ha⟩ := h N
  have hp : 0 < ((offsets A a m).card:ℝ) :=
    lt_of_lt_of_le (by positivity) ha
  let B : Block m := ⟨offsets A a m,Finset.filter_subset _ _,
    Finset.card_pos.mp (by exact_mod_cast hp)⟩
  refine ⟨m,B,hm,?_,?_⟩
  · change δ/2 ≤ ((offsets A a m).card:ℝ) / period m
    have hmp : 0 < period m := by unfold period; omega
    rw [le_div_iff₀ (by positivity)]
    unfold period
    push_cast
    linarith
  · intro n hn i hi j hj he
    apply hn
    exact ⟨_,(mem_offsets.mp hi).2,by rw [add_assoc,he]; exact (mem_offsets.mp hj).2⟩

theorem Positive.spectral {A : Set ℤ} (h : Positive A) :
    ∃ μ : ProbabilityMeasure Torus, 0 < (μ : Measure Torus) {0} ∧
      ∀ n ∉ Diff A, fourier μ n = 0 := by
  classical
  obtain ⟨δ,hδ,h⟩ := h.blocks
  choose m B hm hd hdif using h
  let ν (k : ℕ) := (B k).law
  obtain ⟨μ,_,φ,hφ,hμ⟩ := isCompact_univ.tendsto_subseq
    (x := ν) (fun _ => Set.mem_univ _)
  refine ⟨μ,?_,?_⟩
  · have hu := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ
      (isClosed_singleton (x := (0:Torus)))
    refine (ENNReal.ofReal_pos.mpr hδ).trans_le (le_trans ?_ hu)
    refine le_limsup_of_frequently_le (Eventually.frequently (Eventually.of_forall fun j => ?_))
    exact (ENNReal.ofReal_le_ofReal (hd (φ j))).trans (B (φ j)).lower_atom
  intro n hn
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ
    (BoundedContinuousFunction.mkOfCompact ⟨_,ch_cont n⟩)
  apply tendsto_nhds_unique ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop n.natAbs)] with j hj
  exact ((B (φ j)).law_zero (le_trans hj (hm _)) (hdif _ n hn)).symm

end Katznelson
end
end

/-! ## Katznelson.Gaps -/

/-! A syndetic binary word gives positive upper Banach density. -/
section
noncomputable section
namespace Katznelson
open Finset

def GapFour (A : Set ℤ) : Prop := ∀ j : ℤ, ∃ u : Fin 4, j+u.val ∈ A

theorem GapFour.positive {A : Set ℤ} (h : GapFour A) : Positive A := by
  classical
  choose u hu using h
  refine ⟨1/8,by norm_num,fun N => ⟨N+5,by omega,0,?_⟩⟩
  let f : ℕ → ℕ × Fin 4 := fun i => (i+(u i).val, u i)
  have hf : Function.Injective f := by
    intro i j he
    have he₁ : i + (u i).val = j + (u j).val := congrArg Prod.fst he
    have he₂ : u i = u j := congrArg Prod.snd he
    rw [he₂] at he₁
    omega
  have ht : (range (N+3)).card ≤ ((offsets A 0 (N+5)) ×ˢ (univ : Finset (Fin 4))).card := by
    refine card_le_card_of_injOn f ?_ hf.injOn
    intro i hi
    have hlt := mem_range.mp hi
    apply mem_product.mpr
    refine ⟨mem_offsets.mpr ⟨?_,?_⟩,mem_univ _⟩
    · change i+(u i).val < _
      omega
    · change 0+((i+(u i).val : ℕ):ℤ) ∈ A
      simpa using hu i
  rw [card_range,card_product,card_univ,Fintype.card_fin] at ht
  have hu' : (N:ℝ)+3 ≤ ((offsets A 0 (N+5)).card:ℝ) * 4 := by exact_mod_cast ht
  push_cast
  linarith

def Ones (y : Bits) := {j | y j = true}

def UniformWord (y : Bits) : Prop :=
  ∀ F : Finset ℤ, Syndetic {t | ∀ k ∈ F, y (k+t) = y k}

namespace Binary
variable (Y : Binary) (y : Y.states)

theorem one_iff (n : ℤ) : Y.act n y ∈ Y.one ↔ y.val n = true := by
  change y.val (0+n) = true ↔ _
  rw [zero_add]

theorem uniform_word : UniformWord y.val := by
  intro F
  let U : Set Y.states := {x | ∀ k ∈ F, x.val k = y.val k}
  have ho : IsOpen U := by
    change IsOpen {x : Y.states | ∀ k ∈ F, x.val k = y.val k}
    simp only [Set.ofPred_forall]
    apply isOpen_biInter_finset
    intro k _
    have h : Continuous (fun x : Y.states => x.val k) :=
      (continuous_apply k).comp continuous_subtype_val
    exact IsOpen.preimage h (isOpen_discrete {y.val k})
  obtain ⟨G,hG⟩ := Y.act.finite_cover Y.minimal ho ⟨y,fun _ _ => rfl⟩
  refine ⟨G,fun t => ?_⟩
  obtain ⟨j,hj,hu⟩ := hG (Y.act t y)
  rw [← Y.act.add,add_comm] at hu
  exact ⟨j,hj,hu⟩

theorem gap (h : Y.Four) : GapFour (Ones y.val) := by
  intro j
  obtain ⟨u,hu⟩ := h (Y.act j y)
  rw [← Y.act.add,add_comm,one_iff] at hu
  exact ⟨u,hu⟩

theorem avoid_diff {R : Set ℕ} (h : Y.Avoids R) {r : ℕ} (hr : r ∈ R) (hp : 0 < r) :
    (r:ℤ) ∉ Diff (Ones y.val) := by
  rintro ⟨j,hj,he⟩
  apply h.2
  refine ⟨r,hr,hp,Y.act j y,(Y.one_iff y j).mpr hj,?_⟩
  rw [← Y.act.add,add_comm,one_iff]
  exact he

end Binary
end Katznelson
end
end

/-! ## Katznelson.Boxes -/

/-! Signed Bohr neighborhoods. -/
section
noncomputable section
namespace Katznelson
open Filter Topology

structure Box where
  d : ℕ
  pos : 0 < d
  α : Fin d → Torus
  ε : ℝ
  rad : 0 < ε

def Box.region (B : Box) : Set ℤ := {n | ∀ i, ‖n • B.α i‖ < B.ε}

theorem Box.zero (B : Box) : (0:ℤ) ∈ B.region := by
  intro i
  simpa using B.rad

def shrink (α : ℕ → Torus) (n : ℕ) : Box where
  d := n+1
  pos := by omega
  α i := α i.val
  ε := ((n : ℝ)+1)⁻¹
  rad := by positivity

theorem shrink_limit {α : ℕ → Torus} {s : ℕ → ℤ}
    (h : ∀ n, s n ∈ (shrink α n).region) (i : ℕ) :
    Tendsto (fun n => ch (s n) (α i)) atTop (𝓝 1) := by
  have hu : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n => s n • α i) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n : ℕ => ((n:ℝ)+1)⁻¹)
    · filter_upwards [eventually_ge_atTop i] with n hn
      exact (h n ⟨i,by simp [shrink]; omega⟩).le
    exact tendsto_inv_atTop_zero.comp hu
  simpa [ch, Function.comp_def] using ((ch_cont 1).tendsto _).comp he
end Katznelson
end
end

/-! ## Katznelson.Intersect -/

/-! Positive recurrent sets remain Bohr recurrent after localization. -/
section
noncomputable section
namespace Katznelson

def positivePart (D : Set ℤ) : Set ℕ := {n | 0 < n ∧ (n:ℤ) ∈ D}

theorem Bohr.inside {R : Set ℕ} (hR : Bohr R) (B : Box)
    {D : Set ℤ} (hd : ∀ n ∈ R, 0 < n → (n:ℤ) ∉ D) :
    Bohr (positivePart (B.region \ D)) := by
  intro d hd' ε hε α
  obtain ⟨n,hn,hp,ht⟩ := hR (d+B.d) (by omega) _ (lt_min hε B.rad)
    (Fin.append α B.α)
  refine ⟨n,⟨hp,?_,hd n hn hp⟩,hp,?_⟩
  · intro i
    have hx := (lt_min_iff.mp (ht (Fin.natAdd d i))).2
    simpa using hx
  intro i
  have hx := (lt_min_iff.mp (ht (Fin.castAdd B.d i))).1
  simpa using hx

theorem Bohr.exists_pos {R : Set ℕ} (hR : Bohr R) : ∃ n ∈ R, 0 < n := by
  obtain ⟨n,hn,hp,_⟩ := hR 1 one_pos 1 one_pos (fun _ => 0)
  exact ⟨n,hn,hp⟩

end Katznelson
end
end

/-! ## Katznelson.Kernel -/

/-! Uniformity in the left endpoint in Wiener's estimate. -/
section
noncomputable section
namespace Katznelson
open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate

def kernel (a : ℤ) (m : ℕ) (t : Torus) : ℂ :=
  (∑ k ∈ range (m+1), ch (a + (k:ℤ)) t) / (↑(m+1:ℕ):ℂ)

theorem kernel_cont (a : ℤ) (m : ℕ) : Continuous (kernel a m) := by
  unfold kernel
  exact (continuous_finsetSum _ fun _ _ => ch_cont _).div_const _

theorem kernel_bound (a : ℤ) (m : ℕ) (t : Torus) : ‖kernel a m t‖ ≤ 1 := by
  rw [kernel,norm_div,Complex.norm_natCast]
  rw [div_le_iff₀ (by positivity),one_mul]
  apply (norm_sum_le _ _).trans
  simp

theorem kernel_tendsto {t : Torus} (ht : t ≠ 0) (a : ℕ → ℤ) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) :
    Tendsto (fun i => kernel (a i) (m i) t) atTop (𝓝 0) := by
  have hm' : Tendsto (fun i => ((m i+1 : ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_iff.mpr (tendsto_atTop_mono (fun i => Nat.le_succ _) hm)
  refine squeeze_zero_norm (a := fun i => (2 / ‖ch 1 t - 1‖) * ((m i + 1:ℕ):ℝ)⁻¹) ?_ ?_
  · intro i
    unfold kernel
    simp_rw [ch_add,ch_nat,← mul_sum]
    rw [geom_sum_eq (ch_one_ne ht),norm_div,Complex.norm_natCast,norm_mul,ch_norm,
      one_mul,norm_div,div_eq_mul_inv]
    have hle := norm_sub_le (ch 1 t ^ (m i+1)) 1
    rw [norm_pow,ch_norm,one_pow,norm_one] at hle
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact div_le_div_of_nonneg_right (by linarith) (norm_nonneg _)
  · simpa only [Function.comp_apply,mul_zero] using
      (tendsto_inv_atTop_zero.comp hm').const_mul (2 / ‖ch 1 t - 1‖)

variable (μ : Measure Torus) [IsFiniteMeasure μ]

theorem ch_integrable (n : ℤ) : Integrable (ch n) μ :=
  (ch_cont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem kernel_integral (a : ℤ) (m : ℕ) (x : Torus) :
    (∫ y, kernel a m (x-y) ∂μ) =
      (∑ k ∈ range (m+1), ch (a+k) x * conj (fourier μ (a+k))) / (↑(m+1:ℕ):ℂ) := by
  simp only [kernel,div_eq_mul_inv,sub_eq_add_neg,ch_add',ch_neg',fourier]
  rw [integral_mul_const,integral_finsetSum]
  · simp_rw [integral_const_mul,integral_conj]
  · intro k _
    apply Integrable.const_mul
    exact (ch_cont _).star.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem kernel_squares (a : ℤ) (m : ℕ) :
    (∫ x, (∫ y, kernel a m (x-y) ∂μ) ∂μ) =
      ((↑((∑ k ∈ range (m+1), ‖fourier μ (a+k)‖ ^ 2) / (↑(m+1:ℕ):ℝ))):ℂ) := by
  simp_rw [kernel_integral,div_eq_mul_inv]
  rw [integral_mul_const,integral_finsetSum]
  · simp_rw [integral_mul_const]
    simp only [fourier,Complex.mul_conj,Complex.ofReal_mul, Complex.ofReal_inv,Complex.ofReal_natCast,
      Complex.ofReal_sum, Complex.sq_norm]
  · intro k _
    exact (ch_integrable μ _).mul_const _

theorem integral_kernel_cont (a : ℤ) (m : ℕ) :
    Continuous (fun x => ∫ y, kernel a m (x-y) ∂μ) := by
  simp_rw [kernel_integral]
  exact (continuous_finsetSum _ (fun _ _ => (ch_cont _).mul continuous_const)).div_const _

theorem kernel_inner_limit (hμ : ∀ x, μ {x} = 0) (x : Torus)
    (a : ℕ → ℤ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun i => ∫ y, kernel (a i) (m i) (x-y) ∂μ) atTop (𝓝 0) := by
  have hne : ∀ᵐ y ∂μ, y ≠ x := by
    rw [ae_iff]; simp only [not_not]; exact hμ x
  have he := tendsto_integral_of_dominated_convergence
    (μ := μ) (F := fun i y => kernel (a i) (m i) (x-y)) (f := fun _ => 0) (fun _ => 1)
    (fun i => ((kernel_cont _ _).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (integrable_const _) (fun i => ae_of_all _ fun y => kernel_bound _ _ _)
    (hne.mono fun _ h => kernel_tendsto (sub_ne_zero.mpr (Ne.symm h)) a hm)
  simpa using he

theorem wiener (hμ : ∀ x, μ {x} = 0)
    (a : ℕ → ℤ) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun i => (∑ k ∈ range (m i+1), ‖fourier μ (a i+k)‖ ^ 2) /
      (↑(m i+1:ℕ):ℝ)) atTop (𝓝 0) := by
  have he := tendsto_integral_of_dominated_convergence
    (μ := μ) (F := fun i x => ∫ y, kernel (a i) (m i) (x-y) ∂μ)
    (f := fun _ => 0) (fun _ => 1 * μ.real Set.univ)
    (fun i => (integral_kernel_cont μ _ _).aestronglyMeasurable)
    (integrable_const _)
    (fun _ => ae_of_all _ fun _ =>
      norm_integral_le_of_norm_le_const (ae_of_all _ fun _ => kernel_bound _ _ _))
    (ae_of_all _ fun x => kernel_inner_limit μ hμ x a hm)
  simp_rw [kernel_squares,integral_zero] at he
  simpa only [Function.comp_def,Complex.ofReal_re,Complex.zero_re] using
    (Complex.continuous_re.tendsto _).comp he

end Katznelson
end
end

/-! ## Katznelson.Atoms -/

/-! The atomic part of a finite measure cannot have small Fourier
coefficients everywhere in every Bohr neighborhood. -/
section
noncomputable section
namespace Katznelson
open MeasureTheory Filter Topology

variable (μ : Measure Torus) [IsFiniteMeasure μ]

def atoms : Set Torus := {x | 0 < μ {x}}

theorem count_atoms : (atoms μ).Countable :=
  Measure.countable_meas_level_set_pos (μ := μ) measurable_id

omit [IsFiniteMeasure μ] in
theorem diffuse (x : Torus) : μ.restrict (atoms μ)ᶜ {x} = 0 := by
  by_cases h : x ∈ atoms μ
  · rw [Measure.restrict_apply (measurableSet_singleton _)]
    simp [h]
  exact le_antisymm ((Measure.restrict_le_self) _ |>.trans (not_lt.mp h)) bot_le

theorem atomic_lower (h : 0 < μ {0}) :
    ∃ c : ℝ, 0 < c ∧ ∃ B : Box,
      ∀ n ∈ B.region, c ≤ ‖fourier (μ.restrict (atoms μ)) n‖ := by
  classical
  have h0 : (0:Torus) ∈ atoms μ := h
  have hp : 0 < (μ.restrict (atoms μ)).real Set.univ := by
    rw [measureReal_def,Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact ENNReal.toReal_pos (ne_of_gt (h.trans_le
      (measure_mono (Set.singleton_subset_iff.mpr h0)))) (measure_ne_top _ _)
  let ν := μ.restrict (atoms μ)
  refine ⟨ν.real Set.univ / 2, half_pos hp, ?_⟩
  by_contra! hc
  obtain ⟨α,hα⟩ := (count_atoms μ).exists_eq_range ⟨0,h0⟩
  choose s hs ht using fun n => hc (shrink α n)
  have he := tendsto_integral_of_dominated_convergence (μ := ν)
    (F := fun i t => ch (s i) t) (f := fun _ => 1) (fun _ => 1)
    (fun _ => (ch_cont _).aestronglyMeasurable) (integrable_const _)
    (fun _ => ae_of_all _ fun _ => (ch_norm _ _).le)
    ((ae_restrict_mem (μ := μ) (count_atoms μ).measurableSet).mono fun t hmem => by
      rw [hα] at hmem
      obtain ⟨i,rfl⟩ := hmem
      exact shrink_limit hs i)
  have hu := le_of_tendsto he.norm (Eventually.of_forall fun i => (ht i).le)
  rw [integral_const,norm_smul,norm_one,mul_one,Real.norm_of_nonneg measureReal_nonneg] at hu
  exact (not_le.mpr (half_lt_self hp)) hu

end Katznelson
end
end

/-! ## Katznelson.ZeroDensity -/

/-! Exceptional frequencies of a continuous measure. -/
section
noncomputable section
namespace Katznelson
open MeasureTheory Filter Topology Finset

theorem zero_density (μ : Measure Torus) [IsFiniteMeasure μ]
    (hμ : ∀ x, μ {x} = 0) {c : ℝ} (hc : 0 < c)
    {D : Set ℤ} (hD : ∀ n ∈ D, c ≤ ‖fourier μ n‖) : ¬ Positive D := by
  classical
  rintro ⟨δ,hδ,h⟩
  choose m hm a ha using h
  have ht : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have hu : δ * c^2 ≤ 0 := by
    apply ge_of_tendsto (wiener μ hμ a ht)
    refine Eventually.of_forall fun i => ?_
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = δ * ((m i:ℝ)+1) * c^2 := by push_cast; ring
      _ ≤ ((offsets D (a i) (m i)).card:ℝ) * c^2 :=
        mul_le_mul_of_nonneg_right (ha i) (sq_nonneg c)
      _ = ∑ _ ∈ offsets D (a i) (m i), c^2 := by simp
      _ ≤ ∑ k ∈ offsets D (a i) (m i), ‖fourier μ (a i + k)‖ ^ 2 := by
        refine sum_le_sum fun k hk => ?_
        exact pow_le_pow_left₀ hc.le (hD _ (mem_offsets.mp hk).2) 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  exact (not_le.mpr (by positivity)) hu

end Katznelson
end
end

/-! ## Katznelson.Folner -/

/-! Følner's difference-set theorem, by finite Fourier transforms
and compactness followed by the preceding two estimates. -/
section
noncomputable section
namespace Katznelson
open MeasureTheory

/-- Proposition 3.1. No correspondence or spectral theorem as an axiom. -/
theorem folner {A : Set ℤ} (hA : Positive A) :
    ∃ B : Box, ¬ Positive (B.region \ Diff A) := by
  obtain ⟨ν,hν,hv⟩ := hA.spectral
  let μ := (ν : Measure Torus)
  obtain ⟨c,hc,B,hB⟩ := atomic_lower μ hν
  refine ⟨B,zero_density _ (diffuse μ) hc ?_⟩
  rintro n ⟨hn,hn'⟩
  have hdecomp : fourier (μ.restrict (atoms μ)) n + fourier (μ.restrict (atoms μ)ᶜ) n = 0 :=
    (integral_add_compl (count_atoms μ).measurableSet (ch_integrable μ n)).trans (hv _ hn')
  rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hdecomp),norm_neg]
  exact hB n hn

end Katznelson
end
end

/-! ## Katznelson.Exception -/

/-! Bohr-recurrent exceptional sets of zero upper Banach density. -/
section
noncomputable section
namespace Katznelson

theorem Positive.mono {D E : Set ℤ} (h : Positive D) (hsub : D ⊆ E) : Positive E := by
  obtain ⟨δ,hδ,h⟩ := h
  refine ⟨δ,hδ,fun N => ?_⟩
  obtain ⟨m,hm,a,ha⟩ := h N
  refine ⟨m,hm,a,ha.trans (Nat.cast_le.mpr (Finset.card_le_card ?_))⟩
  intro i hi
  exact mem_offsets.mpr ⟨(mem_offsets.mp hi).1,hsub (mem_offsets.mp hi).2⟩

def ExceptionalWord : Prop :=
  ∃ y : Bits, UniformWord y ∧ GapFour (Ones y) ∧
    (∀ B : Box, ¬ B.region ⊆ Diff (Ones y)) ∧
    (∀ B : Box, Bohr (positivePart (B.region \ Diff (Ones y)))) ∧
    ∃ B : Box, ¬ Positive (B.region \ Diff (Ones y)) ∧
      ¬ Positive (Int.ofNat '' positivePart (B.region \ Diff (Ones y)))

/-- Section 7: the binary witness in Theorem A suffices. -/
theorem exceptional_of_four (h : FourTranslates) : ExceptionalWord := by
  obtain ⟨R,Y,_,_,hR,_,h4,hav⟩ := h
  obtain ⟨y⟩ := Y.ne.to_subtype
  have hg := Y.gap y h4
  have hb (B : Box) := hR.inside B (fun _ hn hp => Y.avoid_diff y hav hn hp)
  refine ⟨y.val,Y.uniform_word y,hg,fun B hs => ?_,hb,?_⟩
  · obtain ⟨n,⟨_,hn,hd⟩,_⟩ := (hb B).exists_pos
    exact hd (hs hn)
  obtain ⟨B,hB⟩ := folner hg.positive
  refine ⟨B,hB,fun hp => hB (hp.mono ?_)⟩
  rintro _ ⟨n,hn,rfl⟩
  exact hn.2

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

/-! ## Katznelson.Haar -/

/-! Lemma 5.2. A coupling with one discrete marginal is given by
the measures of its individual slices. The masses below are joint
masses, not conditional probabilities. -/
section
noncomputable section
namespace Katznelson.Spacer
open MeasureTheory Finset
open scoped ENNReal

instance : MeasurableSpace Spin := borel Spin
instance : BorelSpace Spin := ⟨rfl⟩

def whole : TopologicalSpace.PositiveCompacts Spin :=
  ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

def law : Measure Spin := Measure.haarMeasure whole

instance : IsProbabilityMeasure law := ⟨Measure.haarMeasure_self (K₀ := whole)⟩
instance : law.IsMulLeftInvariant := by unfold law; infer_instance

variable {m : ℕ}

def Coupled (μ : Measure Spin) (f : Fin m → Spin) (δ α : ℝ) : Prop :=
  ∃ K : Fin m → Measure Spin, (∀ l, IsFiniteMeasure (K l)) ∧
    (∀ l, (K l).real Set.univ = 1/(m:ℝ)) ∧
    (∑ l, K l) = μ ∧ (∑ l, (K l).real {y | δ ≤ dist (f l) y}) < α

def Good (r : Torus → Spin) (m : ℕ) (δ α : ℝ) :=
  Continuous r ∧ (∀ t u : Torus, ‖u‖ ≤ 1/(m:ℝ) → dist (r (t+u)) (r t) < δ) ∧
  ∀ t : Torus, Coupled law (fun l : Fin m => r (t + l.val • root m)) δ α

end Katznelson.Spacer
end
end

/-! ## Katznelson.GridSpan -/

/-! Lower bound on the number of points of a shifted grid in an
arc. Use a lift to the real line; count with no generic-position
restriction on the shift. -/
section
noncomputable section
namespace Katznelson.Spacer
open MeasureTheory Finset
open scoped ENNReal

variable {m : ℕ}

def arc (a b : ℝ) : Set Torus := (fun x : ℝ => (x:Torus)) '' Set.Icc a b

theorem closed_arc (a b : ℝ) : IsClosed (arc a b) :=
  (isCompact_Icc.image (show Continuous (fun x : ℝ => (x:Torus)) by
    exact continuous_quotient_mk')).isClosed

def residue (m : ℕ) [NeZero m] (q : ℤ) : Fin m := ⟨(q:ZMod m).val,ZMod.val_lt _⟩

theorem residue_eq [NeZero m] (q : ℤ) : (residue m q).val • root m = ((q/(m:ℝ):ℝ):Torus) := by
  have hu : ((q:ℤ):ZMod m) = (((residue m q).val:ℤ):ZMod m) := by
    rw [Int.cast_natCast]
    exact (ZMod.natCast_zmod_val _).symm
  obtain ⟨j,hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hu
  rw [← natCast_zsmul,sub_eq_iff_eq_add.mp hj,add_smul,mul_comm (m:ℤ),mul_smul,
    natCast_zsmul,root_order (NeZero.pos _),smul_zero,zero_add,root,
    ← AddCircle.coe_zsmul,zsmul_eq_mul,mul_one_div]

theorem lift (t : Torus) : ∃ x : ℝ, (x:Torus) = t := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1:ℝ)) t
  exact ⟨x,rfl⟩

theorem res_inj [NeZero m] {u v : ℕ} (q : ℤ) (hu : u < m) (hv : v < m)
    (he : residue m (q+u) = residue m (q+v)) : u = v := by
  have h : ((q+u:ℤ):ZMod m) = ((q+v:ℤ):ZMod m) :=
    ZMod.val_injective m (congrArg Fin.val he)
  push_cast at h
  have hx := congrArg ZMod.val (add_left_cancel h)
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hv] using hx


open Classical
def landing (m : ℕ) (t : Torus) (B : Set Torus) :=
  (univ : Finset (Fin m)).filter fun l => t + l.val • root m ∈ B

theorem many (hm : 0 < m) (t : Torus) {a b w : ℝ}
    (hw : 0 ≤ w) (hw' : w < 1) (hg : a + w + 1/(m:ℝ) ≤ b) :
    (m:ℝ)*w < (landing m t (arc a b)).card := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨x,rfl⟩ := lift t
  have hm' : (0:ℝ) < m := by positivity
  let p := ⌊(m:ℝ)*w⌋₊
  let q := ⌈(a-x)*m⌉
  have hp : p < m :=
    (Nat.floor_lt (by positivity : (0:ℝ) ≤ m*w)).mpr (mul_lt_of_lt_one_right hm' hw')
  have hl : (a-x)*m ≤ (q:ℝ) := Int.le_ceil _
  have hu : (q:ℝ) < (a-x)*m + 1 := Int.ceil_lt_add_one _
  have hi : p+1 ≤ (landing m (x:Torus) (arc a b)).card := by
    rw [← card_range (p+1)]
    apply card_le_card_of_injOn (fun j : ℕ => residue m (q+j))
    · intro j hj
      have hj' : j ≤ p := Nat.le_of_lt_succ (mem_range.mp hj)
      have ht := (Nat.cast_le.mpr hj' : (j:ℝ) ≤ p).trans
        (Nat.floor_le (by positivity : 0 ≤ (m:ℝ)*w))
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [residue_eq,← AddCircle.coe_add]
      refine Set.mem_image_of_mem _ ⟨?_,?_⟩
      · rw [← sub_le_iff_le_add',le_div_iff₀ hm',Int.cast_add,Int.cast_natCast]
        linarith
      apply le_trans _ hg
      rw [← le_sub_iff_add_le',div_le_iff₀ hm',Int.cast_add,Int.cast_natCast]
      have := div_mul_cancel₀ (1:ℝ) hm'.ne'
      linarith
    intro u hu v hv he
    exact res_inj q ((Nat.le_of_lt_succ (mem_range.mp hu)).trans_lt hp)
      ((Nat.le_of_lt_succ (mem_range.mp hv)).trans_lt hp) he
  exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hi)

end Katznelson.Spacer
end
end

/-! ## Katznelson.Cells -/

/-! Partition the sphere into finitely many measurable cells. -/
section
noncomputable section
namespace Katznelson.Spacer
open MeasureTheory Finset
open scoped ENNReal

structure Cells (δ : ℝ) (k : ℕ) where
  point : Fin k → Spin
  part : Fin k → Set Spin
  meas : ∀ i, MeasurableSet (part i)
  disj : Pairwise (Function.onFun Disjoint part)
  cover : ⋃ i, part i = Set.univ
  close : ∀ i, ∀ x ∈ part i, dist (point i) x < δ

variable {δ : ℝ} {k : ℕ}

theorem cells (hδ : 0 < δ) : ∃ k, Nonempty (Cells δ k) := by
  classical
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun y : Spin => Metric.ball y δ)
    (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self hδ⟩)
  let e := Fintype.equivFin t
  let u (i : Fin (Fintype.card t)) := (e.symm i).val
  let B (i : Fin (Fintype.card t)) := Metric.ball (u i) δ
  refine ⟨_,⟨u,disjointed B,?_,disjoint_disjointed B,?_,?_⟩⟩
  · intro i
    rw [disjointed_apply]
    exact Metric.isOpen_ball.measurableSet.diff (by
      rw [Finset.sup_eq_iSup]
      exact MeasurableSet.iUnion (fun _ => MeasurableSet.iUnion
        (fun _ => Metric.isOpen_ball.measurableSet)))
  · rw [iUnion_disjointed]
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨y,hy,he⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact Set.mem_iUnion.mpr ⟨e ⟨y,hy⟩,by simpa [B,u] using he⟩
  intro i x hx
  rw [dist_comm]
  exact disjointed_le B i hx

theorem massSum {ι : Type} [Fintype ι] (a : ι → Measure Spin)
    [∀ i, IsFiniteMeasure (a i)] (E : Set Spin) :
    (∑ i, a i).real E = ∑ i, (a i).real E := by
  rw [measureReal_def,Measure.finsetSum_apply,ENNReal.toReal_sum (by intros; finiteness)]
  rfl

namespace Cells
variable (C : Cells δ k)
def partLaw (i : Fin k) := law.restrict (C.part i)
instance (i : Fin k) : IsFiniteMeasure (C.partLaw i) := by unfold partLaw; infer_instance

theorem total (E : Set Spin) : ∑ i, (C.partLaw i).real E = law.real E := by
  rw [← massSum,← Measure.sum_fintype]
  unfold partLaw
  rw [← Measure.restrict_iUnion C.disj C.meas,C.cover,Measure.restrict_univ]

end Cells

end Katznelson.Spacer
end
end

/-! ## Katznelson.AdmitMass -/

/-! Allocate a proportion γ of each cell uniformly across the grid
points reserved for that cell. No division by a zero cell mass. -/
section
noncomputable section
namespace Katznelson.Spacer
open MeasureTheory Finset
open scoped ENNReal
namespace Cells
variable {δ α γ : ℝ} {k m : ℕ} (C : Cells δ k)

def weight (i : Fin k) := (C.partLaw i).real Set.univ

theorem weights : ∑ i, C.weight i = 1 := (C.total Set.univ).trans probReal_univ

structure Slots (γ : ℝ) (f : Fin m → Spin) where
  pos : 0 < m
  kept : 0 < γ
  block : Fin k → Finset (Fin m)
  poss : ∀ i, 0 < (block i).card
  sep : Pairwise (Function.onFun Disjoint block)
  large : ∀ i, (m:ℝ)*γ*C.weight i ≤ (block i).card
  join : ∀ i, ∀ l ∈ block i, f l = C.point i

namespace Slots
variable {C} {f : Fin m → Spin} (S : C.Slots γ f)

def coeff (l : Fin m) (i : Fin k) : ℝ :=
  if l ∈ S.block i then γ / (S.block i).card else 0

theorem coeff_nonneg (l : Fin m) (i : Fin k) : 0 ≤ S.coeff l i := by
  have := S.kept
  unfold coeff
  split <;> positivity

theorem summed (i : Fin k) : ∑ l, S.coeff l i = γ := by
  have := S.poss i
  simp only [coeff,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  exact mul_div_cancel₀ _ (by positivity)

theorem capacity (l : Fin m) : ∑ i, S.coeff l i * C.weight i ≤ 1/(m:ℝ) := by
  have hm : (0:ℝ) < m := by exact_mod_cast S.pos
  by_cases h : ∃ i, l ∈ S.block i
  case neg =>
    push Not at h
    simp only [coeff,ite_eq_right (h _),zero_mul,sum_const_zero]
    positivity
  obtain ⟨i,hi⟩ := h
  rw [sum_eq_single i]
  · have hi' := S.poss i
    rw [coeff,ite_eq_left hi,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) hm,
      one_mul,mul_comm _ (m:ℝ),← mul_assoc]
    exact S.large i
  · intro j _ hji
    have hn : l ∉ S.block j := fun hj => disjoint_left.mp (S.sep hji) hj hi
    simp [coeff,hn]
  simp

end Slots

end Cells

end Katznelson.Spacer
end
end

/-! ## Katznelson.Slices -/

/-! Complete the joint distribution by adding independent Haar
mass on the unused part of each row. -/
section
noncomputable section
namespace Katznelson.Spacer
open MeasureTheory Finset
open scoped ENNReal
namespace Cells.Slots
variable {δ α γ : ℝ} {k m : ℕ} {C : Cells δ k} {f : Fin m → Spin} (S : C.Slots γ f)

def extra (l : Fin m) : ℝ := 1/(m:ℝ) - ∑ i, S.coeff l i * C.weight i

theorem extra_nonneg (l : Fin m) : 0 ≤ S.extra l := sub_nonneg.mpr (S.capacity l)

theorem extra_sum : ∑ l, S.extra l = 1-γ := by
  have hm := S.pos
  simp only [extra,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mul_one_div,div_self (by positivity),sum_comm]
  simp_rw [← sum_mul,S.summed]
  rw [← mul_sum,C.weights,mul_one]

def slice (l : Fin m) : Measure Spin :=
  (∑ i, Real.toNNReal (S.coeff l i) • C.partLaw i) + Real.toNNReal (S.extra l) • law

instance finite (l : Fin m) : IsFiniteMeasure (S.slice l) := by
  unfold slice
  infer_instance

theorem mass (l : Fin m) (E : Set Spin) :
    (S.slice l).real E = (∑ i, S.coeff l i * (C.partLaw i).real E) +
      S.extra l * law.real E := by
  rw [slice,measureReal_add_apply,massSum]
  simp only [measureReal_def,Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.coe_toReal,Real.coe_toNNReal _ (S.extra_nonneg l),
    Real.coe_toNNReal _ (S.coeff_nonneg l _)]

theorem marginal : ∑ l, S.slice l = law := by
  apply Measure.ext
  intro E _
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  change (∑ l, S.slice l).real E = law.real E
  rw [massSum]
  simp_rw [S.mass]
  rw [sum_add_distrib,← sum_mul,S.extra_sum,sum_comm]
  simp_rw [← sum_mul,S.summed]
  rw [← mul_sum,C.total]
  ring

theorem bad (l : Fin m) :
    (S.slice l).real {y | δ ≤ dist (f l) y} ≤ S.extra l := by
  let E := {y | δ ≤ dist (f l) y}
  have hm : MeasurableSet E :=
    (isClosed_le continuous_const (continuous_const.dist continuous_id)).measurableSet
  rw [S.mass,sum_eq_zero,zero_add]
  · exact mul_le_of_le_one_right (S.extra_nonneg l) measureReal_le_one
  intro i _
  by_cases hl : l ∈ S.block i
  case neg => simp [coeff,hl]
  have he : E ∩ C.part i = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro y ⟨hy,hi⟩
    exact (C.close i y hi).not_ge (by rw [← S.join i l hl]; exact hy)
  unfold partLaw
  rw [measureReal_restrict_apply hm,he,measureReal_empty,mul_zero]

include S in
theorem coupled (hγ : 1-γ < α) : Coupled law f δ α := by
  refine ⟨S.slice,S.finite,fun l => ?_,S.marginal,?_⟩
  · rw [S.mass,probReal_univ,mul_one,extra]
    unfold weight
    ring
  exact lt_of_le_of_lt (sum_le_sum (fun l _ => S.bad l)) (by rw [S.extra_sum]; exact hγ)

end Cells.Slots

end Katznelson.Spacer
end
end

/-! ## Katznelson.VisitsCircle -/

/-! Interpolate any finite list of prescribed values on pairwise
disjoint compact portions of the circle. -/
section
noncomputable section
namespace Katznelson.Spacer
open MeasureTheory Finset
open scoped ENNReal

open scoped Quaternion
theorem spin_path (u : Spin) : Nonempty (Path (1:Spin) u) := by
  have hr : 1 < Module.rank ℝ ℍ := by
    rw [← Module.finrank_eq_rank,Quaternion.finrank_eq_four]
    norm_num
  let : PathConnectedSpace Spin := isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere hr 0 zero_le_one)
  exact ⟨PathConnectedSpace.somePath _ _⟩

variable {k : ℕ} (B : Fin k → Set Torus) (hB : ∀ i, IsClosed (B i))
  (hd : Pairwise (Function.onFun Disjoint B)) (v : Fin k → Spin)

include hB hd in
theorem piece (i : Fin k) : ∃ f : Torus → Spin, Continuous f ∧
    ∀ j, ∀ x ∈ B j, f x = if j = i then v i else 1 := by
  let A := ⋃ j : {j // j ≠ i}, B j.val
  have hA : IsClosed A := isClosed_iUnion_of_finite fun j => hB _
  have he : Disjoint A (B i) := by
    rw [Set.disjoint_left]
    intro x hx hi
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    exact Set.disjoint_left.mp (hd j.property) hj hi
  obtain ⟨φ,h₀,h₁,hu⟩ := exists_continuous_zero_one_of_isClosed hA (hB i) he
  obtain ⟨p⟩ := spin_path (v i)
  refine ⟨fun x => p ⟨φ x,hu x⟩,p.continuous.comp (φ.continuous.subtype_mk _),?_⟩
  intro j x hx
  change p ⟨φ x,hu x⟩ = _
  by_cases hj : j = i
  · subst j
    rw [ite_eq_left rfl,show (⟨φ x,hu x⟩ : unitInterval) = 1 from Subtype.ext (h₁ hx),p.target]
  have hx' : x ∈ A := Set.mem_iUnion.mpr ⟨⟨j,hj⟩,hx⟩
  rw [ite_eq_right hj,show (⟨φ x,hu x⟩ : unitInterval) = 0 from Subtype.ext (h₀ hx'),p.source]

include hB hd in
theorem interpolate : ∃ r : Torus → Spin, Continuous r ∧ ∀ i, ∀ x ∈ B i, r x = v i := by
  choose f hc hf using piece B hB hd v
  have aux (u : Finset (Fin k)) :
      ∃ r : Torus → Spin, Continuous r ∧
        ∀ i, ∀ x ∈ B i, r x = if i ∈ u then v i else 1 := by
    induction u using Finset.induction_on with
    | empty => exact ⟨fun _ => 1,continuous_const,by simp⟩
    | @insert i u hi ih =>
      obtain ⟨r,hr,he⟩ := ih
      refine ⟨fun x => f i x * r x,(hc i).mul hr,fun j x hx => ?_⟩
      change f i x * r x = _
      rw [hf i j x hx,he j x hx]
      by_cases h : j = i
      · subst j; simp [hi]
      simp [h]
  simpa using aux univ

end Katznelson.Spacer
end
end

/-! ## Katznelson.Layout -/

/-! Leave gaps between the dwell arcs for interpolation. Each dwell
is slightly longer than its requested share of grid points. -/
section
noncomputable section
namespace Katznelson.Spacer
open MeasureTheory Finset
open scoped ENNReal

variable {k : ℕ}

theorem lay_out (a : Fin k → ℝ) (h : ∀ i, 0 < a i) (hs : ∑ i, a i ≤ 1) :
    ∃ p : Fin k → ℝ, (∀ i, 0 ≤ p i) ∧ (∀ i, p i + a i ≤ 1) ∧
      ∀ i j, i < j → p i + a i ≤ p j := by
  let p (i : Fin k) := ∑ t ∈ Iio i, a t
  have he (i : Fin k) : p i + a i = ∑ t ∈ insert i (Iio i), a t := by
    rw [sum_insert (by simp),add_comm]
  refine ⟨p,fun i => sum_nonneg (fun j _ => (h j).le),fun i => ?_,fun i j hij => ?_⟩
  · rw [he]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => (h j).le)).trans hs
  rw [he]
  apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => (h j).le)
  intro u hu
  rcases mem_insert.mp hu with rfl|hu
  · exact mem_Iio.mpr hij
  exact mem_Iio.mpr ((mem_Iio.mp hu).trans hij)

theorem disjoint_arcs (p q : Fin k → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, q i < 1)
    (hsep : ∀ i j, i < j → q i < p j) :
    Pairwise (Function.onFun Disjoint (fun i => arc (p i) (q i))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have ht {l : Fin k} {u : ℝ} (h : u ∈ Set.Icc (p l) (q l)) : u ∈ Set.Ico 0 (0+(1:ℝ)) :=
    ⟨(hp _).trans h.1,by simpa using h.2.trans_lt (hq _)⟩
  have hyx := (AddCircle.coe_eq_coe_iff_of_mem_Ico (ht hy) (ht hx)).mp he
  subst y
  rcases lt_or_gt_of_ne hij with h|h
  · exact (hsep _ _ h).not_ge (hy.1.trans hx.2)
  exact (hsep _ _ h).not_ge (hx.1.trans hy.2)

theorem dwell {δ γ : ℝ} (C : Cells δ k) (hγ : 0 < γ) (h₁ : γ < 1) :
    ∃ (ε : ℝ) (p : Fin k → ℝ), 0 < ε ∧
      Pairwise (Function.onFun Disjoint
        (fun i => arc (p i) (p i + γ*C.weight i + ε))) := by
  let ε := (1-γ)/(2*(k+1:ℝ))
  have he : 0 < ε := div_pos (by linarith) (by positivity)
  let a (i : Fin k) := γ*C.weight i + 2*ε
  have ha (i : Fin k) : 0 < a i :=
    add_pos_of_nonneg_of_pos (mul_nonneg hγ.le measureReal_nonneg) (by positivity)
  have hs : ∑ i, a i ≤ 1 := by
    simp only [a,sum_add_distrib,← mul_sum,C.weights,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    have heq : ε * (2*(k+1:ℝ)) = 1-γ := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨p,hp,hq,hsep⟩ := lay_out a ha hs
  refine ⟨ε,p,he,disjoint_arcs _ _ hp (fun i => ?_) (fun i j h => ?_)⟩
  · specialize hq i
    unfold a at hq
    linarith
  specialize hsep i j h
  unfold a at hsep
  linarith

end Katznelson.Spacer
end
end

/-! ## Katznelson.Spacer -/

/-! The spacer lemma, including uniformity in the initial phase. -/
section
noncomputable section
namespace Katznelson.Spacer
open MeasureTheory Finset
open scoped ENNReal

theorem spacer {δ α : ℝ} (hd : 0 < δ) (ha : 0 < α) :
    ∃ (m : ℕ) (r : Torus → Spin), 2 ≤ m ∧ Good r m δ α := by
  classical
  obtain ⟨k,⟨C⟩⟩ := cells hd
  obtain ⟨γ,hγ,hγ'⟩ := exists_between (show max 0 (1-α) < 1 by
    rw [max_lt_iff]; constructor <;> linarith)
  obtain ⟨hγ,hga⟩ := max_lt_iff.mp hγ
  obtain ⟨ε,p,hε,hsep⟩ := dwell C hγ hγ'
  let B (i : Fin k) := arc (p i) (p i + γ*C.weight i + ε)
  obtain ⟨r,hr,he⟩ := interpolate B (fun _ => closed_arc _ _) hsep C.point
  obtain ⟨ρ,hρ,hc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hr) δ hd
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1 (1/min ε ρ))
  obtain ⟨hm,hm'⟩ := max_lt_iff.mp hm
  have hm₂ : 2 ≤ m := by exact_mod_cast hm
  have hs : 1/(m:ℝ) < min ε ρ := (div_lt_iff₀ (by positivity)).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ (by positivity)).mp hm')
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs
  refine ⟨m,r,hm₂,hr,fun t u hu => hc ?_,fun t => ?_⟩
  · rw [dist_eq_norm,add_sub_cancel_left]
    exact hu.trans_lt h₂
  have hg (i : Fin k) : (m:ℝ)*(γ*C.weight i) < (landing m t (B i)).card := by
    have hw : C.weight i ≤ 1 :=
      (single_le_sum (f := C.weight) (fun _ _ => measureReal_nonneg)
        (mem_univ i)).trans C.weights.le
    exact many (by omega) t (mul_nonneg hγ.le measureReal_nonneg)
      ((mul_le_of_le_one_right hγ.le hw).trans_lt hγ')
      (add_le_add_right h₁.le _)
  have hp (i : Fin k) : 0 < (landing m t (B i)).card := by
    have h : (0:ℝ) ≤ m*(γ*C.weight i) :=
      mul_nonneg (by positivity) (mul_nonneg hγ.le measureReal_nonneg)
    exact_mod_cast (h.trans_lt (hg i))
  let S : C.Slots γ (fun l : Fin m => r (t+l.val • root m)) :=
    ⟨by omega,hγ,fun i => landing m t (B i),hp,
      fun i j h => disjoint_left.mpr (fun _ hi hj => Set.disjoint_left.mp (hsep h)
        (mem_filter.mp hi).2 (mem_filter.mp hj).2),
      fun i => by rw [mul_assoc]; exact (hg i).le,
      fun i l hl => he i _ (mem_filter.mp hl).2⟩
  exact S.coupled (by linarith)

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

structure Wave (T b d : ℕ) (δ η : ℝ) where
  N : ℕ
  pos : 0 < N
  divides : T ∣ N
  S : Set ℤ
  legal : ∀ a ∈ S, a ≠ 0 ∧ (T:ℤ) ∣ a ∧ |(a:ℝ)| < N
  tests : UniformTest d η S
  z : ℤ → Spin
  per : Function.Periodic z N
  slow : ∀ x t : ℤ, |(t:ℝ)| ≤ T → dist (z (x+t)) (z x) < δ
  act : ∀ x : ℤ, ∀ a ∈ S, dist (z (x+a)) (rot (root b)*z x) < δ

theorem multiple_large (T : ℕ) (hT : 0 < T) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ D : ℕ, 0 < D ∧ T ∣ D ∧ (T:ℝ) ≤ ρ*D := by
  obtain ⟨j,hj⟩ := exists_nat_gt (1/ρ)
  have hp : 0 < j := by exact_mod_cast (show (0:ℝ) < j from lt_trans (by positivity) hj)
  refine ⟨T*j,by positivity,dvd_mul_right _ _,?_⟩
  rw [Nat.cast_mul,mul_left_comm]
  exact le_mul_of_one_le_right (by positivity)
    (by rw [mul_comm]; exact ((div_lt_iff₀ hρ).mp hj).le)

theorem wave {T b : ℕ} (hT : 0 < T) (hb : 2 ≤ b) (d : ℕ) {δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) : Nonempty (Wave T b d δ η) := by
  obtain ⟨A⟩ := blender Bool hb (half_pos hδ)
  let ρ := min (1/2) (η/2)
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨Q,hQ,E,f,h0,hp,hf⟩ := finite_rotations (d := d+1) A.order hρ A.pos
  let : NeZero Q := ⟨by omega⟩
  have ht := A.pos
  obtain ⟨D,hD,hd,hb'⟩ := multiple_large T hT
    (show 0 < min (1/8) (A.tol/8) by positivity)
  let S := (fun a : ℤ => (D:ℤ)*a) '' trials E ρ
  let z (x : ℤ) := weave A f (x/(D:ℝ))
  have hd' : (0:ℝ) < D := by positivity
  refine ⟨⟨D*Q,by positivity,dvd_trans hd (dvd_mul_right _ _),S,?_,?_,z,?_,?_,?_⟩⟩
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
    rw [Int.cast_add,add_div,add_sub_cancel_left,abs_div,abs_of_pos hd']
    exact (div_le_iff₀ hd').mpr (ht'.trans hb')
  rintro x _ ⟨a,ha,rfl⟩
  unfold z
  push_cast
  rw [add_div,mul_div_cancel_left₀ _ hd'.ne']
  exact (shifted_turn A _ a (fun i => hf _ ha.1 i)).trans_lt (half_lt_self hδ)

end Katznelson.Tower
end
end

/-! ## Katznelson.Tempo -/

/-! A second period, for the slowly changing right multiplier. -/
section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin

variable {m N : ℕ} {δ α : ℝ}

def phase (m N : ℕ) (x : ℤ) := x • root (m*N)

theorem phase_grid (hm : 0 < m) (hN : 0 < N) (x : ℤ) (l : ℕ) :
    phase m N (x+(l:ℤ)*N) = phase m N x + l • root m := by
  rw [phase,phase,add_smul,mul_smul,natCast_zsmul,natCast_zsmul,Sphere.root_link hm hN]

theorem phase_near (hm : 0 < m) (hN : 0 < N) {t : ℤ} (ht : |(t:ℝ)| ≤ N) :
    ‖phase m N t‖ ≤ 1/(m:ℝ) := by
  rw [phase,root,← AddCircle.coe_zsmul,zsmul_eq_mul,mul_one_div]
  apply (torus_bound _).trans
  rw [abs_div,Nat.cast_mul,abs_of_pos (by positivity : (0:ℝ) < m*N)]
  field_simp
  exact ht

structure Tempo (N : ℕ) (δ α : ℝ) where
  m : ℕ
  long : 2 ≤ m
  h : ℤ → Spin
  per : Function.Periodic h ((m*N:ℕ):ℤ)
  slow : ∀ x t : ℤ, |(t:ℝ)| ≤ N → dist (h (x+t)) (h x) < δ
  sample : ∀ x : ℤ, Spacer.Coupled Spacer.law
    (fun l : Fin m => h (x+(l.val:ℤ)*N)) δ α

theorem tempo (hN : 0 < N) (hδ : 0 < δ) (ha : 0 < α) : Nonempty (Tempo N δ α) := by
  obtain ⟨m,r,hm,_,hs,hc⟩ := Spacer.spacer hδ ha
  refine ⟨⟨m,hm,r ∘ phase m N,?_,?_,?_⟩⟩
  · intro x
    simp only [Function.comp_apply,phase,add_smul,natCast_zsmul,
      root_order (by positivity : 0 < m*N),add_zero]
  · intro x t ht
    simp only [Function.comp_apply,phase,add_smul]
    exact hs _ _ (phase_near (by omega) hN ht)
  intro x
  simp only [Function.comp_apply,phase_grid (by omega : 0 < m) hN]
  exact hc _

end Katznelson.Tower
end
end

/-! ## Katznelson.Hopf -/

/-! Hopf map with the left scalar convention. Its coordinates are
those of the imaginary quaternion q⁻¹ j q. -/
section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin

open scoped Quaternion

def proj (a b c d : ℝ) : Vec := ![2*(a*d+b*c),a^2+c^2-d^2-b^2,2*(c*d-a*b)]

def hopf (q : Spin) : Vec := proj q.val.re q.val.imI q.val.imJ q.val.imK

theorem hopf_unit (q : Spin) : UnitVec (hopf q) := by
  have he := Quaternion.normSq_eq_norm_mul_self q.val
  rw [Quaternion.normSq_def',Spin.norm,one_mul] at he
  unfold UnitVec hopf proj
  norm_num [Matrix.vecHead,Matrix.vecTail]
  conv_rhs => rw [← one_pow 2 (M := ℝ),← he]
  ring

theorem hopf_cont : Continuous hopf := by
  have ha := Quaternion.continuous_re.comp (continuous_subtype_val (p := (· ∈ Spin)))
  have hb := Quaternion.continuous_imI.comp (continuous_subtype_val (p := (· ∈ Spin)))
  have hc := Quaternion.continuous_imJ.comp (continuous_subtype_val (p := (· ∈ Spin)))
  have hd := Quaternion.continuous_imK.comp (continuous_subtype_val (p := (· ∈ Spin)))
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const.mul ((ha.mul hd).add (hb.mul hc))
  · exact (((ha.pow 2).add (hc.pow 2)).sub (hd.pow 2)).sub (hb.pow 2)
  exact continuous_const.mul ((hc.mul hd).sub (ha.mul hb))

theorem quarter : ch 1 (root 4) = Complex.I := by
  rw [ch,one_smul,root,AddCircle.toCircle_apply_mk,Circle.coe_exp]
  have he : 2 * Real.pi / (1:ℝ) * (1/(↑(4:ℕ):ℝ)) = Real.pi/2 := by norm_num; ring
  rw [he]
  simp

theorem hopf_turn (q : Spin) : hopf (rot (root 4)*q) = -hopf q := by
  unfold hopf
  rw [rot_join,quarter]
  funext i
  fin_cases i <;> simp [proj,joinQ,z,w] <;> ring

end Katznelson.Tower
end
end

/-! ## Katznelson.Tensor -/

/-! Fuse two independent phase inputs. Here smoothing has already
reduced the first slot to S³, so four complex coordinates suffice. -/
section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin

def tensor (u v : Spin) : UnitVector (Bool × Bool) :=
  ⟨fun i => pixel u i.1 * pixel v i.2,by
    rw [Fintype.sum_prod_type]
    simp only [norm_mul,mul_pow,← Finset.mul_sum]
    simp only [Fintype.sum_bool,pixel,↓reduceIte,Bool.false_eq_true]
    rw [add_comm (‖w v‖^2),Spin.unit,mul_one,mul_one,add_comm,Spin.unit]⟩

theorem pixel_cont (i : Bool) : Continuous (fun x : Spin => pixel x i) := by
  cases i
  · exact z_cont
  exact w_cont

theorem tensor_cont : Continuous (Function.uncurry tensor) :=
  (continuous_pi fun i : Bool × Bool => ((pixel_cont i.1).comp continuous_fst).mul
    ((pixel_cont i.2).comp continuous_snd)).subtype_mk _

theorem tensor_left (s : ℕ) (u v : Spin) :
    tensor (rot (root s)*u) v = UnitVector.turn (root s) (tensor u v) := by
  apply Subtype.ext
  funext i
  simp only [tensor,UnitVector.turn,← twist_one,pixel_rotate,mul_assoc]

theorem tensor_right (s : ℕ) (u v : Spin) :
    tensor u (rot (root s)*v) = UnitVector.turn (root s) (tensor u v) := by
  apply Subtype.ext
  funext i
  simp only [tensor,UnitVector.turn,← twist_one,pixel_rotate,mul_left_comm]

structure Fusion (b : ℕ) where
  s : ℕ
  order : 2 ≤ s
  P : Spin → Spin → Spin
  cont : Continuous (Function.uncurry P)
  left : ∀ u v, P (rot (root s)*u) v = rot (root b)*P u v
  right : ∀ u v, P u (rot (root s)*v) = rot (root b)*P u v

theorem fusion {b : ℕ} (hb : 2 ≤ b) : Nonempty (Fusion b) := by
  obtain ⟨s,hs,_,f,hf,he⟩ := finite_sphere (Bool × Bool) hb
  refine ⟨s,hs,fun u v => f (tensor u v),hf.comp tensor_cont,fun u v => ?_,fun u v => ?_⟩
  · rw [tensor_left]
    simpa using he 1 (tensor u v)
  rw [tensor_right]
  simpa using he 1 (tensor u v)

end Katznelson.Tower
end
end

/-! ## Katznelson.Frame -/

/-! A frame stores the finite prefix, as a function of base time
and an arbitrary terminal. The result is a whole column of states.
Only the rows through k will be used at depth k. -/
section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin

structure Frame where
  T : ℕ
  initial : 4 ≤ T
  b : ℕ
  order : 2 ≤ b
  F : ℕ → ℤ → Spin → Spin
  cont : ∀ a x, Continuous (F a x)
  per : ∀ a, Function.Periodic (F a) T
  rotates : ∀ x w, F 0 x (rot (root b)*w) = rot (root 4)*F 0 x w

namespace Frame
variable (A : Frame)

def start : Frame where
  T := 4
  initial := le_rfl
  b := 4
  order := by decide
  F := fun _ _ w => w
  cont := fun _ _ => continuous_id
  per := fun _ _ => rfl
  rotates := fun _ _ => rfl

theorem pos : 0 < A.T := (by decide : 0 < 4).trans_le A.initial

def res (x : ℤ) : Fin A.T :=
  ⟨(x%A.T).toNat,by
    have h := A.pos
    have := Int.emod_lt_of_pos x (by positivity : (0:ℤ) < A.T)
    omega⟩

def join (P : Fusion A.b) (q : Spin × Spin × Spin) := P.P q.1 q.2.1 * q.2.2

theorem join_cont (P : Fusion A.b) : Continuous (A.join P) :=
  (P.cont.comp (continuous_fst.prodMk continuous_snd.fst)).mul continuous_snd.snd

theorem by_res (a : ℕ) (x : ℤ) : A.F a (A.res x).val = A.F a x := by
  have hp := A.pos
  have h : (0:ℤ) ≤ x%A.T := Int.emod_nonneg _ (by positivity)
  change A.F a (((x%A.T).toNat:ℕ):ℤ) = _
  rw [Int.toNat_of_nonneg h,Int.emod_def,mul_comm]
  simpa [zsmul_eq_mul] using (A.per a).sub_zsmul_eq (x := x) (x / A.T)

theorem modulus (P : Fusion A.b) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v h h' w : Spin, dist u v < δ → dist h h' < δ →
      ∀ a ≤ k, ∀ t : ℤ, dist (A.F a t (P.P u w*h)) (A.F a t (P.P v w*h')) ≤ ε := by
  let g (q : Spin × Spin × Spin) (i : Fin (k+1) × Fin A.T) :=
    A.F i.1.val i.2.val (A.join P q)
  have hc : Continuous g := continuous_pi fun i => (A.cont _ _).comp (A.join_cont P)
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) ε he
  refine ⟨δ,hδ,fun u v z z' w hu hz a ha t => ?_⟩
  have hh : dist (u,w,z) (v,w,z') < δ := by
    simp [Prod.dist_eq,hu,hz]
  have ht := (dist_le_pi_dist (g (u,w,z)) (g (v,w,z')) (⟨a,by omega⟩,A.res t)).trans
    (h hh).le
  simpa only [g,A.by_res,join] using ht

end Frame

end Katznelson.Tower
end
end

/-! ## Katznelson.Expand -/

/-! Enlarge the prefix. The tolerance is chosen after all earlier
maps, but before the new period or its two input words. -/
section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin

theorem period_mul {Y : Type} {f : ℤ → Y} {x y : ℤ}
    (h : Function.Periodic f x) (hd : x ∣ y) : Function.Periodic f y := by
  obtain ⟨a,rfl⟩ := hd
  rw [mul_comm]
  simpa using h.int_mul a

structure Extension (k : ℕ) (ε : ℝ) (A : Frame) where
  P : Fusion A.b
  δ : ℝ
  pos : 0 < δ
  mod : ∀ u v h h' w : Spin, dist u v < δ → dist h h' < δ →
    ∀ a ≤ k, ∀ t : ℤ, dist (A.F a t (P.P u w*h)) (A.F a t (P.P v w*h')) ≤ ε
  V : Wave A.T P.s k δ ε
  H : Tempo V.N δ ε

namespace Extension
variable {k : ℕ} {ε : ℝ} {A : Frame} (E : Extension k ε A)

theorem exists_ext (A : Frame) (k : ℕ) (hε : 0 < ε) : Nonempty (Extension k ε A) := by
  obtain ⟨P⟩ := fusion A.order
  obtain ⟨δ,hδ,hm⟩ := A.modulus P k hε
  obtain ⟨V⟩ := wave A.pos P.order k hδ hε
  obtain ⟨H⟩ := tempo V.pos hδ hε
  exact ⟨P,δ,hδ,hm,V,H⟩

def more (x : ℤ) (w : Spin) := E.P.P (E.V.z x) w * E.H.h x

theorem divN : A.T ∣ E.H.m*E.V.N :=
  E.V.divides.trans (dvd_mul_left _ _)

theorem long : A.T ≤ E.V.N := Nat.le_of_dvd E.V.pos E.V.divides

theorem growth : A.T < E.H.m*E.V.N := by
  have := E.V.pos
  have := E.long
  nlinarith [E.H.long]

def next : Frame where
  T := E.H.m*E.V.N
  initial := A.initial.trans E.growth.le
  b := E.P.s
  order := E.P.order
  F a x w := if a ≤ k then A.F a x (E.more x w) else w
  cont a x := by
    by_cases h : a ≤ k
    · simp only [ite_eq_left h]
      exact (A.cont a x).comp
        ((E.P.cont.comp (continuous_const.prodMk continuous_id)).mul continuous_const)
    simp only [ite_eq_right h]
    exact continuous_id
  per a x := by
    have hv := period_mul E.V.per
      (show (E.V.N:ℤ) ∣ (↑(E.H.m*E.V.N):ℤ) by exact_mod_cast dvd_mul_left E.V.N E.H.m) x
    have ha := period_mul (A.per a)
      (show (A.T:ℤ) ∣ (↑(E.H.m*E.V.N):ℤ) by exact_mod_cast E.divN) x
    funext w
    simp only [more,hv,E.H.per x,ha]
  rotates x w := by
    simp only [Nat.zero_le,↓reduceIte,more,E.P.right,mul_assoc,A.rotates]

theorem step (x : ℤ) (w : Spin) {a : ℕ} (ha : a ≤ k) :
    E.next.F a x w = A.F a x (E.more x w) := by simp [next,ha]

end Extension

end Katznelson.Tower
end
end

/-! ## Katznelson.Advance -/

/-! Three estimates for extending a prefix: freezing the new input,
rotating on an assigned step, and sampling its right multiplier. -/
section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin

namespace Extension
variable {k : ℕ} {ε : ℝ} {A : Frame} (E : Extension k ε A)

theorem freeze {a : ℕ} (ha : a ≤ k) (x : ℤ) (w : Spin) {t : ℤ} (ht : |(t:ℝ)| ≤ A.T) :
    dist (E.next.F a (x+t) w) (A.F a (x+t) (E.more x w)) ≤ ε := by
  rw [E.step _ _ ha]
  exact E.mod _ _ _ _ _ (E.V.slow x t ht)
    (E.H.slow x t (ht.trans (Nat.cast_le.mpr E.long))) _ ha _

theorem rotate {t : ℤ} (ht : t ∈ E.V.S) (x : ℤ) (w : Spin) :
    dist (E.next.F 0 (x+t) w) (rot (root 4)*E.next.F 0 x w) ≤ ε := by
  obtain ⟨_,hd,hb⟩ := E.V.legal t ht
  have h := E.mod _ _ _ _ w (E.V.act x t ht) (E.H.slow x t hb.le) 0
    (Nat.zero_le _) x
  rw [E.step _ _ (Nat.zero_le _),E.step _ _ (Nat.zero_le _),period_mul (A.per 0) hd x]
  rw [E.P.left,mul_assoc,A.rotates] at h
  exact h

theorem grid (x : ℤ) (l : Fin E.H.m) (w : Spin) :
    E.more (x+(l.val:ℤ)*E.V.N) w =
      E.P.P (E.V.z x) w * E.H.h (x+(l.val:ℤ)*E.V.N) := by
  rw [more,period_mul E.V.per (dvd_mul_left _ _) x]

theorem replace_right {a : ℕ} (ha : a ≤ k) (x u : ℤ) (w h : Spin)
    (l : Fin E.H.m) (hd : dist (E.H.h (x+(l.val:ℤ)*E.V.N)) h < E.δ) :
    dist (A.F a u (E.more (x+(l.val:ℤ)*E.V.N) w))
      (A.F a u (E.P.P (E.V.z x) w * h)) ≤ ε := by
  rw [E.grid]
  exact E.mod _ _ _ _ _ (by rw [dist_self]; exact E.pos) hd _ ha _

end Extension

end Katznelson.Tower
end
end

/-! ## Katznelson.Chain -/

/-! A nested sequence of prefixes. Tolerances are differences of
a vanishing error reserve; no bound on long compositions is assumed. -/
section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin

open Filter Topology

structure Chain where
  err : ℕ → ℝ
  pos : ∀ k, 0 < err k
  dec : StrictAnti err
  small : Tendsto err atTop (𝓝 0)
  unit : ∀ u v : Spin, dist u v ≤ err 0 → Near (hopf u) (hopf v)
  A : ℕ → Frame
  base : A 0 = Frame.start
  E : ∀ k, Extension k (err k - err (k+1)) (A k)
  succ : ∀ k, A (k+1) = (E k).next

theorem chain : Nonempty Chain := by
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hopf_cont)
    (1/16) (by norm_num)
  let r (k : ℕ) := δ/2 * (1/2:ℝ)^k
  have hp (k : ℕ) : 0 < r k := by unfold r; positivity
  have hm : StrictAnti r := strictAnti_nat_of_succ_lt fun k => by
    have : r (k+1) = r k*(1/2) := by unfold r; rw [pow_succ,mul_assoc]
    rw [this]
    linarith [hp k]
  have hs : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (δ/2)
  let L (k : ℕ) (B : Frame) := Classical.choice
    (Extension.exists_ext B k (sub_pos.mpr (hm (Nat.lt_succ_self k))))
  let A : ℕ → Frame := Nat.rec Frame.start fun k B => (L k B).next
  refine ⟨r,hp,hm,hs,fun u v h j => ?_,A,rfl,fun k => L k (A k),fun _ => rfl⟩
  have hd' : r 0 < δ := by simp [r,hd]
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist _ _ _).trans (hu (h.trans_lt hd')).le

namespace Chain
variable (C : Chain)

def cost (k : ℕ) := C.err k - C.err (k+1)
theorem cost_pos (k : ℕ) : 0 < C.cost k := sub_pos.mpr (C.dec (Nat.lt_succ_self k))
theorem cost_le (k : ℕ) : C.cost k ≤ C.err k := sub_le_self _ (C.pos _).le
theorem grows : StrictMono (fun k => (C.A k).T) :=
  strictMono_nat_of_lt_succ fun k => by
    change (C.A k).T < (C.A (k+1)).T
    rw [C.succ k]
    exact (C.E k).growth

theorem nested {i j : ℕ} (h : i ≤ j) : (C.A i).T ∣ (C.A j).T := by
  induction j,h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih => rw [C.succ j]; exact ih.trans (C.E j).divN

end Chain

end Katznelson.Tower
end
end

/-! ## Katznelson.Chosen -/

/-! Only now forget the direction of each step. -/
section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin
namespace Chain
variable (C : Chain)

open Filter Topology

def chosen : Set ℕ := {r | ∃ k : ℕ, ∃ s ∈ (C.E k).V.S, s.natAbs = r}
theorem zero_out : 0 ∉ C.chosen := by
  rintro ⟨k,s,hs,h⟩
  exact ((C.E k).V.legal s hs).1 (by omega)

theorem divides (r : ℕ) (hr : r ∈ C.chosen) : 4 ∣ r := by
  obtain ⟨k,s,hs,rfl⟩ := hr
  have hd := ((C.E k).V.legal s hs).2.1
  have he := C.nested (Nat.zero_le k)
  rw [C.base] at he
  apply dvd_trans (show 4 ∣ (C.A k).T from he)
  simpa using Int.natAbs_dvd_natAbs.mpr hd

theorem small_above (j : ℕ) {η : ℝ} (hη : 0 < η) : ∃ k : ℕ, j ≤ k ∧ C.err k < η :=
  ((eventually_ge_atTop j).and (C.small.eventually (gt_mem_nhds hη))).exists

theorem bohr : Bohr C.chosen := by
  intro d _ ε hε x
  obtain ⟨k,hk,he⟩ := C.small_above d hε
  let y : Target k := fun i => if hi : i.val < d then x ⟨i.val,hi⟩ else 0
  obtain ⟨s,hs,ht⟩ := (C.E k).V.tests y
  have hr : s.natAbs ∈ C.chosen := ⟨k,s,hs,rfl⟩
  refine ⟨s.natAbs,hr,Nat.pos_of_ne_zero (by rintro h; rw [h] at hr; exact C.zero_out hr),
    fun i => ?_⟩
  have hh : ‖s • x i‖ < ε := by
    apply lt_of_lt_of_le _ ((C.cost_le k).trans he.le)
    simpa [y,cost] using ht (i.castLE hk)
  rw [← natCast_zsmul]
  rcases le_or_gt 0 s with h|h
  · rwa [Int.natAbs_of_nonneg h]
  rwa [show (s.natAbs:ℤ) = -s by omega,neg_smul,norm_neg]

end Chain

end Katznelson.Tower
end
end

/-! ## Katznelson.Frozen -/

/-! Freeze all inputs following a prefix. The terminal can be
chosen once for the entire time window. -/
section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin
namespace Chain
variable (C : Chain)

theorem freeze {j n : ℕ} (hn : j ≤ n) (x : ℤ) (w : Spin) :
    ∃ u : Spin, (∀ a ≤ j, (C.A n).F a x w = (C.A j).F a x u) ∧ ∀ a ≤ j, ∀ t : ℤ, |(t:ℝ)| ≤ (C.A j).T →
      dist ((C.A n).F a (x+t) w) ((C.A j).F a (x+t) u) ≤ C.err j - C.err n := by
  induction n,hn using Nat.le_induction generalizing w with
  | base => exact ⟨w,by simp⟩
  | succ n h ih =>
    obtain ⟨u,h0,hu⟩ := ih ((C.E n).more x w)
    refine ⟨u,fun a ha => ?_,fun a ha t ht => ?_⟩
    · rw [C.succ n,(C.E n).step _ _ (ha.trans h),h0 a ha]
    rw [C.succ n]
    have he := (C.E n).freeze (ha.trans h) x w (ht.trans (Nat.cast_le.mpr
      (C.grows.monotone h)))
    apply (dist_triangle _ _ _).trans ((add_le_add he (hu a ha t ht)).trans ?_)
    linarith

theorem short (n : ℕ) (x : ℤ) (w : Spin) (i : Fin 4) :
    Near (hopf ((C.A n).F 0 x w)) (hopf ((C.A n).F 0 (x+i.val) w)) := by
  obtain ⟨u,he,h⟩ := C.freeze (Nat.zero_le n) x w
  have hi : |((i.val:ℤ):ℝ)| ≤ (C.A 0).T := by
    rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
    exact Nat.cast_le.mpr (i.isLt.le.trans (C.A 0).initial)
  have hh := h 0 le_rfl _ hi
  specialize he 0 le_rfl
  rw [C.base] at he hh
  apply C.unit
  rw [he,dist_comm]
  exact hh.trans (sub_le_self _ (C.pos _).le)

theorem flipped {n j : ℕ} (hj : j < n) (x : ℤ) (w : Spin) {s : ℤ}
    (hs : s ∈ (C.E j).V.S) :
    Near (hopf ((C.A n).F 0 (x+s) w)) (-hopf ((C.A n).F 0 x w)) := by
  obtain ⟨u,he,h⟩ := C.freeze (show j+1 ≤ n from hj) x w
  have ht := ((C.E j).V.legal s hs).2.2
  have hu : |(s:ℝ)| ≤ (C.A (j+1)).T := by
    rw [C.succ j]
    exact ht.le.trans (Nat.cast_le.mpr
      (Nat.le_mul_of_pos_left _ (lt_of_lt_of_le (by decide : 0 < 2) (C.E j).H.long)))
  have hh := h 0 (Nat.zero_le _) _ hu
  specialize he 0 (Nat.zero_le _)
  rw [C.succ j] at he hh
  rw [he,← hopf_turn]
  apply C.unit
  exact (dist_triangle _ _ _).trans ((add_le_add hh ((C.E j).rotate hs x u)).trans
    (by linarith [C.dec.antitone (Nat.zero_le j),C.pos n]))

end Chain

end Katznelson.Tower
end
end

/-! ## Katznelson.Odometer -/

/-! Ambient names for the limit construction. The base coordinates
lie in a product of cycles; coherence is automatic in the closed
tails. -/
section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin
namespace Chain
variable (C : Chain)

open TopologicalSpace Set

scoped instance cycleTopology (m : ℕ) : TopologicalSpace (ZMod m) := ⊥
scoped instance cycleDiscrete (m : ℕ) : DiscreteTopology (ZMod m) := ⟨rfl⟩
instance nz (i : ℕ) : NeZero (C.A i).T := ⟨(C.A i).pos.ne'⟩

abbrev Base := ∀ i : ℕ, ZMod (C.A i).T
abbrev Names := C.Base × (ℕ → ℤ → Spin)

theorem compact : CompactSpace C.Names := by unfold Names Base; infer_instance
theorem metric : MetrizableSpace C.Names := by unfold Names Base; infer_instance

def shift : System C.Names where
  run s p := (fun i => p.1 i + (s:ZMod (C.A i).T),fun a t => p.2 a (s+t))
  zero p := by simp
  add s t p := by simp [add_comm s t,add_assoc]
  cont s := by
    refine Continuous.prodMk (continuous_pi fun i => ?_)
      (continuous_pi fun a => continuous_pi fun t => ?_)
    · exact (continuous_of_discreteTopology (f := fun y : ZMod (C.A i).T => y+s)).comp
        ((continuous_apply i).comp continuous_fst)
    exact (continuous_apply (s+t)).comp ((continuous_apply a).comp continuous_snd)

def sample (n : ℕ) (x : ℤ) (w : Spin) : C.Names :=
  (fun _ => x,fun a t => (C.A n).F a (x+t) w)

theorem advance (n : ℕ) (x i : ℤ) (w : Spin) :
    C.shift i (C.sample n x w) = C.sample n (x+i) w := by
  apply Prod.ext
  · funext j
    exact (Int.cast_add x i).symm
  funext a t
  change (C.A n).F a (x+(i+t)) w = (C.A n).F a (x+i+t) w
  rw [add_assoc]

def tail (k : ℕ) : Set C.Names := {p | ∃ n ≥ k, ∃ x : ℤ, C.sample n x 1 = p}

def omegaSpace : Set C.Names := ⋂ k : ℕ, closure (C.tail k)

theorem closed : IsClosed C.omegaSpace := isClosed_iInter fun _ => isClosed_closure

theorem stable : C.shift.Invariant C.omegaSpace := by
  intro i p hp
  refine mem_iInter.mpr fun k => ?_
  have h : MapsTo (C.shift i) (C.tail k) (C.tail k) := by
    rintro _ ⟨n,hn,x,rfl⟩
    exact ⟨n,hn,x+i,(C.advance n x i 1).symm⟩
  exact h.closure (C.shift.cont i) (mem_iInter.mp hp k)

instance inhabited : Nonempty C.omegaSpace := by
  have hn (k : ℕ) : (closure (C.tail k)).Nonempty :=
    ⟨C.sample k 0 1,subset_closure ⟨k,le_rfl,0,rfl⟩⟩
  have hd (k : ℕ) : closure (C.tail (k+1)) ⊆ closure (C.tail k) := by
    apply closure_mono
    rintro p ⟨n,hn,h⟩
    exact ⟨n,by omega,h⟩
  exact (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
    hd hn isClosed_closure.isCompact (fun _ => isClosed_closure)).to_subtype

instance compactSpace : CompactSpace C.omegaSpace :=
  isCompact_iff_compactSpace.mp C.closed.isCompact

abbrev system := C.shift.Restricted _ C.stable

end Chain

end Katznelson.Tower
end
end

/-! ## Katznelson.LimitFlip -/

/-! Closed estimates on the limit system. -/
section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin
namespace Chain
variable (C : Chain)

open Set TopologicalSpace

theorem transfer {D : Set C.Names} (h : IsClosed D) (k : ℕ)
    (he : ∀ n ≥ k, ∀ x, C.sample n x 1 ∈ D) (p : C.omegaSpace) :
    p.val ∈ D := by
  have ht : C.tail k ⊆ D := by
    rintro _ ⟨n,hn,x,rfl⟩
    exact he _ hn _
  exact closure_minimal ht h (mem_iInter.mp p.property k)

def out (t : ℤ) (p : C.Names) := hopf (p.2 0 t)

theorem out_cont (t : ℤ) : Continuous (C.out t) :=
  hopf_cont.comp ((continuous_apply _).comp ((continuous_apply _).comp continuous_snd))

theorem short_all (p : C.omegaSpace) (i : Fin 4) :
    Near (C.out 0 p) (C.out i.val p) := by
  intro j
  let g (x : C.Names) := |C.out 0 x j - C.out i.val x j|
  have hc : Continuous g := (((continuous_apply j).comp (C.out_cont _)).sub
    ((continuous_apply j).comp (C.out_cont _))).abs
  refine C.transfer (isClosed_le hc continuous_const) 0 (fun n _ x => ?_) p
  change |hopf ((C.A n).F 0 (x+0) 1) j - hopf ((C.A n).F 0 (x+i.val) 1) j| ≤ _
  rw [add_zero]
  exact C.short n x 1 i j

theorem flip_all (p : C.omegaSpace) {k : ℕ} {s : ℤ} (hs : s ∈ (C.E k).V.S) :
    Near (C.out s p) (-C.out 0 p) := by
  intro j
  let g (x : C.Names) := |C.out s x j - -(C.out 0 x j)|
  have hc : Continuous g := (((continuous_apply j).comp (C.out_cont _)).sub
    ((continuous_apply j).comp (C.out_cont _)).neg).abs
  refine C.transfer (isClosed_le hc continuous_const) (k+1) (fun n hn x => ?_) p
  change |hopf ((C.A n).F 0 (x+s) 1) j - -hopf ((C.A n).F 0 (x+0) 1) j| ≤ _
  rw [add_zero]
  exact C.flipped hn x 1 hs j

theorem flip_pos (p : C.omegaSpace) {r : ℕ} (hr : r ∈ C.chosen) :
    Near (C.out 0 (C.system r p)) (-C.out 0 p) := by
  obtain ⟨k,s,hs,rfl⟩ := hr
  rcases le_or_gt 0 s with h|h
  · rw [show (s.natAbs:ℤ) = s by omega]
    change Near (C.out (s+0) p) _
    rw [add_zero]
    exact C.flip_all p hs
  rw [show (s.natAbs:ℤ) = -s by omega]
  intro j
  have hh := C.flip_all (C.system (-s) p) hs j
  change |C.out (-s+s) p j - -C.out 0 (C.system (-s) p) j| ≤ _ at hh
  rw [neg_add_cancel,sub_neg_eq_add,add_comm] at hh
  rw [Pi.neg_apply,sub_neg_eq_add]
  exact hh

def counter (p : C.Names) : ZMod 4 := ZMod.castHom
  (show 4 ∣ (C.A 0).T by rw [C.base]; exact dvd_refl _) (ZMod 4) (p.1 0)

theorem count_shift (p : C.Names) (i : ℤ) :
    C.counter (C.shift i p) = C.counter p + i := by
  unfold counter
  simp only [shift,map_add,map_intCast]

def label (p : C.omegaSpace) : Fin 4 := ⟨(C.counter p).val,ZMod.val_lt _⟩

theorem label_all (p : C.omegaSpace) (j : Fin 4) :
    ∃ i : Fin 4, C.label (C.system i.val p) = j := by
  let d : ZMod 4 := j.val - C.counter p
  refine ⟨⟨d.val,ZMod.val_lt _⟩,Fin.ext ?_⟩
  change (C.counter (C.shift d.val p)).val = _
  rw [C.count_shift,Int.cast_natCast,ZMod.natCast_zmod_val]
  unfold d
  rw [add_sub_cancel,ZMod.val_natCast,Nat.mod_eq_of_lt j.isLt]

def reversal : Reversal C.system C.chosen where
  v p := C.out 0 p
  c := C.label
  cv := (C.out_cont _).comp continuous_subtype_val
  cc := by
    let j := ZMod.castHom (show 4 ∣ (C.A 0).T by rw [C.base]; exact dvd_refl _) (ZMod 4)
    exact (continuous_of_discreteTopology (f := fun u : ZMod (C.A 0).T =>
      (⟨(j u).val,ZMod.val_lt _⟩ : Fin 4))).comp
        ((continuous_apply 0).comp continuous_subtype_val.fst)
  unit _ := hopf_unit _
  cycles := C.label_all
  fixed r hr _ p := by
    apply Fin.ext
    change (C.counter (C.shift r p)).val = _
    rw [C.count_shift,Int.cast_natCast,(ZMod.natCast_eq_zero_iff r 4).mpr (C.divides r hr),
      add_zero]
    rfl
  slow p i := by
    change Near (C.out 0 p) (C.out ((i.val:ℤ)+0) p)
    rw [add_zero]
    exact C.short_all p i
  flip r h _ p := C.flip_pos p h

end Chain

end Katznelson.Tower
end
end

/-! ## Katznelson.Window -/

/-! Compactness yields a finite-window test for each continuous
observable. Works directly on the ambient product, without choosing
a metric on the odometer or replacing observables by cylinders. -/
section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin
namespace Chain
variable (C : Chain)

open Filter Topology

structure Match (j : ℕ) (p q : C.Names) : Prop where
  counter : ∀ i ≤ j, p.1 i = q.1 i
  names : ∀ a ≤ j, ∀ t : ℤ, |(t:ℝ)| ≤ (C.A j).T →
    dist (p.2 a t) (q.2 a t) ≤ 3*C.err j

theorem window {F : C.Names → ℝ} (hc : Continuous F) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ j ≥ k, ∀ p q : C.Names, C.Match j p q → |F p - F q| ≤ ε := by
  by_contra! he
  choose k hk p q hm hb using he
  obtain ⟨⟨u,v⟩,φ,hφ,h⟩ := CompactSpace.tendsto_subseq (fun n => (p n,q n))
  have hp : Tendsto (p ∘ φ) atTop (𝓝 u) := (continuous_fst.tendsto (u,v)).comp h
  have hq : Tendsto (q ∘ φ) atTop (𝓝 v) := (continuous_snd.tendsto (u,v)).comp h
  have ht : Tendsto (k ∘ φ) atTop atTop :=
    (tendsto_atTop_mono hk tendsto_id).comp hφ.tendsto_atTop
  have hh : u = v := by
    apply Prod.ext
    · funext i
      refine tendsto_nhds_unique_of_eventuallyEq (((continuous_apply i).comp continuous_fst).tendsto u |>.comp hp)
        (((continuous_apply i).comp continuous_fst).tendsto v |>.comp hq) ?_
      filter_upwards [ht.eventually (eventually_ge_atTop i)] with n hn
      exact (hm (φ n)).counter i hn
    funext a t
    have hf : Continuous (fun r : C.Names => r.2 a t) :=
      (continuous_apply _).comp ((continuous_apply _).comp continuous_snd)
    have hd := ((hf.tendsto u).comp hp).dist ((hf.tendsto v).comp hq)
    have hg := (C.small.comp ht).const_mul (3:ℝ)
    rw [mul_zero] at hg
    refine dist_le_zero.mp (le_of_tendsto_of_tendsto hd hg ?_)
    filter_upwards [ht.eventually (eventually_ge_atTop a),
      ht.eventually (eventually_ge_atTop t.natAbs)] with n hn hn'
    apply (hm (φ n)).names a hn
    have hh' := hn'.trans (C.grows.id_le (k (φ n)))
    simpa using (Nat.cast_le.mpr hh' : (t.natAbs:ℝ) ≤ (C.A (k (φ n))).T)
  subst v
  have hl := ge_of_tendsto (((hc.tendsto u |>.comp hp).sub
    (hc.tendsto u |>.comp hq)).abs) (Eventually.of_forall fun n => (hb (φ n)).le)
  exact (not_le.mpr hε) (by simpa using hl)

end Chain

end Katznelson.Tower
end
end

/-! ## Katznelson.Aligned -/

/-! Compare a long name with a fixed shorter prefix, sampled at
one spacer grid. Use the reduced base time to make the comparison
name exactly periodic in the shorter period. -/
section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin
namespace Chain
variable (C : Chain)


def gap (j : ℕ) (l : Fin (C.E j).H.m) : ℤ := (l.val:ℤ)*(C.E j).V.N

theorem gap_le (j : ℕ) (l : Fin (C.E j).H.m) (t : ℤ) (ht : |(t:ℝ)| ≤ (C.A j).T) :
    |((C.gap j l+t:ℤ):ℝ)| ≤ (C.A (j+1)).T := by
  have hh := (C.E j).long
  have he : (l.val + 1)*(C.E j).V.N ≤ (C.A (j+1)).T := by
    rw [C.succ j]
    exact Nat.mul_le_mul_right _ l.isLt
  rw [gap]
  push_cast
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ l.val*(C.E j).V.N)]
  have hs := ht.trans (Nat.cast_le.mpr hh)
  rw [Nat.add_mul,one_mul] at he
  apply (add_le_add le_rfl hs).trans
  exact_mod_cast he

def time (j : ℕ) (x : ℤ) : ℤ := (C.A j).res x
theorem aligned (j : ℕ) (x : ℤ) (l : Fin (C.E j).H.m) :
    ((C.A j).T:ℤ) ∣ x + C.gap j l - C.time j x := by
  have hd : ((C.A j).T:ℤ) ∣ C.gap j l :=
    dvd_mul_of_dvd_right (by exact_mod_cast (C.E j).V.divides) _
  rw [add_sub_right_comm]
  apply dvd_add _ hd
  have hp := (C.A j).pos
  rw [time,Frame.res,Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity : (↑(C.A j).T:ℤ) ≠ 0)),
      Int.emod_def,sub_sub_cancel]
  exact dvd_mul_right _ _

theorem equal_time (j : ℕ) (x t : ℤ) (l : Fin (C.E j).H.m) (a : ℕ) :
    (C.A j).F a (x + C.gap j l + t) = (C.A j).F a (C.time j x + t) := by
  have h := period_mul ((C.A j).per a) (C.aligned j x l) (C.time j x+t)
  rwa [show C.time j x+t + (x+C.gap j l-C.time j x) = x+C.gap j l+t by ring] at h


def carrier (j : ℕ) (x : ℤ) (w : Spin) := (C.E j).P.P ((C.E j).V.z x) w

theorem compare {j n : ℕ} (hn : j < n) (x : ℤ) :
    ∃ w : Spin, ∀ l : Fin (C.E j).H.m, ∀ h : Spin,
      dist ((C.E j).H.h (x+C.gap j l)) h < (C.E j).δ →
      C.Match j (C.sample n (x+C.gap j l) 1)
        (C.sample j (C.time j x) (C.carrier j x w * h)) := by
  obtain ⟨w,_,hw⟩ := C.freeze (show j+1 ≤ n from hn) x 1
  refine ⟨w,fun l h hh => ⟨?_,?_⟩⟩
  · intro i hi
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub (C.time j x) (x+C.gap j l) _).mpr
      (dvd_trans (by exact_mod_cast C.nested hi) (C.aligned j x l))).symm
  intro a ha t ht
  have h₁ := hw a (by omega) _ (C.gap_le j l t ht)
  rw [C.succ j,← add_assoc x] at h₁
  have h₂ := (C.E j).freeze ha (x+C.gap j l) w ht
  rw [C.equal_time j x t l a] at h₂
  have h₃ := (C.E j).replace_right ha x (C.time j x+t) w h l hh
  have hh' := (dist_triangle _ _ _).trans (add_le_add h₂ h₃)
  apply ((dist_triangle _ _ _).trans (add_le_add h₁ hh')).trans
  linarith [C.pos n,C.pos (j+1),C.pos j]

end Chain

end Katznelson.Tower
end
end

/-! ## Katznelson.SliceBound -/

/-! Integrate through the discrete–Haar coupling.
All exceptional masses are joint masses. -/
section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin
open MeasureTheory Finset
open scoped ENNReal

variable {m : ℕ} {δ α ε B : ℝ}

theorem slice_bound (μ : Measure Spin) [IsFiniteMeasure μ] (x : Spin) (v : ℝ)
    (F : Spin → ℝ) (hf : Continuous F) (hv : |v| ≤ B) (hb : ∀ y, |F y| ≤ B)
    (he : 0 ≤ ε) (hg : ∀ y, dist x y < δ → |v - F y| ≤ ε) :
    |μ.real Set.univ*v - ∫ y, F y ∂μ| ≤
      μ.real Set.univ*ε + μ.real {y | δ ≤ dist x y}*(2*B) := by
  let S := {y | δ ≤ dist x y}
  have hs : MeasurableSet S := (isClosed_le continuous_const
    (continuous_const.dist continuous_id)).measurableSet
  have hi : Integrable F μ := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl : ∀ y, |v-F y| ≤ ε + S.indicator (fun _ => 2*B) y := by
    intro y
    by_cases h : y ∈ S
    · rw [Set.indicator_of_mem h]
      linarith [abs_sub v (F y),hb y]
    rw [Set.indicator_of_notMem h,add_zero]
    exact hg y (not_le.mp h)
  have ht := abs_integral_le_integral_abs.trans
    (integral_mono (((integrable_const v).sub hi).abs)
      ((integrable_const ε).add ((integrable_const (2*B)).indicator hs)) hl)
  change |∫ y, v - F y ∂μ| ≤ ∫ y, ε + S.indicator (fun _ => 2*B) y ∂μ at ht
  simp only [integral_sub (integrable_const _) hi,integral_add (integrable_const _)
    ((integrable_const _).indicator hs),integral_const,integral_indicator_const _ hs,
    smul_eq_mul] at ht
  exact ht

def mean (v : Fin m → ℝ) := ∑ l, (1/(m:ℝ))*v l

theorem coupled_bound (hm : 0 < m) {f : Fin m → Spin}
    (hc : Spacer.Coupled Spacer.law f δ α)
    (v : Fin m → ℝ) (F : Spin → ℝ) (hf : Continuous F)
    (hv : ∀ l, |v l| ≤ B) (hb : ∀ y, |F y| ≤ B) (he : 0 ≤ ε)
    (hg : ∀ l y, dist (f l) y < δ → |v l - F y| ≤ ε) :
    |mean v - ∫ y, F y ∂Spacer.law| ≤ ε + α*(2*B) := by
  obtain ⟨K,hK,hmass,hsum,hbad⟩ := hc
  have hB := (abs_nonneg _).trans (hb 1)
  have hi (l : Fin m) : Integrable F (K l) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [mean,← hsum,integral_finsetSum_measure (fun l _ => hi l),← sum_sub_distrib]
  have ht (l : Fin m) := slice_bound (K l) _ _ F hf (hv l) hb he (hg l)
  simp_rw [hmass] at ht
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun i _ => ht i)).trans
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_assoc,mul_one_div,div_self (by positivity),one_mul,← sum_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hbad.le (by positivity))

end Katznelson.Tower
end
end

/-! ## Katznelson.Average -/

/-! The hidden prefix terminator disappears by left invariance. -/
section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin
open MeasureTheory Finset
open scoped ENNReal

namespace Chain
variable (C : Chain)

def trial (F : C.Names → ℝ) (j : ℕ) (p : C.Names) :=
  mean (fun l => F (C.shift (C.gap j l) p))

def baseline (F : C.Names → ℝ) (j : ℕ) (v : ZMod (C.A j).T) :=
  ∫ u, F (C.sample j v.val u) ∂Spacer.law

theorem time_eq (j : ℕ) (x : ℤ) : C.time j x = ((x:ZMod (C.A j).T).val:ℤ) := by
  have hp := (C.A j).pos
  rw [time,Frame.res]
  change (((x%(C.A j).T).toNat:ℕ):ℤ) = _
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  exact (ZMod.val_intCast x).symm

theorem sample_cont (j : ℕ) (x : ℤ) : Continuous (C.sample j x) :=
  continuous_const.prodMk (continuous_pi fun a => continuous_pi fun t => (C.A j).cont a (x+t))

theorem trial_cont {F : C.Names → ℝ} (hF : Continuous F) (j : ℕ) :
    Continuous (C.trial F j) := by
  unfold trial mean
  exact continuous_finsetSum _ fun l _ => continuous_const.mul (hF.comp (C.shift.cont (C.gap j l)))

theorem compare_avg {F : C.Names → ℝ} (hF : Continuous F) {B ε : ℝ}
    (hb : ∀ p, |F p| ≤ B) (he : 0 ≤ ε) {j : ℕ}
    (hg : ∀ p q : C.Names, C.Match j p q → |F p - F q| ≤ ε)
    {n : ℕ} (hn : j < n) (x : ℤ) :
    |C.trial F j (C.sample n x 1) - C.baseline F j (x : ZMod (C.A j).T)| ≤
      ε + C.cost j*(2*B) := by
  obtain ⟨w,hw⟩ := C.compare hn x
  let f (u : Spin) := F (C.sample j (C.time j x) u)
  have hc : Continuous f := hF.comp (C.sample_cont _ _)
  let g (l : Fin (C.E j).H.m) := F (C.shift (C.gap j l) (C.sample n x 1))
  have hk (l : Fin (C.E j).H.m) (y : Spin)
      (hy : dist ((C.E j).H.h (x+C.gap j l)) y < (C.E j).δ) :
      |g l - f (C.carrier j x w * y)| ≤ ε := by
    unfold g
    rw [C.advance]
    exact hg _ _ (hw l y hy)
  have ht := coupled_bound (lt_of_lt_of_le (by decide : 0 < 2) (C.E j).H.long)
    ((C.E j).H.sample x) g (fun y => f (C.carrier j x w*y))
    (hc.comp (continuous_const.mul continuous_id)) (fun _ => hb _)
    (fun _ => hb _) he hk
  rw [integral_mul_left_eq_self] at ht
  unfold f at ht
  rw [C.time_eq] at ht
  exact ht

theorem estimate {F : C.Names → ℝ} (hF : Continuous F) {B ε : ℝ}
    (hb : ∀ p, |F p| ≤ B) (he : 0 ≤ ε) {j : ℕ}
    (hg : ∀ p q : C.Names, C.Match j p q → |F p - F q| ≤ ε) (p : C.omegaSpace) :
    |C.trial F j p - C.baseline F j (p.val.1 j)| ≤ ε + C.cost j*(2*B) := by
  have hbase : Continuous (fun q : C.Names => C.baseline F j (q.1 j)) :=
    (continuous_of_discreteTopology (f := C.baseline F j)).comp ((continuous_apply j).comp continuous_fst)
  exact C.transfer (isClosed_le (((C.trial_cont hF j).sub hbase).abs) continuous_const)
    (j+1) (fun _ hn => C.compare_avg hF hb he hg hn) p

end Chain

end Katznelson.Tower
end
end

/-! ## Katznelson.Integration -/

/-! Every invariant law integrates a test on any finite odometer
coordinate by the same uniform mean. -/
section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin
open MeasureTheory Finset
open scoped ENNReal
namespace Chain
variable (C : Chain) {μ ν : ProbabilityMeasure C.omegaSpace}

theorem integrable {F : C.omegaSpace → ℝ} (hF : Continuous F) :
    Integrable F (μ : Measure C.omegaSpace) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem invariant_shift (hμ : C.system.InvariantLaw μ) (s : ℤ)
    (f : C.omegaSpace → ℝ) :
    (∫ p, f (C.system s p) ∂(μ : Measure C.omegaSpace)) =
      ∫ p, f p ∂(μ : Measure C.omegaSpace) :=
  (hμ s).integral_comp (C.system.homeo s).measurableEmbedding f

theorem trial_integral (hμ : C.system.InvariantLaw μ) (j : ℕ) {F : C.Names → ℝ}
    (hF : Continuous F) :
    (∫ p, C.trial F j p.val ∂(μ : Measure C.omegaSpace)) =
      ∫ p, F p.val ∂(μ : Measure C.omegaSpace) := by
  let g := fun p : C.omegaSpace => F p.val
  have hg : Continuous g := hF.comp continuous_subtype_val
  let m := (C.E j).H.m
  let a : ℝ := 1/(m:ℝ)
  let f (l : Fin m) (p : C.omegaSpace) := a*g (C.system (C.gap j l) p)
  have hi (l : Fin m) : Integrable (f l) (μ : Measure C.omegaSpace) :=
    C.integrable (continuous_const.mul (hg.comp (C.system.cont _)))
  change (∫ p, ∑ l, f l p ∂(μ : Measure C.omegaSpace)) = ∫ p, g p ∂(μ : Measure C.omegaSpace)
  rw [integral_finsetSum _ (fun l _ => hi l)]
  simp only [f,integral_const_mul,C.invariant_shift hμ,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_assoc,a,mul_one_div]
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) (C.E j).H.long
  rw [div_self (by positivity),one_mul]

theorem residue_integral (hμ : C.system.InvariantLaw μ) (j : ℕ)
    (g : ZMod (C.A j).T → ℝ) :
    (C.A j).T * (∫ p, g (p.val.1 j) ∂(μ : Measure C.omegaSpace)) = ∑ z, g z := by
  let f (z : ZMod (C.A j).T) (p : C.omegaSpace) := g (p.val.1 j + z)
  have hi (z) : Integrable (f z) (μ : Measure C.omegaSpace) :=
    C.integrable ((continuous_of_discreteTopology (f := fun u => g (u+z))).comp
      ((continuous_apply j).comp continuous_subtype_val.fst))
  have h (z : ZMod (C.A j).T) :
      (∫ p, f z p ∂(μ : Measure C.omegaSpace)) =
      ∫ p, g (p.val.1 j) ∂(μ : Measure C.omegaSpace) := by
    rw [← C.invariant_shift hμ z.val (fun p => g (p.val.1 j))]
    simp only [system,System.Restricted,shift,Int.cast_natCast,ZMod.natCast_zmod_val,f]
  have he (p : C.omegaSpace) : ∑ z, f z p = ∑ z, g z :=
    Equiv.sum_comp (Equiv.addLeft (p.val.1 j)) g
  have hv := integral_finsetSum (μ := (μ : Measure C.omegaSpace)) univ (f := f)
    (fun z _ => hi z)
  simp_rw [he,h] at hv
  simpa [ZMod.card] using hv.symm

theorem transfer_int (hμ : C.system.InvariantLaw μ) {F : C.Names → ℝ}
    (hF : Continuous F) {B ε : ℝ} (hb : ∀ p, |F p| ≤ B) (he : 0 ≤ ε) {j : ℕ}
    (hg : ∀ p q : C.Names, C.Match j p q → |F p - F q| ≤ ε) :
    |(∫ p, F p.val ∂(μ : Measure C.omegaSpace)) -
      (∫ p, C.baseline F j (p.val.1 j) ∂(μ : Measure C.omegaSpace))| ≤ ε+C.cost j*(2*B) := by
  let H := fun p : C.omegaSpace => C.baseline F j (p.val.1 j)
  let G := fun p : C.omegaSpace => C.trial F j p.val
  have hi : Integrable H (μ : Measure C.omegaSpace) :=
    C.integrable ((continuous_of_discreteTopology (f := C.baseline F j)).comp
      ((continuous_apply j).comp continuous_subtype_val.fst))
  have hi' : Integrable G (μ : Measure C.omegaSpace) :=
    C.integrable ((C.trial_cont hF j).comp continuous_subtype_val)
  rw [← C.trial_integral hμ j hF,← integral_sub hi' hi]
  apply abs_integral_le_integral_abs.trans
  have hx := integral_mono (hi'.sub hi).abs
    (integrable_const (ε+C.cost j*(2*B))) (fun p => C.estimate hF hb he hg p)
  simpa using hx

end Chain

end Katznelson.Tower
end
end

/-! ## Katznelson.UniqueTower -/

/-! Proposition 6.1. The two laws are compared on the ambient
space of all names. Their pushforwards determine them because the
subset is closed. -/
section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin
open MeasureTheory Finset
open scoped ENNReal
namespace Chain
variable (C : Chain) {μ ν : ProbabilityMeasure C.omegaSpace}

theorem same_avg (hμ : C.system.InvariantLaw μ) (hν : C.system.InvariantLaw ν)
    {F : C.Names → ℝ} (hF : Continuous F) :
    (∫ p, F p.val ∂(μ : Measure C.omegaSpace)) =
    ∫ p, F p.val ∂(ν : Measure C.omegaSpace) := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hb (p : C.Names) : |F p| ≤ B := by simpa using hB p (Set.mem_univ _)
  have hB' := (abs_nonneg _).trans (hb (C.sample 0 0 1))
  by_contra hh
  let d := |(∫ p, F p.val ∂(μ : Measure C.omegaSpace)) -
      ∫ p, F p.val ∂(ν : Measure C.omegaSpace)|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hh)
  obtain ⟨k,hk⟩ := C.window hF (show 0 < d/8 by positivity)
  obtain ⟨j,hj,he⟩ := C.small_above k (show 0 < d/(8*(2*B+1)) by positivity)
  have h0 : 0 < ((C.A j).T:ℝ) := by exact_mod_cast (C.A j).pos
  have hc := mul_left_cancel₀ h0.ne'
    ((C.residue_integral hμ j (C.baseline F j)).trans
      (C.residue_integral hν j _).symm)
  have h₁ := C.transfer_int hμ hF hb (by positivity) (hk j hj)
  have h₂ := C.transfer_int hν hF hb (by positivity) (hk j hj)
  rw [← hc,abs_sub_comm] at h₂
  have h₃ : d ≤ d/8+C.cost j*(2*B)+(d/8+C.cost j*(2*B)) :=
    (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
  have he' := (lt_div_iff₀ (by positivity)).mp ((C.cost_le j).trans_lt he)
  linarith only [h₃,he',hd,C.cost_pos j]

theorem single (hμ : C.system.InvariantLaw μ) (hν : C.system.InvariantLaw ν) : μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply (MeasurableEmbedding.subtype_coe C.closed.measurableSet).map_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable]
  exact C.same_avg hμ hν f.continuous

/-- Proposition 6.1 for every tower with the stated uniform input controls. -/
theorem unique : ∃! μ, C.system.InvariantLaw μ := by
  obtain ⟨μ,hμ⟩ := C.system.invariant_exists
  exact ⟨μ,hμ,fun _ h => C.single h hμ⟩

end Chain

end Katznelson.Tower
end
end

/-! ## Katznelson.TheoremA -/

/-! The sharp strictly ergodic witness and its consequences. -/
section
namespace Katznelson
open scoped Tower.Chain

/-- Theorem A. A single Bohr recurrent subset of 4ℕ has a strictly
ergodic binary witness with four consecutive translates. -/
theorem theoremA : FourTranslates := by
  obtain ⟨C⟩ := Tower.chain
  exact ⟨C.chosen,reversal_implies_four C.reversal C.unique C.zero_out C.divides C.bohr⟩

/-- Corollary 4.1. -/
theorem exact_minima {d : ℕ} (hd : 0 < d) :
    LeastColors (fun S => BohrRank S d) 4 ∧ LeastColors (FiniteTest d) (min (d+1) 4) :=
  exact_minima_of_four theoremA hd

/-- Corollary 7.1. -/
theorem exceptional : ExceptionalWord := exceptional_of_four theoremA

end Katznelson
end

/-! ## Katznelson.Cochain -/

/-! Appendix B, entirely discrete proof. We work dually with
augmented cochains on ordered lists. No distinctness condition is
imposed on vertices; this simplifies the prism formula. -/
section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {X Y : Type} {p : ℕ}
abbrev Co (X : Type) (p : ℕ) := List X → ZMod p

def front (x : X) (f : Co X p) : Co X p := fun l => f (x::l)
def pull (u : X → Y) (f : Co Y p) : Co X p := fun l => f (l.map u)

def bd (f : Co X p) : Co X p
  | [] => 0
  | x::l => f l - bd (front x f) l

@[simp] theorem bd_nil (f : Co X p) : bd f [] = 0 := rfl
theorem bd_cons (f : Co X p) (x : X) (l : List X) :
    bd f (x::l) = f l - bd (front x f) l := rfl

theorem bd_add (f g : Co X p) : bd (f+g) = bd f + bd g := by
  funext l
  induction l generalizing f g with
  | nil => simp
  | cons x l ih =>
    simp only [Pi.add_apply,bd_cons,show front x (f+g) = front x f + front x g from rfl]
    rw [ih,Pi.add_apply]
    abel

theorem bd_sub (f g : Co X p) : bd (f-g) = bd f - bd g := by
  rw [eq_sub_iff_add_eq,← bd_add,sub_add_cancel]

theorem bd_mul (c : ZMod p) (f : Co X p) : bd (fun l => c * f l) = fun l => c * bd f l := by
  funext l
  induction l generalizing f with
  | nil => simp
  | cons x l ih =>
    rw [bd_cons,bd_cons,mul_sub]
    exact congrArg (c*f l - ·) (ih (front x f))

theorem front_bd (x : X) (f : Co X p) : front x (bd f) = f - bd (front x f) := rfl

theorem bd_sq (f : Co X p) : bd (bd f) = 0 := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [bd_cons,front_bd,bd_sub,Pi.sub_apply,ih]
    simp

theorem bd_pull (u : X → Y) (f : Co Y p) : bd (pull u f) = pull u (bd f) := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [bd_cons,show front x (pull u f) = pull u (front (u x) f) from rfl,ih]
    rfl

theorem bd_congr {l : List X} {f g : Co X p}
    (h : ∀ r : List X, r.Sublist l → r.length+1 = l.length → f r = g r) :
    bd f l = bd g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons x l ih =>
    rw [bd_cons,bd_cons,h l (List.Sublist.refl l |>.cons x) rfl]
    exact congrArg (g l - ·) (ih fun r hr he =>
      h (x::r) (hr.cons_cons x) (congrArg Nat.succ he))

end Katznelson.Hamming
end
end

/-! ## Katznelson.Prism -/

/-! A directed prism turns a path of vertex maps into a cochain
homotopy. Locality refers to the union of *two consecutive* images,
not to the union of all images along the path. -/
section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {X : Type} {p : ℕ}

def prism (u v : X → X) (f : Co X p) : Co X p
  | [] => 0
  | x::l => f (u x :: v x :: l.map v) - prism u v (front (u x) f) l

theorem prism_add (u v : X → X) (f g : Co X p) :
    prism u v (f+g) = prism u v f + prism u v g := by
  funext l
  induction l generalizing f g with
  | nil => simp [prism]
  | cons x l ih =>
    simp only [Pi.add_apply,prism,show front (u x) (f+g) = front (u x) f + front (u x) g from rfl]
    rw [ih,Pi.add_apply]
    abel

theorem prism_sub (u v : X → X) (f g : Co X p) :
    prism u v (f-g) = prism u v f - prism u v g := by
  rw [eq_sub_iff_add_eq,← prism_add,sub_add_cancel]

theorem front_prism (u v : X → X) (x : X) (f : Co X p) :
    front x (prism u v f) = pull v (front (v x) (front (u x) f)) -
      prism u v (front (u x) f) := by
  funext l
  rw [front,prism]
  rfl

theorem prism_identity (u v : X → X) (f : Co X p) (l : List X) :
    bd (prism u v f) l + prism u v (bd f) l = pull v f l - pull u f l := by
  induction l generalizing f with
  | nil => simp [prism,pull]
  | cons x l ih =>
    rw [bd_cons,front_prism,bd_sub,bd_pull,Pi.sub_apply,prism.eq_2 u v (bd f),
      front_bd,prism_sub,Pi.sub_apply,bd_cons,bd_cons]
    specialize ih (front (u x) f)
    simp only [pull, List.map_cons] at ih ⊢
    change _ - (_ - _) + (f _ - (front (u x) f (l.map v) - _) - (_ - _)) =
      _ - front (u x) f (l.map u)
    rw [show bd (prism u v (front (u x) f)) l =
      _ from eq_sub_of_add_eq ih]
    abel

theorem prism_zero (u v : X → X) (f : Co X p) (l : List X)
    (h : ∀ r : List X, r.length = l.length+1 →
      (∀ y ∈ r, ∃ x ∈ l, u x = y ∨ v x = y) → f r = 0) : prism u v f l = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [prism,h _ (by simp) ?_,ih _ ?_,sub_zero]
    · intro r hr he
      apply h _ (by simp [hr])
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ⟨x,by simp,Or.inl rfl⟩
      obtain ⟨a,ha,hb⟩ := he y hy
      exact ⟨a,List.mem_cons_of_mem _ ha,hb⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨x,by simp,Or.inl rfl⟩
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨x,by simp,Or.inr rfl⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    exact ⟨a,List.mem_cons_of_mem _ ha,Or.inr rfl⟩

end Katznelson.Hamming
end
end

/-! ## Katznelson.Contracts -/

/-! Local exactness from the controlled contraction. -/
section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {X : Type} {p : ℕ}

inductive Contracts (B : ℕ → List X → Prop) (k : ℕ) : (X → X) → Prop
  | done (c : X) (ok : ∀ r, (∀ y ∈ r, y = c) → B (k+1) r) : Contracts B k (fun _ => c)
  | step {u v : X → X}
      (next : ∀ l, B k l → ∀ r : List X,
        (∀ y ∈ r, ∃ x ∈ l, u x = y ∨ v x = y) → B (k+1) r)
      (tail : Contracts B k v) : Contracts B k u

theorem Contracts.exact {B : ℕ → List X → Prop} {k n : ℕ} {u : X → X}
    (h : Contracts B k u) (f : Co X p)
    (hf : ∀ l, B (k+1) l → l.length = n+1 → bd f l = 0) :
    ∃ g : Co X p, ∀ l, B k l → l.length = n → pull u f l = bd g l := by
  induction h with
  | done c ok =>
    refine ⟨pull (fun _ => c) (front c f),fun l _ hl => ?_⟩
    rw [bd_pull,pull,pull,← sub_eq_zero,← bd_cons]
    apply hf _ (ok _ ?_) (by simp [hl])
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · rfl
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
    rfl
  | @step u v next _ ih =>
    obtain ⟨g,hg⟩ := ih
    refine ⟨g - prism u v f,fun l bl hl => ?_⟩
    have h := prism_identity u v f l
    rw [prism_zero u v _ _ (fun r hr e => hf r (next l bl r e) (by omega)), add_zero,
      hg l bl hl] at h
    rw [bd_sub,Pi.sub_apply,h,sub_sub_cancel]

end Katznelson.Hamming
end
end

/-! ## Katznelson.Cyclic -/

section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {X : Type} {p : ℕ}

structure Cyclic (X : Type) (p : ℕ) where
  S : ZMod p → X → X
  zeroS : ∀ x, S 0 x = x
  addS : ∀ a b x, S (a+b) x = S b (S a x)

theorem bd_sum {ι : Type} (s : Finset ι) (f : ι → Co X p) :
    bd (∑ t ∈ s, f t) = ∑ t ∈ s, bd (f t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using bd_sub (0 : Co X p) 0
  | @insert a s ha ih => rw [sum_insert ha,sum_insert ha,bd_add,ih]

namespace Cyclic
variable (A : Cyclic X p)
def sh (t : ZMod p) (l : List X) := l.map (A.S t)

@[simp] theorem sh_zero (l : List X) : A.sh 0 l = l := by
  simp [sh,show A.S 0 = id from funext A.zeroS]

@[simp] theorem sh_len (t : ZMod p) (l : List X) : (A.sh t l).length = l.length :=
  List.length_map _

theorem sh_add (t u : ZMod p) (l : List X) : A.sh (t+u) l = A.sh u (A.sh t l) := by
  simp [sh,List.map_map,show A.S (t+u) = A.S u ∘ A.S t from funext (A.addS t u)]

variable [NeZero p]
def N (f : Co X p) : Co X p := ∑ t, pull (A.S t) f
def D (f : Co X p) : Co X p := f - pull (A.S 1) f
def op (i : ℕ) (f : Co X p) : Co X p := if i%2 = 0 then A.N f else A.D f

theorem N_eval (f : Co X p) (l : List X) : A.N f l = ∑ t, f (A.sh t l) := by
  simp only [N,Finset.sum_apply,pull,sh]

omit [NeZero p] in
theorem D_eval (f : Co X p) (l : List X) : A.D f l = f l - f (A.sh 1 l) := rfl

theorem N_D (f : Co X p) : A.N (A.D f) = 0 := by
  funext l
  simp only [N_eval,D_eval,← sh_add,sum_sub_distrib,Pi.zero_apply,sub_eq_zero]
  exact (Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun t => f (A.sh t l))).symm

theorem D_N (f : Co X p) : A.D (A.N f) = 0 := by
  funext l
  simp only [D_eval,N_eval,← sh_add,Pi.zero_apply,sub_eq_zero]
  exact (Equiv.sum_comp (Equiv.addLeft (1 : ZMod p)) (fun t => f (A.sh t l))).symm


theorem op_op (i : ℕ) (f : Co X p) : A.op i (A.op (i+1) f) = 0 := by
  by_cases e : i%2 = 0
  · simp [op,e,show (i+1)%2 ≠ 0 by omega,N_D]
  · simp [op,e,show (i+1)%2 = 0 by omega,D_N]

theorem bd_op (i : ℕ) (f : Co X p) : bd (A.op i f) = A.op i (bd f) := by
  unfold op
  split
  · simp only [N,bd_sum,bd_pull]
  · simp only [D,bd_sub,bd_pull]

theorem op_sub (i : ℕ) (f g : Co X p) : A.op i (f-g) = A.op i f - A.op i g := by
  funext l
  unfold op
  split
  · simp only [N_eval,Pi.sub_apply,sum_sub_distrib]
  · simp only [D_eval,Pi.sub_apply]
    abel

theorem op_congr (i : ℕ) {l : List X} {f g : Co X p}
    (h : ∀ t, f (A.sh t l) = g (A.sh t l)) : A.op i f l = A.op i g l := by
  unfold op
  split
  · simp only [N_eval,h]
  · rw [D_eval,D_eval,h 1,show f l = g l by simpa using h 0]

theorem N_nil (f : Co X p) : A.N f [] = 0 := by
  simp [N_eval,sh,ZMod.card,nsmul_eq_mul]

end Cyclic

end Katznelson.Hamming
end
end

/-! ## Katznelson.Kernels -/

section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {X : Type} {p : ℕ} [NeZero p]

def stepWt (a t : ZMod p) : ZMod p :=
  if (a+t).val < a.val then -1 else 0

theorem step_diff (a t : ZMod p) :
    stepWt a (t+1) - stepWt (a+1) t =
      (if t+1 = 0 then 1 else 0) - (if a.val+1 = p then 1 else 0) := by
  have ha := a.val_lt
  have h := (a+(t+1)).val_lt
  have he : (a+(t+1)).val = a.val ↔ t+1 = 0 :=
    (ZMod.val_injective p).eq_iff.trans add_eq_left
  have hv : (a+1).val = (a.val+1)%p := by
    rw [← ZMod.val_natCast,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
  unfold stepWt
  rw [show a+1+t = a+(t+1) by abel,hv]
  simp only [← he]
  by_cases e : a.val+1 = p
  · rw [e,Nat.mod_self]
    split_ifs <;> first | omega | simp
  rw [Nat.mod_eq_of_lt (by omega : a.val+1 < p)]
  split_ifs <;> first | omega | simp

namespace Cyclic
variable (A : Cyclic X p)
def act (w : ZMod p → ZMod p) (f : Co X p) : Co X p :=
  ∑ t, fun l => w t * pull (A.S t) f l

theorem act_eval (w : ZMod p → ZMod p) (f : Co X p) (l : List X) :
    A.act w f l = ∑ t, w t * f (A.sh t l) := by
  simp only [act,Finset.sum_apply,pull,sh]

theorem bd_act (w : ZMod p → ZMod p) (f : Co X p) :
    bd (A.act w f) = A.act w (bd f) := by
  simp only [act,bd_sum,bd_mul,bd_pull]


theorem step_act (a : ZMod p) (f : Co X p) (l : List X) (h : A.N f l = 0) :
    A.act (stepWt a) f l - A.act (stepWt (a+1)) f (A.sh 1 l) = f l := by
  rw [act_eval,act_eval,← Equiv.sum_comp (Equiv.addRight (1 : ZMod p))
    (fun t => stepWt a t * f (A.sh t l)), ← sum_sub_distrib]
  calc
    _ = ∑ t : ZMod p, ((if t = 0 then 1 else 0) -
        (if a.val+1 = p then (1 : ZMod p) else 0)) * f (A.sh t l) := by
      refine Eq.trans (b := ∑ t, ((if t+1 = 0 then 1 else 0) -
        (if a.val+1 = p then (1 : ZMod p) else 0)) * f (A.sh (t+1) l)) ?_ ?_
      · apply sum_congr rfl
        intro t _
        change stepWt a (t+1) * f (A.sh (t+1) l) - _ = _
        rw [← sh_add,add_comm (1 : ZMod p) t,← sub_mul,step_diff]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod p))
        (fun t => ((if t = 0 then 1 else 0) - (if a.val+1 = p then 1 else 0)) *
          f (A.sh t l))
    _ = _ := by
      rw [N_eval] at h
      simp only [sub_mul, sum_sub_distrib, ← mul_sum,h,mul_zero,sub_zero]
      simp [ite_mul]


theorem stable {l : List X} {f : Co X p} (h : ∀ t, A.D f (A.sh t l) = 0)
    (t : ZMod p) : f (A.sh t l) = f l := by
  suffices ∀ n : ℕ, f (A.sh n l) = f l by simpa using this t.val
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have e := h n
    rw [D_eval,← sh_add,sub_eq_zero] at e
    rw [Nat.cast_succ,← e,ih]

def wt (i : ℕ) (a t : ZMod p) : ZMod p :=
  if i%2 = 0 then (if a = 0 ∧ t = 0 then 1 else 0) else stepWt a t

def solve (b : List X → ZMod p) (i : ℕ) (f : Co X p) : Co X p :=
  fun l => A.act (wt i (b l)) f l

theorem solve_even {b : List X → ZMod p} {l : List X} {i : ℕ} (e : i%2 = 0)
    (hb : ∀ t, b (A.sh t l) = b l + t) (f : Co X p)
    (h : ∀ t, A.D f (A.sh t l) = 0) :
    A.op i (A.solve b i f) l = f l := by
  rw [op,ite_eq_left e,N_eval]
  have aux (t : ZMod p) : A.solve b i f (A.sh t l) =
      if t = -(b l) then f l else 0 := by
    by_cases z : b l + t = 0
    · have hu : t = -(b l) := eq_neg_of_add_eq_zero_right z
      simp [solve,act_eval,wt,e,hb,hu,ite_mul,A.stable h]
    · have hu : t ≠ -(b l) := fun he => z (by rw [he,add_neg_cancel])
      simp [solve,act_eval,wt,e,hb,z,hu]
  simp [aux]


theorem solve_next {b : List X → ZMod p} {l : List X} (i : ℕ)
    (hb : ∀ t, b (A.sh t l) = b l + t) (f : Co X p)
    (h : ∀ t, A.op i f (A.sh t l) = 0) :
    A.op (i+1) (A.solve b (i+1) f) l = f l := by
  by_cases e : i%2 = 0
  · have hn : A.N f l = 0 := by simpa only [op,e,ite_true,sh_zero] using h 0
    have ne : (i+1)%2 ≠ 0 := by omega
    have hw : wt (i+1) = stepWt (p:=p) := by funext a t; simp [wt,ne]
    simp only [op,ne,ite_false,D_eval,solve,hw,hb]
    exact A.step_act _ f l hn
  apply A.solve_even (by omega) hb
  simpa only [op,e,ite_false] using h

theorem act_zero (w : ZMod p → ZMod p) (f : Co X p) (l : List X)
    (h : ∀ t, f (A.sh t l) = 0) : A.act w f l = 0 := by
  simp [act_eval,h]

end Cyclic

end Katznelson.Hamming
end
end

/-! ## Katznelson.Chart -/

/-! A cyclic chart on a filtered family of ordered faces. The rank is an integer in [1,r] and the anchor is constant on inclusions of equal rank. -/
section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {X : Type} {p r : ℕ} [NeZero p] {A : Cyclic X p} {B : ℕ → List X → Prop}

structure Filtration (A : Cyclic X p) (B : ℕ → List X → Prop) : Prop where
  inc : ∀ {i j l}, i ≤ j → B i l → B j l
  face : ∀ {i l l'}, B i l → List.Sublist l' l → B i l'
  inv : ∀ {i l}, B i l → ∀ t, B i (A.sh t l)
  contract : ∀ i, Contracts B i id
  base : ∃ x, B 0 [x]

structure Chart (A : Cyclic X p) (B : ℕ → List X → Prop) (r : ℕ) where
  b : List X → ZMod p
  rk : List X → ℕ
  bound : ∀ {l}, B r l → 0 < l.length → 1 ≤ rk l ∧ rk l ≤ r
  mono : ∀ {u l}, B r l → 0 < u.length → List.Sublist u l → rk u ≤ rk l
  same : ∀ {u l}, B r l → 0 < u.length → List.Sublist u l → rk u = rk l → b u = b l
  eqv : ∀ {l}, B r l → 0 < l.length → ∀ t, b (A.sh t l) = b l + t
  rank_inv : ∀ {l}, B r l → 0 < l.length → ∀ t, rk (A.sh t l) = rk l

namespace Chart
variable (C : Chart A B r)

def F : ℕ → Co X p
  | 0 => A.solve C.b 0 (fun _ => 1)
  | n+1 => A.solve C.b (n+1) (bd (F n))

theorem bottom {l : List X} (hl : B r l) (h : 0 < l.length) :
    A.op 0 (C.F 0) l = 1 := by
  rw [F]
  exact A.solve_even (by decide) (C.eqv hl h) (fun _ => 1) (by intro; exact sub_self _)

theorem relate (L : Filtration A B) (i : ℕ) {l : List X}
    (hl : B r l) (len : l.length = i+2) :
    A.op (i+1) (C.F (i+1)) l = bd (C.F i) l := by
  induction i generalizing l with
  | zero =>
    rw [F]
    apply A.solve_next _ (C.eqv hl (by omega))
    intro t
    rw [← A.bd_op,bd_congr (g:=fun _ => 1) (fun w hw ew =>
      C.bottom (L.face (L.inv hl t) hw) (by rw [Cyclic.sh_len,len] at ew; omega))]
    have e := A.sh_len t l
    generalize A.sh t l = v at e ⊢
    match v with
    | [] => rfl
    | [_] => simp at e; omega
    | [_,_] => simp [bd_cons,front]
    | _::_::_::_ => simp at e; omega
  | succ i ih =>
    rw [F]
    apply A.solve_next _ (C.eqv hl (by omega))
    intro t
    rw [← A.bd_op,bd_congr (g:=bd (C.F i)) (fun w hw ew =>
      ih (L.face (L.inv hl t) hw) (by rw [Cyclic.sh_len,len] at ew; omega)),bd_sq]
    rfl


theorem vanish (L : Filtration A B) (i : ℕ) {l : List X}
    (hl : B r l) (len : l.length = i+2) (rank : C.rk l ≤ i+1) :
    bd (C.F i) l = 0 := by
  induction i generalizing l with
  | zero =>
    rw [F,bd_congr (g:=fun _ => ∑ t, Cyclic.wt 0 (C.b l) t) ?_]
    · match l with
      | [] => rfl
      | [_] => simp at len
      | [_,_] => simp [bd_cons,front]
      | _::_::_::_ => simp at len
    intro w hw ew
    have k := (C.bound (L.face hl hw) (by omega)).1
    have q := C.mono hl (by omega : 0 < w.length) hw
    have f := C.same hl (by omega : 0 < w.length) hw (by omega)
    simp [Cyclic.solve,Cyclic.act_eval,f]
  | succ i ih =>
    rw [F,bd_congr (g:=A.act (Cyclic.wt (i+1) (C.b l)) (bd (C.F i))) ?_,A.bd_act,bd_sq]
    · simp [Cyclic.act_eval]
    intro w hw ew
    have z : 0 < w.length := by omega
    have q := C.mono hl z hw
    by_cases low : C.rk w ≤ i+1
    · have e (t : ZMod p) : bd (C.F i) (A.sh t w) = 0 :=
        ih (L.inv (L.face hl hw) t) (by rw [Cyclic.sh_len]; omega)
          (by rw [C.rank_inv (L.face hl hw) z]; exact low)
      rw [Cyclic.solve,A.act_zero _ _ _ e,A.act_zero _ _ _ e]
    rw [Cyclic.solve,C.same hl z hw (by omega)]

end Chart

end Katznelson.Hamming
end
end

/-! ## Katznelson.Descent -/

/-! Cyclic descent. This supplies the obstruction directly, without a topological equivariant mapping theorem. -/
section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {X : Type} {p r : ℕ} [NeZero p] {A : Cyclic X p} {B : ℕ → List X → Prop}

namespace Chart
variable (C : Chart A B r)

theorem descend [Nontrivial (ZMod p)] (L : Filtration A B) (i : ℕ) (hi : i < r)
    (g : Co X p) (hg : ∀ l, B (i+1) l → l.length = i+2 → bd g l = 0)
    (ha : ∀ l, B i l → l.length = i+1 → A.op i (C.F i) l = A.op i g l) : False := by
  induction i generalizing g with
  | zero =>
    obtain ⟨v,hv⟩ := (L.contract 0).exact (n:=1) g hg
    obtain ⟨x,hx⟩ := L.base
    have h := ha _ hx rfl
    rw [C.bottom (L.inc (Nat.zero_le _) hx) (by simp),
      A.op_congr (g:=bd v) _ (fun t => by
        simpa [pull] using hv _ (L.inv hx t) (by simp)),
      ← A.bd_op,bd_cons,bd_nil,sub_zero] at h
    exact one_ne_zero (h.trans (A.N_nil _))
  | succ i ih =>
    obtain ⟨v,hv⟩ := (L.contract (i+1)).exact (n:=i+2) g hg
    apply ih (by omega) (C.F i - A.op (i+1) v)
    · intro l hl e
      rw [bd_sub,Pi.sub_apply,← C.relate L _ (L.inc hi.le hl) e,ha _ hl e,
        A.op_congr (g:=bd v) _ (fun t => by
          simpa [pull] using hv _ (L.inv hl t) (by simp [e])),A.bd_op,sub_self]
    intro l _ _
    rw [A.op_sub,A.op_op,sub_zero]

theorem impossible [Nontrivial (ZMod p)] (L : Filtration A B) (hr : 0 < r)
    (c : Chart A B r) : False := by
  apply c.descend L (r-1) (by omega) (c.F (r-1)) _ (fun _ _ _ => rfl)
  intro l hl len
  have h := L.inc (show r-1+1 ≤ r by omega) hl
  exact c.vanish L _ h len (by have := (c.bound h (by omega)).2; omega)

end Chart

end Katznelson.Hamming
end
end

/-! ## Katznelson.Wall -/

section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {m p : ℕ} [NeZero p]

abbrev Wall (m p : ℕ) := Fin m → ZMod p → ZMod p

def rotate (g : ZMod p) (x : Wall m p) : Wall m p := fun i t => x i (t+g) + g

def rotors (m p : ℕ) : Cyclic (Wall m p) p where
  S := rotate
  zeroS := by intro x; funext i t; simp [rotate]
  addS := by intro a b x; funext i t; simp only [rotate,add_assoc,add_comm b a]

def Defect (l : List (Wall m p)) (i : Fin m) (t : ZMod p) : Prop :=
  ∃ x ∈ l, ∃ y ∈ l, x i t ≠ y i (t+1)

open Classical in
def faults (l : List (Wall m p)) : Finset (Fin m × ZMod p) :=
  univ.filter fun a => Defect l a.1 a.2

@[simp] theorem fault_iff {l : List (Wall m p)} {i : Fin m} {t : ZMod p} :
    (i,t) ∈ faults l ↔ Defect l i t := by simp [faults]

def fits (k : ℕ) (l : List (Wall m p)) : Prop := (faults l).card ≤ 3*k

omit [NeZero p] in
theorem defect_sh (l : List (Wall m p)) (i : Fin m) (t g : ZMod p) :
    Defect ((rotors m p).sh g l) i t ↔ Defect l i (t+g) := by
  constructor
  · rintro ⟨x,hx,y,hy,h⟩
    obtain ⟨x,ex,rfl⟩ := List.mem_map.mp hx
    obtain ⟨y,ey,rfl⟩ := List.mem_map.mp hy
    refine ⟨x,ex,y,ey,?_⟩
    simpa [rotors,rotate,show t+1+g=t+g+1 by abel] using h
  rintro ⟨x,hx,y,hy,h⟩
  refine ⟨rotate g x,List.mem_map_of_mem hx,rotate g y,List.mem_map_of_mem hy,?_⟩
  simpa [rotate,show t+1+g=t+g+1 by abel] using h

theorem fits_sh {k : ℕ} {l : List (Wall m p)} (h : fits k l) (g : ZMod p) :
    fits k ((rotors m p).sh g l) := by
  apply le_trans _ h
  apply card_le_card_of_injOn (fun a : Fin m × ZMod p => (a.1,a.2+g))
  · rintro ⟨i,t⟩ ht
    exact fault_iff.mpr ((defect_sh l i t g).mp (fault_iff.mp ht))
  rintro ⟨i,t⟩ _ ⟨j,s⟩ _ h
  simpa using h

theorem fits_face {k : ℕ} {l u : List (Wall m p)} (h : fits k l) (e : List.Sublist u l) :
    fits k u := by
  refine (card_le_card ?_).trans h
  rintro ⟨i,t⟩ ht
  obtain ⟨x,hx,y,hy,hne⟩ := fault_iff.mp ht
  exact fault_iff.mpr ⟨x,e.subset hx,y,e.subset hy,hne⟩

theorem fits_zero (k : ℕ) (l : List (Wall m p)) (h : ∀ y ∈ l, y = 0) : fits k l := by
  have he : faults l = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨i,t⟩ ht
    obtain ⟨x,hx,y,hy,hne⟩ := fault_iff.mp ht
    exact hne (by rw [h x hx,h y hy]; rfl)
  simp [fits,he]

end Katznelson.Hamming
end
end

/-! ## Katznelson.Reset -/

/-! Erase vertices one slot at a time. Only the old seam and two adjacent slots can be new defects. -/
section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {m p : ℕ} [NeZero p]

def reset (a b : ℕ) (x : Wall m p) : Wall m p := fun i t =>
  if i.val < a ∨ i.val = a ∧ t.val < b then 0 else x i t

omit [NeZero p] in
theorem reset_start : reset 0 0 = (id : Wall m p → Wall m p) := by
  funext x i t
  simp [reset]

omit [NeZero p] in
theorem reset_end : reset m 0 = (fun _ : Wall m p => (0 : Wall m p)) := by
  funext x i t
  simp [reset,i.isLt]

theorem reset_next (a : ℕ) : reset a p = (reset (a+1) 0 : Wall m p → Wall m p) := by
  funext x i t
  simp only [reset]
  split_ifs <;> first | rfl | have := t.val_lt; omega

def seam (i : Fin m) (t : ZMod p) : Finset (Fin m × ZMod p) :=
  {(i,t),(i,t-1),(i,-1)}

omit [NeZero p] in
theorem seam_le (i : Fin m) (t : ZMod p) : (seam i t).card ≤ 3 := by
  unfold seam
  exact le_trans (card_insert_le _ _) (Nat.succ_le_succ
    ((card_insert_le _ _).trans (by simp)))

theorem reset_preserve (i : Fin m) (t : ZMod p) (j : Fin m) (s : ZMod p)
    (he : (j,s) ∉ seam i t)
    (x y : Wall m p) (h : x j s = y j (s+1)) (a b : ℕ)
    (ha : a = t.val ∨ a = t.val+1) (hb : b = t.val ∨ b = t.val+1) :
    reset i.val a x j s = reset i.val b y j (s+1) := by
  unfold reset
  rw [h]
  by_cases hj : j.val = i.val
  · have ji := Fin.ext hj
    subst j
    have e₁ : s.val ≠ t.val := fun e => he (by simp [seam,ZMod.val_injective p e])
    have e₂ : (s+1).val ≠ t.val := fun e =>
      he (by have w : s = t-1 := eq_sub_of_add_eq (ZMod.val_injective p e); simp [seam,w])
    have e₃ : (s+1).val ≠ 0 := fun e =>
      he (by have w : s = -1 := eq_neg_of_add_eq_zero_left ((ZMod.val_eq_zero _).mp e)
             simp [seam,w])
    have hv : (s+1).val = (s.val+1)%p := by
      rw [← ZMod.val_natCast,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
    have hs := s.val_lt
    have u : s.val+1 < p := by
      by_contra! huv
      rw [show s.val+1=p by omega,Nat.mod_self] at hv
      contradiction
    rw [Nat.mod_eq_of_lt u] at hv
    split_ifs <;> first | rfl | omega
  split_ifs <;> first | rfl | omega


theorem fits_step (i : Fin m) (t : ZMod p) {k : ℕ} {l : List (Wall m p)}
    (bl : fits k l) (u : List (Wall m p))
    (hu : ∀ y ∈ u, ∃ x ∈ l, reset i.val t.val x = y ∨ reset i.val (t.val+1) x = y) :
    fits (k+1) u := by
  have H (y) (h : y ∈ u) : ∃ x ∈ l, ∃ a, (a = t.val ∨ a = t.val+1) ∧ reset i.val a x = y := by
    obtain ⟨x,hx,e|e⟩ := hu _ h
    · exact ⟨x,hx,_,Or.inl rfl,e⟩
    · exact ⟨x,hx,_,Or.inr rfl,e⟩
  have hs : faults u ⊆ faults l ∪ seam i t := by
    rintro ⟨j,s⟩ hj
    apply mem_union.mpr
    by_cases he : (j,s) ∈ seam i t
    · exact Or.inr he
    obtain ⟨x,hx,y,hy,hne⟩ := fault_iff.mp hj
    obtain ⟨v,hv,a,ha,rfl⟩ := H x hx
    obtain ⟨w,hw,b,hb,rfl⟩ := H y hy
    exact Or.inl (fault_iff.mpr ⟨v,hv,w,hw,fun e =>
      hne (reset_preserve i t j s he v w e a b ha hb)⟩)
  unfold fits
  rw [Nat.mul_succ]
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add bl (seam_le i t)))

theorem wall_contract (k : ℕ) :
    Contracts (@fits m p _) k id := by
  suffices ∀ a ≤ m, Contracts (@fits m p _) k (reset a 0) by
    simpa only [reset_start] using this 0 (Nat.zero_le _)
  intro a ha
  induction ha using Nat.decreasingInduction with
  | self =>
    rw [reset_end]
    exact .done _ (fits_zero _)
  | of_succ a ha ih =>
    suffices ∀ b ≤ p, Contracts (@fits m p _) k (reset a b) from this 0 (Nat.zero_le _)
    intro b hb
    induction hb using Nat.decreasingInduction with
    | self => rwa [reset_next]
    | of_succ b hb ind =>
      refine .step ?_ ind
      intro l bl
      have h := fits_step ⟨a,ha⟩ (b : ZMod p) bl
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt hb] at h
      exact h

theorem wall_filter : Filtration (rotors m p) fits where
  inc := fun e h => le_trans h (Nat.mul_le_mul_left 3 e)
  face := fits_face
  inv := fits_sh
  contract := wall_contract
  base := ⟨0,fits_zero _ _ (by simp)⟩

end Katznelson.Hamming
end
end

/-! ## Katznelson.Slot -/

section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {p m K r : ℕ} [NeZero p]

def fiber (l : List (Wall m p)) (t : ZMod p) :=
  (faults l).filter fun a => a.2 = t

theorem small_fiber {l : List (Wall m p)} (h : fits r l) :
    ∃ t, (fiber l t).card ≤ 3*r/p := by
  by_contra! he
  have hsum : p * (3*r/p+1) ≤ (faults l).card := by
    rw [card_eq_sum_card_fiberwise (f:=Prod.snd) (t:=univ) (fun _ _ => mem_univ _)]
    simpa only [fiber,sum_const,card_univ,ZMod.card,smul_eq_mul] using
      (Finset.sum_le_sum (s:=univ) (fun t _ => Nat.succ_le_of_lt (he t)))
  have hp : 0 < p := NeZero.pos p
  exact (Nat.not_lt_of_le (hsum.trans h))
    (by rw [mul_comm p,← Nat.div_lt_iff_lt_mul hp]; omega)

abbrev Word (m p : ℕ) := Fin m → ZMod p

def arc (a : ZMod p) (d : ℕ) (x y : Word m p) : Prop :=
  #{i | y i - x i ≠ a} ≤ d

def word (a : ZMod p) (x : Wall m p) (t : ZMod p) : Word m p :=
  fun i => (x i t + t) * a

omit [NeZero p] in
theorem word_rotate (a g : ZMod p) (x : Wall m p) (t : ZMod p) :
    word a (rotate g x) t = word a x (t+g) := by
  funext i
  simp only [word,rotate]
  ring

theorem arc_fiber (a : ZMod p) {d : ℕ} {l : List (Wall m p)} {t : ZMod p}
    (h : (fiber l t).card ≤ d) {x y} (hx : x ∈ l) (hy : y ∈ l) :
    arc a d (word a x t) (word a y (t+1)) := by
  apply le_trans _ h
  apply card_le_card_of_injOn (fun i => (i,t))
  · intro i hi
    refine mem_filter.mpr ⟨fault_iff.mpr ⟨x,hx,y,hy,?_⟩,rfl⟩
    intro he
    apply (mem_filter.mp hi).2
    simp only [word,he]
    ring
  intro i _ j _ he
  exact congrArg Prod.fst he

end Katznelson.Hamming
end
end

/-! ## Katznelson.Marks -/

section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {m p K : ℕ} [NeZero p]
abbrev Mark (p K : ℕ) := Finset (ZMod p × Fin K)

open Classical in
def tag (a : ZMod p) (c : Word m p → Fin K) (l : List (Wall m p)) : Mark p K :=
  univ.filter fun z => ∃ x ∈ l, c (word a x z.1) = z.2

def move (g : ZMod p) (u : Mark p K) : Mark p K :=
  univ.filter fun z => (z.1+g,z.2) ∈ u

@[simp] theorem mem_move {u : Mark p K} {g t : ZMod p} {k : Fin K} :
    (t,k) ∈ move g u ↔ (t+g,k) ∈ u := by simp [move]

@[simp] theorem mem_tag {l : List (Wall m p)} {a t : ZMod p}
    {c : Word m p → Fin K} {k : Fin K} :
    (t,k) ∈ tag a c l ↔ ∃ x ∈ l, c (word a x t) = k := by simp [tag]

@[simp] theorem move_zero (u : Mark p K) : move 0 u = u := by
  ext ⟨t,k⟩
  simp

theorem move_add (g h : ZMod p) (u : Mark p K) :
    move g (move h u) = move (g+h) u := by
  ext ⟨t,k⟩
  simp [add_assoc]

theorem move_card (g : ZMod p) (u : Mark p K) : (move g u).card = u.card := by
  apply card_bij (fun z _ => (z.1+g,z.2))
  · rintro ⟨t,k⟩ h
    exact mem_move.mp h
  · rintro ⟨t,k⟩ _ ⟨s,b⟩ _ h
    simpa using h
  rintro ⟨t,k⟩ h
  exact ⟨(t-g,k),by simpa using h,by simp⟩

theorem tag_sh (a : ZMod p) (c : Word m p → Fin K) (l : List (Wall m p)) (g : ZMod p) :
    tag a c ((rotors m p).sh g l) = move g (tag a c l) := by
  ext ⟨t,k⟩
  simp only [mem_tag,mem_move,Cyclic.sh,rotors]
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact ⟨y,hy,by rwa [word_rotate] at he⟩
  rintro ⟨x,hx,he⟩
  exact ⟨_,List.mem_map_of_mem hx,by rwa [word_rotate]⟩

theorem tag_mono (a : ZMod p) (c : Word m p → Fin K) {u l : List (Wall m p)}
    (h : List.Sublist u l) : tag a c u ⊆ tag a c l := by
  rintro ⟨t,k⟩ ht
  obtain ⟨x,hx,hc⟩ := mem_tag.mp ht
  exact mem_tag.mpr ⟨x,h.subset hx,hc⟩

end Katznelson.Hamming
end
end

/-! ## Katznelson.Thin -/

section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {m p K r : ℕ} [NeZero p]

def Thin (u : Mark p K) : Prop := ∃ t, ∀ k, (t,k) ∈ u → (t+1,k) ∉ u

def Active (u : Mark p K) : Prop := ∀ t, ∃ k, (t,k) ∈ u

theorem tagged {a : ZMod p} {c : Word m p → Fin K} {l : List (Wall m p)}
    (hc : ∀ x y, arc a (3*r/p) x y → c x ≠ c y) (h : fits r l) :
    Thin (tag a c l) := by
  obtain ⟨t,ht⟩ := small_fiber h
  refine ⟨t,fun k h₁ h₂ => ?_⟩
  obtain ⟨x,hx,hk⟩ := mem_tag.mp h₁
  obtain ⟨y,hy,hy'⟩ := mem_tag.mp h₂
  exact hc _ _ (arc_fiber _ ht hx hy) (hk.trans hy'.symm)

theorem active_tag (a : ZMod p) (c : Word m p → Fin K) {l : List (Wall m p)}
    (hl : 0 < l.length) : Active (tag a c l) := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos hl
  exact fun _ => ⟨_,mem_tag.mpr ⟨x,hx,rfl⟩⟩

omit [NeZero p] in
theorem Active.pos {u : Mark p K} (h : Active u) : 1 ≤ u.card := by
  obtain ⟨k,hk⟩ := h 0
  exact card_pos.mpr ⟨_,hk⟩

theorem Thin.bound {u : Mark p K} (h : Thin u) : u.card ≤ K * (p-1) := by
  obtain ⟨t,ht⟩ := h
  let f (k : Fin K) := (if (t,k) ∈ u then t+1 else t,k)
  have he : ∀ k, f k ∈ uᶜ := by
    intro k
    rw [mem_compl]
    unfold f
    split
    · exact ht k (by assumption)
    assumption
  have hi : K ≤ (uᶜ).card := by
    simpa only [card_univ,Fintype.card_fin] using
      (card_le_card_of_injOn (s:=univ) (t:=uᶜ) f (fun k _ => he k)
        (fun _ _ _ _ eq => congrArg Prod.snd eq))
  have heq := card_add_card_compl u
  rw [Fintype.card_prod,ZMod.card,Fintype.card_fin] at heq
  rw [Nat.mul_sub,Nat.mul_one,mul_comm K p]
  omega

end Katznelson.Hamming
end
end

/-! ## Katznelson.Anchor -/

section
noncomputable section
namespace Katznelson.Hamming
open Finset

section
variable {p K : ℕ} [NeZero p]

def orbit (u : Mark p K) : Set (Mark p K) := Set.range (fun t => move t u)

theorem orbit_nonempty (u : Mark p K) : (orbit u).Nonempty := ⟨_,0,rfl⟩

theorem orbit_eq (u : Mark p K) (g : ZMod p) : orbit (move g u) = orbit u := by
  ext v
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t+g,(move_add t g u).symm⟩
  rintro ⟨t,rfl⟩
  exact ⟨t-g,by simp [move_add]⟩

def pick (s : Set (Mark p K)) (h : s.Nonempty) := h.some

def anchor (u : Mark p K) : ZMod p := -Classical.choose
  (show ∃ g, move g u = pick _ (orbit_nonempty u) from (orbit_nonempty u).some_mem)

theorem anchor_spec (u : Mark p K) : move (-anchor u) u = pick _ (orbit_nonempty u) := by
  rw [anchor,neg_neg]
  exact Classical.choose_spec (show ∃ g, move g u = pick _ (orbit_nonempty u) from
    (orbit_nonempty u).some_mem)

end
section
variable {p K : ℕ} [Fact p.Prime]

theorem move_free {u : Mark p K} (h : Thin u) (b : Active u)
    {g : ZMod p} (e : move g u = u) : g = 0 := by
  by_contra hg
  have aux (n : ℕ) : move ((n : ZMod p)*g) u = u := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,← move_add,e,ih]
  have he : move 1 u = u := by simpa [inv_mul_cancel₀ hg] using aux (g⁻¹).val
  obtain ⟨t,ht⟩ := h
  obtain ⟨k,hk⟩ := b t
  exact ht k hk (mem_move.mp (by rw [he]; exact hk))

theorem anchor_eqv {u : Mark p K} (h : Thin u) (b : Active u) (g : ZMod p) :
    anchor (move g u) = anchor u + g := by
  have e : move (-anchor (move g u)) (move g u) = move (-anchor u) u := by
    rw [anchor_spec,anchor_spec]
    exact (show ∀ (s t : Set (Mark p K)) (hs : s.Nonempty) (ht : t.Nonempty),
      s = t → pick s hs = pick t ht from fun _ _ _ _ he => by subst he; rfl)
      _ _ _ _ (orbit_eq u g)
  rw [move_add] at e
  have w := congrArg (move (anchor u)) e
  rw [move_add, move_add, add_neg_cancel,move_zero] at w
  have := move_free h b w
  calc
    _ = anchor (move g u) + (anchor u + (-anchor (move g u) + g)) := by rw [this,add_zero]
    _ = _ := by abel

end

end Katznelson.Hamming
end
end

/-! ## Katznelson.Hamming -/

section
noncomputable section
namespace Katznelson.Hamming
open Finset

variable {p K m : ℕ} [Fact p.Prime]

def color_chart {a : ZMod p} {c : Word m p → Fin K}
    (hc : ∀ x y, arc a (3*(K*(p-1))/p) x y → c x ≠ c y) :
    Chart (rotors m p) fits (K*(p-1)) where
  b l := anchor (tag a c l)
  rk l := (tag a c l).card
  bound := fun h e => ⟨(active_tag a c e).pos,(tagged hc h).bound⟩
  mono := fun _ _ hu => card_le_card (tag_mono _ _ hu)
  same := fun _ _ hu he => congrArg anchor
    (eq_of_subset_of_card_le (tag_mono _ _ hu) (le_of_eq he.symm))
  eqv := fun h e t => by
    rw [tag_sh]
    exact anchor_eqv (tagged hc h) (active_tag a c e) t
  rank_inv := fun _ _ t => by rw [tag_sh,move_card]

theorem collision {d : ℕ} (hK : 0 < K) (hd : 3*(K*(p-1))/p ≤ d)
    (a : ZMod p) (c : Word m p → Fin K) :
    ∃ x y, arc a d x y ∧ c x = c y := by
  by_contra! he
  exact Chart.impossible wall_filter
    (Nat.mul_pos hK (Nat.sub_pos_of_lt (Fact.out (p:=p.Prime)).one_lt))
    (color_chart (a:=a) (c:=c) fun x y h => he x y (le_trans h hd))

theorem budget_bound (hK : 0 < K) : 3*(K*(p-1))/p ≤ 3*K-1 := by
  have hp : 0 < p := NeZero.pos p
  have h : 3*(K*(p-1))/p < 3*K := by
    rw [Nat.div_lt_iff_lt_mul hp,← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega

/-- Appendix B (uniform exception budget). A conflicting directed edge
is necessarily a conflicting edge of the underlying undirected graph.
The proof even handles a single color. -/
theorem uniform_exception (hK : 2 ≤ K) {a : ZMod p} (ha : a ≠ 0)
    {d : ℕ} (hd : 3*(K*(p-1))/p ≤ d) (hm : d < m) :
    3*(K*(p-1))/p ≤ 3*K-1 ∧ ∀ c : Word m p → Fin K,
      ∃ x y, x ≠ y ∧ arc a d x y ∧ c x = c y := by
  refine ⟨budget_bound (by omega),fun c => ?_⟩
  obtain ⟨x,y,e,h⟩ := collision (by omega : 0 < K) hd a c
  refine ⟨x,y,?_,e,h⟩
  rintro rfl
  simp [arc,Ne.symm ha] at e
  omega

end Katznelson.Hamming
end
end

/-! ## Katznelson.CarryInk -/

/-! Section 10. Strip widths C j use C = 2 or C = 3B*. All inequalities are over integers, including the floor cuts. -/
section
noncomputable section
namespace Katznelson.Carry
open Finset

abbrev Slot := Fin 10
abbrev Gauge := Slot → ZMod 11

def index (j : Slot) : ℤ := j.val + 1
def width (C : ℤ) (j : Slot) := index j * C
def cut (Q : ℤ) (j : Slot) := (30 * Q + 3 * (index j * Q)) / 100

def strip (Q C u : ℤ) (j : Slot) : Prop := u < width C j ∨ Q - width C j ≤ u

instance (Q C u : ℤ) (j : Slot) : Decidable (strip Q C u j) := by unfold strip; infer_instance

def paint (Q C u : ℤ) : Gauge := fun j =>
  if strip Q C u j then 0 else if u < cut Q j then -1 else 1

theorem index_bounds (j : Slot) : 1 ≤ index j ∧ index j ≤ 10 := by
  unfold index
  omega

theorem widths {C : ℤ} (h : 0 ≤ C) (j : Slot) : C ≤ width C j ∧ width C j ≤ 10*C := by
  obtain ⟨a,b⟩ := index_bounds j
  unfold width
  exact ⟨by simpa only [one_mul] using mul_le_mul_of_nonneg_right a h,
    mul_le_mul_of_nonneg_right b h⟩

theorem width_gap {C : ℤ} (h : 0 ≤ C) {i j : Slot} (e : i < j) :
    width C i + C ≤ width C j := by
  have hh : index i+1 ≤ index j := by change i.val < j.val at e; unfold index; omega
  simpa only [width,add_mul,one_mul] using mul_le_mul_of_nonneg_right hh h

theorem cuts {Q : ℤ} (h : 100 ≤ Q) (j : Slot) : Q ≤ 4*cut Q j ∧ 4*cut Q j ≤ 3*Q := by
  obtain ⟨a,b⟩ := index_bounds j
  have h' : 0 ≤ Q := by omega
  have := mul_le_mul_of_nonneg_right a h'
  have := mul_le_mul_of_nonneg_right b h'
  unfold cut
  omega

theorem cut_gap {Q : ℤ} (h : 100 ≤ Q) {i j : Slot} (e : i < j) :
    100*(cut Q j - cut Q i) ≥ Q := by
  have hh : index i+1 ≤ index j := by change i.val < j.val at e; unfold index; omega
  have ha := mul_le_mul_of_nonneg_right hh (by omega : 0 ≤ Q)
  rw [add_mul,one_mul] at ha
  unfold cut
  omega

theorem paint_zero (Q C u : ℤ) (j : Slot) : paint Q C u j = 0 ↔ strip Q C u j := by
  rw [paint]
  split_ifs <;> simp_all <;> decide

variable {Q C u v : ℤ}

theorem shifted {i : Slot} (h : paint Q C u i ≠ paint Q C v i)
    (huv : u ≤ v) :
    (u < width C i ∧ width C i ≤ v) ∨
    (u < cut Q i ∧ cut Q i ≤ v) ∨
    (u < Q - width C i ∧ Q - width C i ≤ v) := by
  unfold paint strip at h
  split_ifs at h <;> first | contradiction | omega

theorem small_le {i j : Slot} (e : i < j) (hc : 0 < C) (hq : 1000*C ≤ Q)
    (a : u ≤ v) (b : v-u ≤ C)
    (hi : paint Q C u i ≠ paint Q C v i) (hj : paint Q C u j ≠ paint Q C v j) :
    False := by
  have h : 100 ≤ Q := by omega
  have := cut_gap h e
  have := width_gap hc.le e
  obtain ⟨_,wi⟩ := widths hc.le i
  obtain ⟨_,wj⟩ := widths hc.le j
  obtain ⟨ci,ci'⟩ := cuts h i
  obtain ⟨cj,cj'⟩ := cuts h j
  rcases shifted hi a with x | x | x <;> rcases shifted hj a with y | y | y <;> omega


def ink (g : Gauge) := univ.filter fun i => g i ≠ 0

@[simp] theorem mem_ink {g : Gauge} {i : Slot} : i ∈ ink g ↔ g i ≠ 0 := by simp [ink]

@[simp] theorem mem_change {i : Slot} : i ∈ ink (paint Q C v - paint Q C u) ↔
    paint Q C u i ≠ paint Q C v i := by rw [mem_ink,Pi.sub_apply,sub_ne_zero,ne_comm]

theorem ink_triangle (a b : Gauge) : (ink (a+b)).card ≤ (ink a).card + (ink b).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro j hj
  simp only [mem_ink,mem_union,Pi.add_apply] at hj ⊢
  by_contra! h
  exact hj (by rw [h.1,h.2,add_zero])

theorem small (hc : 0 < C) (hq : 1000*C ≤ Q) (h : |v-u| ≤ C) :
    (ink (paint Q C v - paint Q C u)).card ≤ 1 := by
  have := le_abs_self (v-u)
  have := neg_le_abs (v-u)
  apply card_le_one.mpr
  have hn (i j : Slot) (hi : paint Q C u i ≠ paint Q C v i)
      (hj : paint Q C u j ≠ paint Q C v j) (e : i < j) : False := by
    rcases le_total u v with huv|huv
    · exact small_le e hc hq huv (by omega) hi hj
    exact small_le e hc hq huv (by omega) (Ne.symm hi) (Ne.symm hj)
  intro i hi j hj
  rw [mem_change] at hi hj
  exact le_antisymm (not_lt.mp (hn j i hj hi)) (not_lt.mp (hn i j hi hj))

theorem interior (h : 100*|v-u| < Q) (hq : 100 ≤ Q)
    (hu : ∀ i, ¬ strip Q C u i) (hv : ∀ i, ¬ strip Q C v i) :
    (ink (paint Q C v - paint Q C u)).card ≤ 1 := by
  have := le_abs_self (v-u)
  have := neg_le_abs (v-u)
  apply card_le_one.mpr
  have hn (i j : Slot) (hi : paint Q C u i ≠ paint Q C v i)
      (hj : paint Q C u j ≠ paint Q C v j) (e : i < j) : False := by
    have he := cut_gap hq e
    rw [paint,paint,ite_eq_right (hu i),ite_eq_right (hv i)] at hi
    rw [paint,paint,ite_eq_right (hu j),ite_eq_right (hv j)] at hj
    split_ifs at hi hj <;> first | contradiction | omega
  intro i hi j hj
  rw [mem_change] at hi hj
  exact le_antisymm (not_lt.mp (hn j i hj hi)) (not_lt.mp (hn i j hi hj))

theorem ink_all {g : Gauge} (h : ∀ i, g i ≠ 0) : (ink g).card = 10 := by
  simp [ink,h,Slot]

end Katznelson.Carry
end
end

/-! ## Katznelson.CarryJump -/

/-! The input to a jump includes the incoming unit. Carry −1 and carry +1 are both handled. -/
section
noncomputable section
namespace Katznelson.Carry
open Finset

structure Jump where
  q : ℤ
  u : ℤ
  v : ℤ
  e : ℤ
  carry : ℤ
  ux : 0 ≤ u
  uy : u < q
  vx : 0 ≤ v
  vy : v < q
  add : v + carry*q = u+e
  size : 100*|e| < q

namespace Jump
variable (x : Jump)

def delta (C : ℤ) : Gauge := paint x.q C x.v - paint x.q C x.u
theorem options : x.carry = -1 ∨ x.carry = 0 ∨ x.carry = 1 := by
  have hx := x.add
  have hs := x.size
  have := le_abs_self x.e
  have := neg_le_abs x.e
  have := x.ux
  have := x.uy
  have := x.vx
  have := x.vy
  by_contra! h
  rcases (show x.carry ≤ -2 ∨ 2 ≤ x.carry by omega) with w|w
  · have := mul_le_mul_of_nonneg_right w (show 0 ≤ x.q by omega)
    omega
  have := mul_le_mul_of_nonneg_right w (show 0 ≤ x.q by omega)
  omega

theorem straight (h : x.carry = 0) : x.v - x.u = x.e := by
  have := x.add
  rw [h,zero_mul,add_zero] at this
  omega

theorem wrap_small {C : ℤ} (hc : 0 < C) (h : |x.e| ≤ C) (w : x.carry ≠ 0) :
    x.delta C = 0 := by
  funext i
  have hw := (widths hc.le i).1
  have eq := x.add
  have h₁ := x.ux
  have h₂ := x.uy
  have h₃ := x.vx
  have h₄ := x.vy
  rw [abs_le] at h
  have he : strip x.q C x.u i ∧ strip x.q C x.v i := by
    unfold strip
    rcases x.options with r|r|r <;> rw [r] at eq <;> simp only [neg_mul,one_mul,zero_mul] at eq <;> omega
  simp [delta,paint,he.1,he.2]

theorem small_jump {C : ℤ} (hc : 0 < C) (hq : 1000*C ≤ x.q) (h : |x.e| ≤ C) :
    (ink (x.delta C)).card ≤ 1 := by
  by_cases hn : x.carry = 0
  · exact small hc hq (by rw [x.straight hn]; exact h)
  simp [x.wrap_small hc h hn,ink]

theorem broad {C : ℤ} (hc : 0 < C) (hs : 1000*C ≤ x.q) (hp : 20*C < |x.e|)
    (h : (ink (x.delta C)).card < 10) : x.carry = 0 := by
  by_contra hw
  refine h.ne (ink_all fun i => ?_)
  have hi := x.add
  have hz := x.size
  have := x.ux
  have := x.uy
  have := x.vx
  have := x.vy
  have := le_abs_self x.e
  have := neg_le_abs x.e
  have he : x.e = |x.e| ∨ x.e = -|x.e| := by
    rcases le_total 0 x.e with u|u
    · exact Or.inl (abs_of_nonneg u).symm
    rw [abs_of_nonpos u,neg_neg]
    exact Or.inr rfl
  obtain ⟨hw₁,hw₂⟩ := widths hc.le i
  obtain ⟨hi₁,hi₂⟩ := cuts (by omega : 100 ≤ x.q) i
  rcases x.options with r|r|r <;> rw [r] at hi <;>
    simp only [neg_mul,one_mul,zero_mul] at hi
  all_goals
    unfold delta
    rw [Pi.sub_apply,sub_ne_zero]
    unfold paint strip
    split_ifs <;> first | decide | omega


theorem clean {C : ℤ} (hc : 0 < C) (hs : 1000*C ≤ x.q) (hp : 20*C < |x.e|)
    (h : (ink (x.delta C)).card < 10) :
    C ≤ x.u ∧ x.u < x.q-C ∧ C ≤ x.v ∧ x.v < x.q-C := by
  have hw := x.straight (x.broad hc hs hp h)
  have hz := x.size
  have := x.ux
  have := x.uy
  have := x.vx
  have := x.vy
  have := le_abs_self x.e
  have := neg_le_abs x.e
  have he : x.e = |x.e| ∨ x.e = -|x.e| := by
    rcases le_total 0 x.e with u|u
    · exact Or.inl (abs_of_nonneg u).symm
    rw [abs_of_nonpos u,neg_neg]
    exact Or.inr rfl
  by_contra! bad
  refine h.ne (ink_all fun i => ?_)
  obtain ⟨hw₁,hw₂⟩ := widths hc.le i
  unfold delta
  rw [Pi.sub_apply,sub_ne_zero]
  intro e
  have he' := (paint_zero x.q C x.v i).symm.trans
    ((show paint x.q C x.v i = 0 ↔ paint x.q C x.u i = 0 by rw [e]).trans
      (paint_zero x.q C x.u i))
  unfold strip at he'
  omega

end Jump

end Katznelson.Carry
end
end

/-! ## Katznelson.CarryPair -/

/-! No cancellation at the two low scales, regardless of the order or relative signs of the two changes. -/
section
noncomputable section
namespace Katznelson.Carry
open Finset

theorem no_cover (a b c : Gauge) (e : a+b+c = 0) (h : (ink b).card ≤ 1)
    (hc : (ink c).card ≤ 4) : (ink a).card < 10 := by
  have ha : a = -(b+c) := eq_neg_of_add_eq_zero_left (by rwa [← add_assoc])
  have hn : ink (-(b+c)) = ink (b+c) := by ext i; simp only [mem_ink,Pi.neg_apply,neg_ne_zero]
  rw [ha,hn]
  exact (ink_triangle b c).trans_lt (by omega)

theorem solo {x : Jump} {C : ℤ} (hc : 0 < C) (hs : 1000*C ≤ x.q)
    (hp : 20*C < |x.e|) (c : Gauge) (hz : (ink c).card ≤ 4)
    (he : x.delta C+c = 0) : x.carry = 0 :=
  x.broad hc hs hp (no_cover _ 0 c (by simpa using he) (by simp [ink]) hz)

structure Address where
  move : Jump
  lo : ℤ
  hi : ℤ
  positive : 0 < lo
  gap : 10*lo ≤ hi
  huge : 1000*hi ≤ move.q

def Address.light (x : Address) := 20*x.lo < |x.move.e| ∧ |x.move.e| ≤ x.hi
def Address.heavy (x : Address) := 20*x.hi < |x.move.e|

theorem Address.pos (x : Address) : 0 < x.hi := by
  have := x.positive
  have := x.gap
  omega

theorem low_pair (x y : Address) (hx : x.light) (hy : y.heavy) (s t : Gauge)
    (hs : (ink s).card ≤ 4) (ht : (ink t).card ≤ 4)
    (es : x.move.delta x.lo + y.move.delta y.lo + s = 0)
    (et : x.move.delta x.hi + y.move.delta y.hi + t = 0) :
    x.move.carry = 0 ∧ y.move.carry = 0 := by
  have h := no_cover (y.move.delta y.hi) (x.move.delta x.hi) t
    (by rwa [add_comm _ (x.move.delta _)]) (x.move.small_jump x.pos x.huge hx.2) ht
  have ey := y.move.broad y.pos y.huge hy h
  obtain ⟨a,b,c,d⟩ := y.move.clean y.pos y.huge hy h
  have il : (ink (y.move.delta y.lo)).card ≤ 1 := by
    have := y.huge
    have := y.pos
    refine interior (by rw [y.move.straight ey]; exact y.move.size) (by omega) ?_ ?_
    · intro i
      have := (widths y.positive.le i).2.trans y.gap
      unfold strip
      omega
    intro i
    have := (widths y.positive.le i).2.trans y.gap
    unfold strip
    omega
  have := x.gap
  have := x.huge
  have := x.positive
  exact ⟨x.move.broad x.positive (by omega) hx.1 (no_cover _ _ _ es il hs),ey⟩

end Katznelson.Carry
end
end

/-! ## Katznelson.CarryDials -/

/-! Step behavior for the low, structural and randomizing digits. -/
section
noncomputable section
namespace Katznelson.Carry
open Finset

abbrev Zone := Bool × Bool
abbrev Tags := Zone → Gauge

def Quiet (q : ℤ) (f : ℤ → Tags) : Prop :=
  ∀ x : Jump, x.q = q → |x.e| ≤ 1 →
    (x.carry ≠ 0 → f x.v = f x.u) ∧
    ∀ z, (ink (f x.v z - f x.u z)).card ≤ 1

def highTag (q : ℤ) (b : Bool) (u : ℤ) : Tags :=
  fun z => if z = (true,b) then paint q 2 u else 0

def lowTag (q lo hi : ℤ) (u : ℤ) : Tags :=
  fun z => if z.1 then 0 else paint q (if z.2 then hi else lo) u

theorem quiet_high {q : ℤ} (h : 2000 ≤ q) (b : Bool) : Quiet q (highTag q b) := by
  rintro x rfl e
  constructor
  · intro w
    have eq := sub_eq_zero.mp (x.wrap_small (C:=2) (by decide) (by omega) w)
    funext z
    simp only [highTag,eq]
  intro z
  unfold highTag
  split
  · exact x.small_jump (by decide) h (by omega)
  simp [ink]

theorem quiet_low {q lo hi : ℤ} (l : 0 < lo) (h : lo ≤ hi) (e : 1000*hi ≤ q) :
    Quiet q (lowTag q lo hi) := by
  rintro x rfl he
  constructor
  · intro w
    funext z
    unfold lowTag
    split
    · rfl
    apply sub_eq_zero.mp
    exact x.wrap_small (by split <;> omega) (by split <;> omega) w
  intro z
  unfold lowTag
  split
  · simp [ink]
  exact x.small_jump (by split <;> omega) (by split <;> omega) (by split <;> omega)

theorem quiet_extra {q : ℤ} {f : ℤ → Tags} (h : f (q-1) = f 0)
    (step : ∀ i : ℤ, 0 ≤ i → i+1 < q → ∀ z, (ink (f (i+1) z - f i z)).card ≤ 1) :
    Quiet q f := by
  rintro x rfl he
  have a := x.add
  have := x.ux
  have := x.uy
  have := x.vx
  have := x.vy
  rw [abs_le] at he
  have hw : x.carry ≠ 0 → f x.v = f x.u := by
    intro w
    rcases x.options with r|r|r
    · rw [r,neg_mul,one_mul] at a
      rw [show x.u = 0 by omega,show x.v = x.q-1 by omega,h]
    · contradiction
    rw [r,one_mul] at a
    rw [show x.v = 0 by omega,show x.u = x.q-1 by omega,h]
  refine ⟨hw,fun z => ?_⟩
  by_cases hx : x.carry = 0
  · have b := x.straight hx
    rcases (show x.v = x.u ∨ x.v = x.u+1 ∨ x.u = x.v+1 by omega) with k|k|k
    · simp [k,ink]
    · rw [k]
      exact step _ x.ux (by omega) z
    rw [k,show ink (f x.v z - f (x.v+1) z) = ink (f (x.v+1) z - f x.v z) by
      ext; simp only [mem_ink,Pi.sub_apply,sub_ne_zero,ne_comm]]
    exact step _ x.vx (by omega) z
  simp [hw hx,ink]

end Katznelson.Carry
end
end

/-! ## Katznelson.CarryPulse -/

/-! A place carries a specified coefficient and a color function. The condition on a designated place must hold even with an incoming ±1. -/
section
noncomputable section
namespace Katznelson.Carry
open Finset

abbrev UnitCarry := {z : ℤ // |z| ≤ 1}
def clear : UnitCarry := ⟨0,by simp⟩

def Jump.out (x : Jump) : UnitCarry :=
  ⟨x.carry,by rw [abs_le]; have := x.options; omega⟩

def Valid (z : Zone) (x : Jump) (g : Tags) : Prop :=
  if z.1 then
    2000 ≤ x.q ∧ 40 < |x.e| ∧ g = highTag x.q z.2 x.v - highTag x.q z.2 x.u
  else
    ∃ d : Address, d.move = x ∧ (if z.2 then d.heavy else d.light) ∧
      g = lowTag x.q d.lo d.hi x.v - lowTag x.q d.lo d.hi x.u

structure Pulse where
  key : Zone
  x : Jump
  g : Tags
  good : Valid key x g

def taps (l : List Pulse) : Tags := (l.map Pulse.g).sum

def Keys (l : List Zone) : Prop :=
  (∃ b : Bool, l.Perm [(false,b),(true,b)]) ∨
    l.Perm [(false,false),(true,false),(false,true),(true,true)]

theorem taps_perm {l t : List Pulse} (e : l.Perm t) : taps l = taps t :=
  (e.map Pulse.g).sum_eq

def Charges (x : Jump) (f : ℤ → Tags) (op : Option Zone) : Prop :=
  ∀ z, op = some z → Valid z x (f x.v - f x.u)

structure Place where
  q : ℤ
  c : ℤ
  f : ℤ → Tags
  key : Option Zone
  small : 100*(|c|+1) < q
  quiet : Quiet q f
  idle : key = none → c = 0
  charges : ∀ x : Jump, x.q = q → |x.e - c| ≤ 1 → Charges x f key

namespace Place
variable (d : Place)

theorem pos : 0 < d.q := lt_of_le_of_lt (by positivity) d.small

def jump (a : ℤ) (i : UnitCarry) : Jump where
  q := d.q
  u := a%d.q
  v := (a+(d.c+i.val))%d.q
  e := d.c+i.val
  carry := (a+(d.c+i.val))/d.q - a/d.q
  ux := Int.emod_nonneg _ d.pos.ne'
  uy := Int.emod_lt_of_pos _ d.pos
  vx := Int.emod_nonneg _ d.pos.ne'
  vy := Int.emod_lt_of_pos _ d.pos
  add := by
    rw [Int.emod_def, Int.emod_def]
    ring
  size := lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add le_rfl i.property)) (by decide)) d.small

def pulse (a : ℤ) (i : UnitCarry) (z : Zone) (hz : d.key = some z) : Pulse :=
  ⟨z,d.jump a i,d.f (d.jump a i).v - d.f (d.jump a i).u,
    d.charges _ rfl (by simpa only [jump,add_sub_cancel_left] using i.property) z hz⟩

end Place

end Katznelson.Carry
end
end

/-! ## Katznelson.CarryOne -/

/-! Projection to the four shared gauges. The low and high places need not have the same radix. -/
section
noncomputable section
namespace Katznelson.Carry
open Finset

theorem Pulse.getHigh {a : Pulse} {b : Bool} (h : a.key = (true,b)) :
    2000 ≤ a.x.q ∧ 40 < |a.x.e| ∧ ∀ z, a.g z = if z = (true,b) then a.x.delta 2 else 0 := by
  have e := a.good
  simp only [h,Valid,ite_true] at e
  refine ⟨e.1,e.2.1,fun z => ?_⟩
  rw [e.2.2,Pi.sub_apply,highTag,highTag]
  split
  · rfl
  exact sub_self _

theorem Pulse.getLow {a : Pulse} {b : Bool} (h : a.key = (false,b)) :
    ∃ d : Address, d.move = a.x ∧ (if b then d.heavy else d.light) ∧
      (∀ c, a.g (true,c) = 0) ∧ a.g (false,false) = d.move.delta d.lo ∧
        a.g (false,true) = d.move.delta d.hi := by
  have e := a.good
  simp [h,Valid] at e
  obtain ⟨d,he,hl,hg⟩ := e
  refine ⟨d,he,hl,?_,?_,?_⟩
  · intro c
    simp [hg,lowTag]
  · rw [hg,he]
    rfl
  rw [hg,he]
  rfl

def Sparse (s : Tags) := ∀ z, (ink (s z)).card ≤ 4
def Stopped (l : List Pulse) := ∀ x ∈ l, x.x.carry = 0

theorem high_case (a : Pulse) (b : Bool) (h : a.key = (true,b)) (s : Tags) (hs : Sparse s)
    (e : a.g (true,b) + s (true,b) = 0) : a.x.carry = 0 := by
  obtain ⟨hq,hc,hf⟩ := Pulse.getHigh h
  rw [hf, ite_eq_left rfl] at e
  exact solo (by decide : (0:ℤ) < 2) hq hc _ (hs _) e

theorem one_record (l t : Pulse) (b : Bool) (hl : l.key = (false,b)) (ht : t.key = (true,b))
    (s : Tags) (hs : Sparse s) (e : taps [l,t] + s = 0) : Stopped [l,t] := by
  obtain ⟨d,hd,hw,hz,h₀,h₁⟩ := Pulse.getLow hl
  have E (z : Zone) : l.g z + t.g z + s z = 0 := by
    simpa [taps] using congrFun e z
  have eq : t.x.carry = 0 := high_case t b ht s hs (by simpa [hz] using E (true,b))
  have el : l.x.carry = 0 := by
    have et := (Pulse.getHigh ht).2.2
    rw [← hd]
    cases b
    · simp only [Bool.false_eq_true,ite_false] at hw
      have := d.positive
      have := d.gap
      have := d.huge
      apply solo d.positive (by omega) hw.1 _ (hs (false,false))
      simpa [et,h₀] using E (false,false)
    simp only [ite_true] at hw
    apply solo d.pos d.huge hw _ (hs (false,true))
    simpa [et,h₁] using E (false,true)
  simp [Stopped,el,eq]


theorem two_records (l t m v : Pulse)
    (hl : l.key = (false,false)) (ht : t.key = (true,false))
    (hm : m.key = (false,true)) (hv : v.key = (true,true))
    (s : Tags) (hs : Sparse s) (e : taps [l,t,m,v] + s = 0) :
    Stopped [l,t,m,v] := by
  obtain ⟨d,hd,hw,hz,h₀,h₁⟩ := Pulse.getLow hl
  obtain ⟨f,hf,hb,hi,g₀,g₁⟩ := Pulse.getLow hm
  have E (z : Zone) : l.g z + (t.g z + (m.g z + v.g z)) + s z = 0 := by
    simpa [taps] using congrFun e z
  have et := (Pulse.getHigh ht).2.2
  have ev := (Pulse.getHigh hv).2.2
  have eq : t.x.carry = 0 := high_case t _ ht s hs (by
    simpa [hz,hi,ev] using E (true,false))
  have eu : v.x.carry = 0 := high_case v _ hv s hs (by
    simpa [hz,hi,et] using E (true,true))
  have ej := low_pair d f (by simpa using hw) (by simpa using hb)
    _ _ (hs (false,false)) (hs (false,true))
    (by simpa [et,ev,h₀,g₀] using E (false,false))
    (by simpa [et,ev,h₁,g₁] using E (false,true))
  rw [hd,hf] at ej
  simp [Stopped,eq,eu,ej]

theorem head_key {l : List Pulse} {z : Zone} {t : List Zone} (h : (l.map Pulse.key).Perm (z::t)) :
    ∃ (p : Pulse) (u : List Pulse), p.key = z ∧ l.Perm (p::u) ∧ (u.map Pulse.key).Perm t := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (h.mem_iff.mpr (List.mem_cons_self ..))
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hp
  have e : (a++p::b).Perm (p::(a++b)) := List.perm_middle
  exact ⟨p,_,rfl,e,((e.map Pulse.key).symm.trans h).cons_inv⟩


theorem stopped_of_perm {l t : List Pulse} (h : l.Perm t) (e : Stopped t) : Stopped l :=
  fun x hx => e x (h.mem_iff.mp hx)

theorem stopped {l : List Pulse} (hk : Keys (l.map Pulse.key))
    (s : Tags) (hs : Sparse s) (e : taps l + s = 0) : Stopped l := by
  rcases hk with ⟨b,h⟩|h
  · obtain ⟨a,t,ha,p,h⟩ := head_key h
    obtain ⟨u,r,hu,q,h⟩ := head_key h
    have hr : r = [] := by simpa using h.length_eq
    subst r
    have eq := p.trans (q.cons a)
    rw [taps_perm eq] at e
    exact stopped_of_perm eq (one_record _ _ _ ha hu _ hs e)
  obtain ⟨a,t,ha,p,h⟩ := head_key h
  obtain ⟨b,t,hb,q,h⟩ := head_key h
  obtain ⟨c,t,hc,f,h⟩ := head_key h
  obtain ⟨d,r,hd,g,h⟩ := head_key h
  have hr : r = [] := by simpa using h.length_eq
  subst r
  have eq := p.trans ((q.trans ((f.trans (g.cons c)).cons b)).cons a)
  rw [taps_perm eq] at e
  exact stopped_of_perm eq (two_records _ _ _ _ ha hb hc hd _ hs e)

theorem Keys.length {l : List Zone} (h : Keys l) : l.length ≤ 4 := by
  rcases h with ⟨b,h⟩|h <;> rw [h.length_eq] <;> simp

end Katznelson.Carry
end
end

/-! ## Katznelson.CarryRoute -/

/-! Signed mixed radix arithmetic. The fee is paid only if a unit enters the current digit. -/
section
noncomputable section
namespace Katznelson.Carry
open Finset

def displacement : List Place → ℤ
  | [] => 0
  | d::l => d.c + d.q * displacement l

def total : List Place → ℤ → Tags
  | [],_ => 0
  | d::l,a => d.f (a % d.q) + total l (a / d.q)

def Direct : List Place → ℤ → Prop
  | [],_ => True
  | d::l,a => (a+displacement (d::l))%d.q = a%d.q + d.c ∧
    (a+displacement (d::l))/d.q = a/d.q + displacement l ∧ Direct l (a/d.q)

theorem Place.move (d : Place) (l : List Place) (a : ℤ) (i : UnitCarry) :
    (a + displacement (d::l) + i.val)%d.q = (d.jump a i).v ∧
    (a + displacement (d::l) + i.val)/d.q =
      a/d.q + displacement l + (d.jump a i).carry := by
  have he : a + displacement (d::l) + i.val = a+(d.c+i.val)+d.q*displacement l := by
    rw [displacement]
    ring
  rw [he, Int.add_mul_emod_self_left,Int.add_mul_ediv_left _ _ d.pos.ne']
  constructor
  · rfl
  unfold jump
  dsimp
  ring

theorem Place.direct (d : Place) (l : List Place) (a : ℤ)
    (h : (d.jump a clear).carry = 0) (e : Direct l (a/d.q)) : Direct (d::l) a := by
  obtain ⟨h₁,h₂⟩ := d.move l a clear
  rw [h,add_zero] at h₂
  have he := (d.jump a clear).straight h
  simp only [clear,add_zero] at h₁ h₂
  refine ⟨?_,h₂,e⟩
  rw [h₁,← sub_eq_iff_eq_add']
  simpa only [Place.jump,clear,add_zero] using he

def fee (i : UnitCarry) : ℕ := if i.val = 0 then 0 else 1
theorem fee_le (i : UnitCarry) : fee i ≤ 1 := by unfold fee; split <;> decide

theorem idle_cost (d : Place) (a : ℤ) (i : UnitCarry) (h : d.key = none) (z : Zone) :
    (ink (d.f (d.jump a i).v z - d.f (d.jump a i).u z)).card + fee (d.jump a i).out ≤
      fee i := by
  obtain ⟨hw,hs⟩ := d.quiet (d.jump a i) rfl (by
    simpa only [Place.jump,d.idle h,zero_add] using i.property)
  by_cases hi : i.val = 0
  · simp [fee,Jump.out,Place.jump,d.idle h,hi,ink]
  rw [show fee i = 1 by simp [fee,hi]]
  by_cases he : (d.jump a i).carry = 0
  · simpa only [fee,Jump.out,he,ite_true,add_zero] using hs z
  simp [hw he,ink,fee,Jump.out,he]


theorem account (l : List Place) (a : ℤ) (i : UnitCarry) :
    ∃ (t : List Pulse) (s : Tags), t.map Pulse.key = l.filterMap Place.key ∧
      (∀ z, (ink (s z)).card ≤ t.length + fee i) ∧
      total l (a+displacement l+i.val) - total l a = taps t + s ∧
      (Stopped t → i = clear → Direct l a) := by
  induction l generalizing a i with
  | nil => exact ⟨[],0,rfl,by simp [ink],by simp [total,taps],fun _ _ => trivial⟩
  | cons d l ih =>
    obtain ⟨t,s,hk,hs,ht,hb⟩ := ih (a/d.q) (d.jump a i).out
    have E : total (d::l) (a+displacement (d::l)+i.val) - total (d::l) a =
        (d.f (d.jump a i).v - d.f (d.jump a i).u) + (taps t + s) := by
      rw [total,total,(d.move l a i).1,(d.move l a i).2,← ht]
      change _ - _ = (d.f _ - d.f (a % d.q)) +
        (total l (a / d.q + displacement l + (d.jump a i).carry) - _)
      abel
    cases h : d.key with
    | none =>
      refine ⟨t,d.f (d.jump a i).v - d.f (d.jump a i).u + s,
        by simp [h,hk],?_,by rw [E]; abel,?_⟩
      · intro z
        rw [Pi.add_apply,Pi.sub_apply]
        have := idle_cost d a i h z
        exact (ink_triangle _ _).trans (by have := hs z; omega)
      intro stopped hi
      subst i
      have he : (d.jump a clear).carry = 0 := by simp [Place.jump,clear,d.idle h]
      exact d.direct l a he (hb stopped (Subtype.ext he))
    | some z =>
      refine ⟨d.pulse a i z h::t,s,by simp [h,hk,Place.pulse],?_,?_,?_⟩
      · intro j
        have := fee_le (d.jump a i).out
        rw [List.length_cons]
        exact (hs j).trans (by omega)
      · rw [E]
        simp only [taps,List.map_cons,List.sum_cons,Place.pulse,add_assoc]
      intro stopped hi
      subst i
      have he : (d.jump a clear).carry = 0 := stopped _ (List.mem_cons_self ..)
      apply d.direct l _ he
      exact hb (fun x hx => stopped x (List.mem_cons_of_mem _ hx)) (Subtype.ext he)

/-- Lemma 10.1. The entries of the list are ordered from least
significant to most significant. Unintended places are included. -/
theorem carry_test (l : List Place) (h : Keys (l.filterMap Place.key))
    (a : ℤ) (e : total l (a+displacement l) = total l a) : Direct l a := by
  obtain ⟨t,s,hk,hs,ht,hb⟩ := account l a clear
  rw [← hk] at h
  have he : taps t+s = 0 := by
    rw [← ht]
    simp only [clear,add_zero,e,sub_self]
  apply hb _ rfl
  apply stopped h _ _ he
  intro z
  have hl : t.length ≤ 4 := by simpa using h.length
  exact (hs z).trans (show t.length + fee clear ≤ 4 by
    simpa [fee,clear] using hl)

end Katznelson.Carry
end
end

/-! ## Katznelson.CarryPlaces -/

/-! Instantiate the carry test with raw digit parameters. In the two low rows lo and hi are three times the corresponding strip bases. -/
section
noncomputable section
namespace Katznelson.Carry
open Finset

def idle (q : ℤ) (f : ℤ → Tags) (h : 100 < q) (e : Quiet q f) : Place where
  q := q
  f := f
  c := 0
  key := none
  small := by simpa using h
  quiet := e
  idle _ := rfl
  charges _ _ _ _ hz := by contradiction

theorem effective {e c : ℤ} (h : |e-c| ≤ 1) : |c|-1 ≤ |e| ∧ |e| ≤ |c|+1 := by
  have := abs_sub_abs_le_abs_sub e c
  have hi := abs_sub_abs_le_abs_sub c e
  rw [abs_sub_comm c e] at hi
  omega

def high (q c : ℤ) (b : Bool) (hc : 128 ≤ |c|) (hs : 100*(|c|+1) < q) : Place where
  q := q
  f := highTag q b
  c := c
  key := some (true,b)
  small := hs
  quiet := quiet_high (by omega) b
  idle h := by contradiction
  charges := by
    rintro x rfl h z hz
    cases hz
    exact ⟨by omega, by have := effective h; omega, rfl⟩

def low (q lo hi c : ℤ) (b : Bool) (hl : 0 < lo) (hg : 10*lo ≤ hi)
    (hq : 1000*hi ≤ q) (hs : 100*(|c|+1) < q)
    (hc : if b then 20*hi+1 < |c| else 20*lo+1 < |c| ∧ |c|+1 ≤ hi) : Place where
  q := q
  f := lowTag q lo hi
  c := c
  key := some (false,b)
  small := hs
  quiet := quiet_low hl (by omega) hq
  idle h := by contradiction
  charges := by
    rintro x rfl h z hz
    cases hz
    let d : Address := ⟨x,lo,hi,hl,hg,hq⟩
    refine ⟨d,rfl,?_,rfl⟩
    have := effective h
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Address.light,Address.heavy,d]
      at hc ⊢ <;> omega

end Katznelson.Carry
end
end

/-! ## Katznelson.CarryCuts -/

/-! The at most 60 low thresholds and the end of the digit. Cost ≤ 61M, even without an additive rounding allowance. -/
section
noncomputable section
namespace Katznelson.Carry
open Finset

abbrev Cuts := Option (Bool × Slot × Fin 3)

def threshold (q lo hi : ℤ) : Cuts → ℤ
  | none => q
  | some (b,j,r) =>
    let w := width (if b then hi else lo) j
    if r.val = 0 then w else if r.val = 1 then cut q j else q-w

def zone (q lo hi : ℤ) (M : ℕ) : Finset ℤ :=
  univ.image (fun u : Cuts × Fin M => threshold q lo hi u.1 - (u.2.val : ℤ) - 1)

theorem zone_size (q lo hi : ℤ) (M : ℕ) :
    (zone q lo hi M).card ≤ 61*M := by
  exact card_image_le.trans (by simp [Cuts,Slot])

theorem clear_zone {q lo hi u : ℤ} {M : ℕ} (hu : u < q) (h : u ∉ zone q lo hi M) :
    u + M < q ∧ lowTag q lo hi (u+M) = lowTag q lo hi u := by
  have avoid (z : Cuts) (a : u < threshold q lo hi z) (b : threshold q lo hi z ≤ u+M) :
      False := by
    let i : Fin M := ⟨(threshold q lo hi z-u-1).toNat,by omega⟩
    apply h
    unfold zone
    rw [mem_image]
    refine ⟨(z,i),?_,?_⟩
    · simp only [mem_univ]
    change threshold q lo hi z - (i.val:ℤ) - 1 = u
    dsimp [i]; omega
  refine ⟨lt_of_not_ge (fun e => avoid none hu e),?_⟩
  funext ⟨b,c⟩ j
  cases b
  · change paint q (if c then hi else lo) (u+M) j = paint q (if c then hi else lo) u j
    by_contra he
    rcases shifted (Ne.symm he) (by omega) with r|r|r
    · exact avoid (some (c,j,0)) r.1 r.2
    · exact avoid (some (c,j,1)) r.1 r.2
    exact avoid (some (c,j,2)) r.1 r.2
  rfl

end Katznelson.Carry
end
end

/-! ## Katznelson.ReadData -/

/-! The strong and weak tests of Section 13. The read field concerns a *single* step away from all the cuts. -/
section
noncomputable section
namespace Katznelson.Reading
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

variable {X : Type} [TopologicalSpace X] {T : System X} {D : Archive} {L : ℕ → ℕ}
abbrev Code := Bool → ZMod 5
def unit (a : Bool) : Code := fun b => if a = b then 1 else 0

theorem unit_inj : Function.Injective unit := by
  intro a b e
  by_contra h
  have he := congrFun e b
  simp [unit,h] at he
  exact (by decide : (0 : ZMod 5) ≠ 1) he

structure Lens (X : Type) [TopologicalSpace X] where
  J : X → ℕ
  Z : X → Code
  closed : ∀ a, IsClosed {w : X × X | J w.1 = J w.2 ∧ Z w.2 - Z w.1 = unit a}
  loose : ∀ a, IsClosed {w : X × X | J w.1 = J w.2 → Z w.2 - Z w.1 = unit a}

namespace Lens
variable (P : Lens X)

def test (a : Bool) := {w : X × X | P.J w.1 = P.J w.2 ∧ P.Z w.2 - P.Z w.1 = unit a}
def safe (a : Bool) := {w : X × X | P.J w.1 = P.J w.2 → P.Z w.2 - P.Z w.1 = unit a}

def Rule (D : Archive) (T : System X) :=
  ∀ r ∈ D.records, ∀ x, (x,T r.d x) ∈ P.safe r.bit

theorem in_safe (r : P.Rule D T) (k : ℕ) (a : Bool) : D.relation T k a ⊆ P.safe a := by
  have h : D.powers T k a 0 ⊆ P.safe a := by
    rintro ⟨x,y⟩ ⟨d,⟨p,hp,_,rfl,_,rfl⟩,h⟩
    change T p.d x = y at h
    rw [← h]
    exact r _ hp x
  exact (iInter_subset _ 0).trans (closure_minimal h (P.loose a))

end Lens

structure Reader (P : Lens X) (T : System X) (D : Archive) (L : ℕ → ℕ) where
  b : ℕ → X → Profile
  w : ℕ → X → ℤ
  V : ℕ → ℕ
  M : ℕ → ℕ
  lo : ℕ → ℤ
  hi : ℕ → ℤ
  lt : ∀ i x, w i x < V i
  rare : Tendsto (fun i => (M i : ℝ≥0∞) / V i) atTop (𝓝 0)
  read : ∀ i x, w i x + M i < V i →
    Carry.lowTag (V i) (lo i) (hi i) (w i x + M i) =
      Carry.lowTag (V i) (lo i) (hi i) (w i x) →
    (x,T (L i) x) ∈ P.test (b i x (D.question i))

end Katznelson.Reading
end
end

/-! ## Katznelson.ReadEstimate -/

/-! Union bound for the strong reading test at every lag. -/
section
noncomputable section
namespace Katznelson.Reading
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetrizableSpace X] {P : Lens X} {T : System X} {D : Archive} {L : ℕ → ℕ}

namespace Reader
variable (W : Reader P T D L)

def Uniform (μ : ProbabilityMeasure X) :=
  ∀ i z, (μ : Measure X) {x | W.w i x = z} ≤ (W.V i : ℝ≥0∞)⁻¹

def Follows (μ : ProbabilityMeasure X) (p : Profile) :=
  Tendsto (fun i => (μ : Measure X) {x | W.b i x ≠ p}) atTop (𝓝 0)

omit [BorelSpace X] [MetrizableSpace X] in
theorem budget {μ : ProbabilityMeasure X} (h : W.Uniform μ) (i : ℕ) (z : Finset ℤ)
    (hz : z.card ≤ 61*W.M i) :
    (μ : Measure X) {x | W.w i x ∈ z} ≤ 61 * ((W.M i : ℝ≥0∞) / W.V i) := by
  refine le_trans (b := ∑ _t ∈ z, (W.V i : ℝ≥0∞)⁻¹) ?_ ?_
  · refine (measure_mono ?_).trans ((measure_biUnion_finset_le z
      (fun t => {x | W.w i x = t})).trans (Finset.sum_le_sum (fun t _ => h i t)))
    intro x hx
    exact mem_iUnion₂.mpr ⟨W.w i x,hx,rfl⟩
  rw [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,← mul_assoc]
  exact mul_le_mul_left (show (z.card:ℝ≥0∞) ≤ 61 * W.M i by exact_mod_cast hz) _

omit [BorelSpace X] [MetrizableSpace X] in
theorem lost {μ : ProbabilityMeasure X} (h : W.Uniform μ) (i : ℕ) :
    (μ : Measure X) {x | W.w i x ∈ Carry.zone (W.V i) (W.lo i) (W.hi i) (W.M i)} ≤
      61 * ((W.M i : ℝ≥0∞) / W.V i) := by
  exact W.budget h i _ (Carry.zone_size (W.V i) (W.lo i) (W.hi i) (W.M i))

variable [CompactSpace X]

theorem bound {μ : ProbabilityMeasure X} (h : W.Uniform μ) (i : ℕ) (p : Profile) :
    (graphLaw T μ (L i) : Measure (X × X)) (P.test (p (D.question i)))ᶜ ≤
      61 * ((W.M i : ℝ≥0∞) / W.V i) + (μ : Measure X) {x | W.b i x ≠ p} := by
  have hmap : Continuous (fun x => (x,T (L i) x)) := continuous_id.prodMk (T.cont _)
  have hm : MeasurableSet (P.test (p (D.question i)))ᶜ := (P.closed _).measurableSet.compl
  rw [graphLaw, μ.map_apply' hmap.measurable.aemeasurable hm]
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add (W.lost h i) le_rfl))
  intro x hx
  by_contra hv
  simp only [mem_union,mem_ofPred_eq,not_or] at hv
  obtain ⟨hz,he⟩ := hv
  have hp : W.b i x = p := not_not.mp he
  obtain ⟨ha,hb⟩ := Carry.clear_zone (lo:=W.lo i) (hi:=W.hi i) (M:=W.M i) (W.lt i x) hz
  exact hx (by rw [← hp]; exact W.read i x ha hb)


theorem failure_zero {μ : ProbabilityMeasure X} (h : W.Uniform μ) {p : Profile}
    (hp : W.Follows μ p) :
    Tendsto (fun i => (graphLaw T μ (L i) : Measure (X × X)) (P.test (p (D.question i)))ᶜ)
      atTop (𝓝 0) := by
  have hm : Tendsto (fun i => 61 * ((W.M i : ℝ≥0∞) / W.V i)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a:=61) W.rare (Or.inr (by finiteness))
  have hu := hm.add hp
  rw [zero_add] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => zero_le) (fun i => W.bound h i p)

/-- Lemma 13.1: the mass tends to 1, with the answer changing with i. -/
theorem read_limit {μ : ProbabilityMeasure X} (h : W.Uniform μ) {p : Profile}
    (hp : W.Follows μ p) :
    Tendsto (fun i => (graphLaw T μ (L i) : Measure (X × X)) (P.test (p (D.question i))))
      atTop (𝓝 1) := by
  have e := (ENNReal.tendsto_sub (a:=1) (b:=0) (Or.inl ENNReal.one_ne_top)).comp
    (tendsto_const_nhds.prodMk_nhds (W.failure_zero h hp))
  rw [tsub_zero] at e
  apply e.congr'
  filter_upwards with i
  simp only [Function.comp_apply]
  have hm : MeasurableSet (P.test (p (D.question i)))ᶜ := (P.closed _).measurableSet.compl
  rw [← prob_compl_eq_one_sub hm,compl_compl]


theorem identify {μ : ProbabilityMeasure X} (h : W.Uniform μ) {p q : Profile}
    (hp : W.Follows μ p) (hq : Carries D T L q μ)
    (hr : D.Repeats) (rule : P.Rule D T) : q = p := by
  funext k
  obtain ⟨φ,hφ,hk,ν,hw⟩ := graph_cluster hr T μ L k
  have hu : Tendsto (fun n => (graphLaw T μ (L (φ n)) : Measure (X × X))
      (P.test (p k))ᶜ) atTop (𝓝 0) := by
    apply ((W.failure_zero h hp).comp hφ).congr'
    filter_upwards [hk] with n hn
    simp only [Function.comp_apply,hn]
  have hz : (ν : Measure (X × X)) (P.test (p k))ᶜ = 0 :=
    nonpos_iff_eq_zero.mp ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw
      (P.closed (p k)).isOpen_compl).trans hu.liminf_eq.le)
  have hb : ∀ᵐ z ∂(ν : Measure (X × X)), z ∈ P.test (p k) := hz
  obtain ⟨z,hz,hz'⟩ := ((hq k φ hφ hk ν hw).and hb).exists
  exact unit_inj (((P.in_safe rule k (q k) hz) hz'.1).symm.trans hz'.2)

end Reader

end Katznelson.Reading
end
end

/-! ## Katznelson.ReadClosed -/

/-! The full-profile error bounds form a closed condition. This avoids choosing different exceptional sets for different weak limits. -/
section
noncomputable section
namespace Katznelson.Reading
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

def initial (n : ℕ) (p : Profile) := fun j : Fin n => p j.val

theorem initial_cont (n : ℕ) : Continuous (initial n) :=
  continuous_pi fun i => continuous_apply i.val

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetrizableSpace X]

def track (b : X → Profile) (v : ℝ≥0∞) : Set (Profile × ProbabilityMeasure X) :=
  {p | (p.2 : Measure X) {x | b x ≠ p.1} ≤ v}

omit [TopologicalSpace X] [BorelSpace X] [MetrizableSpace X] in
theorem track_eq (b : X → Profile) (v : ℝ≥0∞) :
    track b v = ⋂ n : ℕ, ⋂ u : Fin n → Bool,
      {p | initial n p.1 ≠ u} ∪
      {p | (p.2 : Measure X) {x | initial n (b x) ≠ u} ≤ v} := by
  ext y
  constructor
  · intro h
    refine mem_iInter₂.mpr fun n u => ?_
    by_cases he : initial n y.1 = u
    · right
      subst u
      refine (measure_mono ?_).trans h
      intro x hx hf
      exact hx (congrArg _ hf)
    exact Or.inl he
  intro h
  let U (n : ℕ) := {x | initial n (b x) ≠ initial n y.1}
  have mono : Monotone U := by
    intro i j hij x hx he
    apply hx
    funext k
    exact congrFun he (Fin.castLE hij k)
  have eq : {x | b x ≠ y.1} = ⋃ n, U n := by
    ext x
    refine ⟨fun hn => ?_,fun h' he => ?_⟩
    · by_contra hx
      apply hn
      funext k
      have hq : initial (k+1) (b x) = initial (k+1) y.1 :=
        Classical.byContradiction fun e => hx (mem_iUnion.mpr ⟨k+1,e⟩)
      exact congrFun hq ⟨k,by omega⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp h'
    exact hn (congrArg _ he)
  change (y.2 : Measure X) {x | b x ≠ y.1} ≤ v
  rw [eq,mono.measure_iUnion]
  exact iSup_le fun n => (mem_iInter₂.mp h n (initial n y.1)).resolve_left (fun ne => ne rfl)

theorem track_closed {b : X → Profile} (hb : Continuous b) (v : ℝ≥0∞) :
    IsClosed (track b v) := by
  rw [track_eq]
  apply isClosed_iInter
  intro n
  apply isClosed_iInter
  intro u
  have hc : IsClosed {p : Profile × ProbabilityMeasure X | initial n p.1 ≠ u} :=
    (isClosed_discrete {u}ᶜ).preimage ((initial_cont n).comp continuous_fst)
  have ho : IsOpen {x | initial n (b x) ≠ u} :=
    (isClosed_singleton (x:=u)).isOpen_compl.preimage ((initial_cont n).comp hb)
  exact hc.union (((law_lsc ho).isClosed_preimage v).preimage continuous_snd)

end Katznelson.Reading
end
end

/-! ## Katznelson.ReadFactor -/

/-! The record profile passes to every continuous factor. A limit downstairs is first lifted along a further subsequence. -/
section
noncomputable section
namespace Katznelson.Reading
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {T : System X} {S : System Y}
    {D : Archive} {L : ℕ → ℕ} {p : Profile}

def pair (π : Factor T S) := Prod.map π.f π.f

theorem relation_map (π : Factor T S) (k : ℕ) (a : Bool) :
    MapsTo (pair π) (D.relation T k a) (D.relation S k a) := by
  intro z hz
  apply mem_iInter.mpr
  intro u
  have h : MapsTo (pair π) (D.powers T k a u) (D.powers S k a u) := by
    rintro ⟨x,y⟩ ⟨d,hd,he⟩
    change T d x = y at he
    exact ⟨_,hd,(π.intertwine d x).symm.trans (congrArg π.f he)⟩
  exact h.closure (π.cont.prodMap π.cont) (mem_iInter.mp hz u)

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [MetrizableSpace X]
    [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [MetrizableSpace Y]

theorem graph_map (π : Factor T S) (μ : ProbabilityMeasure X) (n : ℕ) :
    (graphLaw T μ n).map (pair π) = graphLaw S (μ.map π.f) n := by
  apply ProbabilityMeasure.toMeasure_injective
  have hT : Continuous (fun x => (x,T n x)) := continuous_id.prodMk (T.cont _)
  have hS : Continuous (fun y => (y,S n y)) := continuous_id.prodMk (S.cont _)
  have hc : Continuous (pair π) := π.cont.prodMap π.cont
  simp only [graphLaw,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hc.measurable hT.measurable,Measure.map_map hS.measurable π.cont.measurable]
  exact congrArg (fun f => (μ : Measure X).map f) (funext fun x => Prod.ext rfl (π.intertwine _ x))

theorem carries_map (π : Factor T S) {μ : ProbabilityMeasure X}
    (h : Carries D T L p μ) : Carries D S L p (μ.map π.f) := by
  intro k φ hφ hk ν hv
  obtain ⟨ρ,_,ψ,hψ,hρ⟩ := isCompact_univ.tendsto_subseq
    (x := fun n => graphLaw T μ (L (φ n))) (fun _ => mem_univ _)
  have hc : Continuous (pair π) := π.cont.prodMap π.cont
  have he : ρ.map (pair π) = ν := by
    refine tendsto_nhds_unique ((ProbabilityMeasure.continuous_map hc).tendsto ρ |>.comp hρ) ?_
    apply (hv.comp hψ.tendsto_atTop).congr'
    filter_upwards with n
    exact (graph_map π _ _).symm
  have hh := h k (φ ∘ ψ) (hφ.comp hψ.tendsto_atTop) (hψ.tendsto_atTop.eventually hk) ρ hρ
  rw [← he,ProbabilityMeasure.toMeasure_map]
  apply ae_map_iff hc.measurable.aemeasurable (D.relation_closed S k (p k)).measurableSet |>.mpr
  filter_upwards [hh] with z hz
  exact relation_map π _ _ hz

end Katznelson.Reading
end
end

/-! ## Katznelson.ReadLabels -/

/-! Relating a profile selected by the finite tests to its eventual value on the extension. -/
section
noncomputable section
namespace Katznelson.Reading
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [MetrizableSpace X] {P : Lens X}
    {T : System X} {D : Archive} {L : ℕ → ℕ} {S : Set Profile} {W : Reader P T D L}

def Addressed (W : Reader P T D L) (γ : ℕ → ℝ≥0∞) (p : Profile) (μ : ProbabilityMeasure X) :=
  T.InvariantLaw μ ∧ ∀ i, (p,μ) ∈ track (W.b i) (γ i)

structure Labels (W : Reader P T D L) (S : Set Profile) where
  γ : ℕ → ℝ≥0∞
  decay : Tendsto γ atTop (𝓝 0)
  cont : ∀ i, Continuous (W.b i)
  uniform : ∀ μ, T.InvariantLaw μ → W.Uniform μ
  assigned : ∀ μ, T.ErgodicLaw μ → ∃ p ∈ S, Addressed W γ p μ
  unique : ∀ p ∈ S, ∀ μ ν, Addressed W γ p μ → Addressed W γ p ν → μ = ν

namespace Labels
variable (H : Labels W S)

omit [BorelSpace X] [CompactSpace X] [MetrizableSpace X] in
theorem follows {μ : ProbabilityMeasure X} {p : Profile} (h : Addressed W H.γ p μ) :
    W.Follows μ p :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H.decay
    (fun _ => zero_le) (fun i => h.2 i)

theorem assigned_forced (rule : P.Rule D T) (hr : D.Repeats)
    {μ : ProbabilityMeasure X} {p : Profile} (he : T.ErgodicLaw μ) (h : Carries D T L p μ) :
    Addressed W H.γ p μ := by
  obtain ⟨q,_,hq⟩ := H.assigned μ he
  have := W.identify (H.uniform _ he.1) (H.follows hq) h hr rule
  exact this.symm ▸ hq

theorem continuous_laws {f : S → ProbabilityMeasure X}
    (h : ∀ x, Addressed W H.γ x.val (f x)) : Continuous f := by
  apply continuous_iff_isClosed_graph.mpr
  have eq : Function.graph f =
      {x : S × ProbabilityMeasure X | T.InvariantLaw x.2} ∩
      ⋂ i, (fun x : S × ProbabilityMeasure X => (x.1.val,x.2)) ⁻¹' track (W.b i) (H.γ i) := by
    ext ⟨x,μ⟩
    change (f x = μ) ↔ _
    constructor
    · rintro rfl
      exact ⟨(h x).1,mem_iInter.mpr (h x).2⟩
    rintro ⟨hμ,h'⟩
    exact H.unique _ x.property _ _ (h x) ⟨hμ,fun i => mem_iInter.mp h' i⟩
  rw [eq]
  exact (T.law_closed.preimage continuous_snd).inter (isClosed_iInter fun i =>
    (track_closed (H.cont i) _).preimage ((continuous_subtype_val.comp
      continuous_fst).prodMk continuous_snd))


variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [CompactSpace Y] [MetrizableSpace Y] {U : System Y}

include H in
theorem transport (rule : P.Rule D T) (hr : D.Repeats)
    (hc : IsClosed S) (π : Factor T U) (hm : U.Minimal)
    (h0 : 0 ∉ D.forbidden) (hne : ¬ U.Recurrent D.forbidden)
    (f : S → ProbabilityMeasure X) (hf : ∀ x, T.ErgodicLaw (f x))
    (hf' : ∀ x, Carries D T L x.val (f x)) : Nonempty (S ≃ₜ U.Boundary) := by
  have hl (x : S) := H.assigned_forced rule hr (hf x) (hf' x)
  have cont := H.continuous_laws hl
  let g : S → U.Boundary := fun x => ⟨(f x).map π.f,π.ergodic (hf x)⟩
  have cg : Continuous g := ((ProbabilityMeasure.continuous_map π.cont).comp cont).subtype_mk _
  have inj : Function.Injective g := by
    intro x y he
    have h : (f x).map π.f = (f y).map π.f := congrArg Subtype.val he
    have hx := carries_map π (hf' x)
    rw [h] at hx
    exact Subtype.ext (profile_unique hm hne h0 hr hx (carries_map π (hf' y)))
  have sur : Function.Surjective g := by
    intro ν
    obtain ⟨μ,he,hq⟩ := π.lift_ergodic (ν:=ν.val) ν.property
    obtain ⟨p,hp,e⟩ := H.assigned μ he
    let x : S := ⟨p,hp⟩
    have hx : f x = μ := H.unique _ hp _ _ (hl x) e
    exact ⟨x,Subtype.ext (by change (f x).map π.f = ν.val; rwa [hx])⟩
  let : CompactSpace S := isCompact_iff_compactSpace.mp hc.isCompact
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective g ⟨inj,sur⟩) cg⟩

end Labels

end Katznelson.Reading
end
end

/-! ## Katznelson.ReadName -/

/-! Clopen coding is a continuous factor on the original minimal system. -/
section
noncomputable section
namespace Katznelson.Reading
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {T : System X} {U : Set X} {R : Set ℕ}

omit [CompactSpace X] [Nonempty X] in
theorem continuous_name (h : IsClopen U) : Continuous (name T U) := by
  classical
  apply continuous_pi
  intro i
  rw [continuous_def]
  intro V _
  have ho : IsClopen (T i ⁻¹' U) := h.preimage (T.cont i)
  by_cases ht : true ∈ V <;> by_cases hf : false ∈ V
  · have hh : V = univ := eq_univ_of_forall (by rintro (_|_); assumption; assumption)
    rw [hh,preimage_univ]
    exact isOpen_univ
  · have hh : V = {true} := by ext b; cases b <;> simp [hf,ht]
    rw [hh]
    simpa only [Set.preimage,mem_singleton_iff,name_eq] using ho.isOpen
  · have hh : V = {false} := by ext b; cases b <;> simp [hf,ht]
    rw [hh]
    convert ho.isClosed.isOpen_compl using 1
    ext x
    simp [name]
  have hh : V = ∅ := by ext b; cases b <;> simp [hf,ht]
  simp [hh]

theorem binary_factor (hm : T.Minimal) (hu : IsClopen U)
    (hn : U.Nonempty) (e : ¬ T.Returns R U) :
    ∃ Y : Binary, Y.Avoids R ∧ Nonempty (Factor T Y.act) := by
  have hc : Continuous (name T U) := continuous_name hu
  have hi : σ.Invariant (range (name T U)) := by
    rintro j _ ⟨x,rfl⟩
    exact ⟨_,name_shift _ _ _ _⟩
  let S := σ.Restricted (range (name T U)) hi
  let π : Factor T S := {
    f := fun x => ⟨name T U x,mem_range_self x⟩
    cont := hc.subtype_mk _
    onto := by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩
    intertwine := fun j x => Subtype.ext (name_shift T U j x) }
  let Y : Binary := ⟨_,range_nonempty _,(isCompact_range hc).isClosed,hi,π.minimal hm⟩
  refine ⟨Y,⟨?_,?_⟩,⟨π⟩⟩
  · obtain ⟨x,hx⟩ := hn
    exact ⟨π.f x,(name_eq T U x 0).mpr (by rwa [T.zero])⟩
  rintro ⟨n,hR,hp,⟨_,x,rfl⟩,h₁,h₂⟩
  change name T U x 0 = true at h₁
  change name T U x (0+n) = true at h₂
  rw [name_eq,T.zero] at h₁
  rw [zero_add,name_eq] at h₂
  exact e ⟨_,hR,hp,x,h₁,h₂⟩

end Katznelson.Reading
end
end

/-! ## Katznelson.ReadConclusion -/

/-! Section 13, conclusion from available finite diagrams and a labeled minimal witness. Existence of these inputs is a separate obligation. -/
section
noncomputable section
namespace Katznelson.Reading
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [MetrizableSpace X] [Nonempty X] {P : Lens X}
    {T : System X} {D : Archive} {L : ℕ → ℕ} {S : Set Profile} {W : Reader P T D L}

theorem conclusion (hS : IsClosed S) (hm : T.Minimal)
    (h0 : 0 ∉ D.forbidden) (hr : D.Repeats)
    {η : ℕ → ℝ≥0∞} (hη : ∑' i, η i ≠ ∞) (h : ∀ p ∈ S, Available D L η p)
    (H : Labels W S) (rule : P.Rule D T)
    {U : Set X} (hu : IsClopen U) (hn : U.Nonempty)
    (e : ¬ T.Returns D.forbidden U) : Prescribes D.forbidden S := by
  obtain ⟨Y,ha,⟨π⟩⟩ := binary_factor hm hu hn e
  choose f hf hf' using fun p : S => force D T p.val L hη (h p.val p.property)
  have nh : ¬ Y.act.Recurrent D.forbidden :=
    fun he => ha.2 (he _ Y.clopen.isOpen ha.1)
  refine ⟨h0,?_,Y,ha,H.transport rule hr hS π Y.minimal h0 nh f hf hf'⟩
  intro Z τ c m a b ne U hmin hbad
  exact force_cardinal hmin hbad h0 hr hη h

end Katznelson.Reading
end
end

/-! ## Katznelson.ReadTail -/

/-! The trigger tail controls both the eventual profile and every clopen finite-prefix approximation. -/
section
noncomputable section
namespace Katznelson.Reading
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

variable {X : Type} [MeasurableSpace X] {μ : ProbabilityMeasure X} {b : ℕ → X → Profile}
    {γ : ℕ → ℝ≥0∞}

def stableFrom (b : ℕ → X → Profile) (i : ℕ) :=
  {x | ∀ j ≥ i, b j x = b i x}

def Settles (b : ℕ → X → Profile) (p : Profile) (μ : ProbabilityMeasure X) :=
  ∀ᵐ x ∂(μ : Measure X), ∀ᶠ i in atTop, b i x = p

theorem ae_stable (h : Tendsto γ atTop (𝓝 0))
    (hs : ∀ i, (μ : Measure X) (stableFrom b i)ᶜ ≤ γ i) :
    ∀ᵐ x ∂(μ : Measure X), ∃ i, x ∈ stableFrom b i := by
  apply ae_iff.mpr
  refine nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto tendsto_const_nhds h ?_)
  filter_upwards with i
  refine (measure_mono ?_).trans (hs i)
  intro x hx h'
  exact hx ⟨i,h'⟩

theorem Settles.bound {p : Profile} (h : Settles b p μ) (i : ℕ) :
    (μ : Measure X) {x | b i x ≠ p} ≤ (μ : Measure X) (stableFrom b i)ᶜ := by
  apply measure_mono_ae
  filter_upwards [h] with x hx ha hi
  obtain ⟨j,hj,hk⟩ := (hx.and (eventually_ge_atTop i)).exists
  exact ha ((hi j hk).symm.trans hj)

theorem fixed_profile {p : Profile} (h : Tendsto γ atTop (𝓝 0))
    (hs : ∀ i, (μ : Measure X) (stableFrom b i)ᶜ ≤ γ i)
    (ht : ∀ i, (μ : Measure X) {x | b i x ≠ p} ≤ γ i) : Settles b p μ := by
  apply ae_iff.mpr
  have e := h.add h
  rw [add_zero] at e
  refine nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto tendsto_const_nhds e ?_)
  filter_upwards with i
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add (hs i) (ht i)))
  intro x hx
  by_contra hv
  have hf : x ∈ stableFrom b i := not_not.mp (not_or.mp hv).1
  have hp : b i x = p := not_not.mp (not_or.mp hv).2
  apply hx
  filter_upwards [eventually_ge_atTop i] with j hj
  exact (hf j hj).trans hp


variable [TopologicalSpace X] [BorelSpace X] {T : System X}

omit [BorelSpace X] in
theorem null_or_full (h : T.ErgodicLaw μ) {s : Set X} (hm : MeasurableSet s)
    (he : ∀ j, (T j) ⁻¹' s =ᵐ[(μ : Measure X)] s) :
    ∀ᵐ x ∂(μ : Measure X), ∀ᵐ y ∂(μ : Measure X), x ∈ s ↔ y ∈ s := by
  rcases h.2 s hm he with hz|hz
  · have e : ∀ᵐ x ∂(μ : Measure X), x ∉ s := by simpa [ae_iff] using hz
    filter_upwards [e] with x hx
    filter_upwards [e] with y hy
    simp [hx,hy]
  have e : ∀ᵐ x ∂(μ : Measure X), x ∈ s := hz
  filter_upwards [e] with x hx
  filter_upwards [e] with y hy
  simp [hx,hy]

theorem bit_event (hb : ∀ i, Continuous (b i)) (k : ℕ) :
    MeasurableSet {x | ∀ᶠ i in atTop, b i x k = true} := by
  have eq : {x | ∀ᶠ i in atTop, b i x k = true} =
      ⋃ n : ℕ, ⋂ i ≥ n, {x | b i x k = true} := by
    ext x
    simp [eventually_atTop]
  rw [eq]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun _ => ((isClosed_singleton (x:=true)).preimage
      ((continuous_apply k).comp (hb i))).measurableSet


def FixedTail (b : ℕ → X → Profile) (T : System X) (μ : ProbabilityMeasure X) :=
  ∀ j, ∀ᵐ x ∂(μ : Measure X), ∀ᶠ i in atTop, b i (T j x) = b i x

theorem eventual_label {S : Set Profile} (hb : ∀ i, Continuous (b i))
    (hs : ∀ i x, b i x ∈ S) (he : T.ErgodicLaw μ)
    (ht : ∀ᵐ x ∂(μ : Measure X), ∃ i, x ∈ stableFrom b i)
    (hw : FixedTail b T μ) : ∃ p ∈ S, Settles b p μ := by
  let U (k : ℕ) := {x | ∀ᶠ i in atTop, b i x k = true}
  have inv (k : ℕ) (j : ℤ) : T j ⁻¹' U k =ᵐ[(μ : Measure X)] U k := by
    filter_upwards [hw j] with x hx
    apply propext
    exact eventually_congr (hx.mono fun i h => by rw [h])
  have hh : ∀ᵐ x ∂(μ : Measure X), ∀ k : ℕ,
      ∀ᵐ y ∂(μ : Measure X), x ∈ U k ↔ y ∈ U k :=
    ae_all_iff.mpr fun k => null_or_full he (bit_event hb k) (inv k)
  have bit {x i} (h : x ∈ stableFrom b i) (k : ℕ) : x ∈ U k ↔ b i x k = true := by
    constructor
    · intro e
      obtain ⟨n,hn,hn'⟩ := ((show ∀ᶠ n in atTop, b n x k = true from e).and
        (eventually_ge_atTop i)).exists
      rwa [h n hn'] at hn
    intro e
    change ∀ᶠ n in atTop, b n x k = true
    filter_upwards [eventually_ge_atTop i] with n hn
    rwa [h n hn]
  obtain ⟨x,⟨i,hx⟩,hx'⟩ := (ht.and hh).exists
  refine ⟨b i x,hs _ _,?_⟩
  have ht' := ae_all_iff.mpr hx'
  filter_upwards [ht,ht'] with y hy hy'
  obtain ⟨j,hj⟩ := hy
  have eq : b j y = b i x := by
    funext k
    have h := (bit hj k).symm.trans ((hy' k).symm.trans (bit hx k))
    revert h
    cases b j y k <;> cases b i x k <;> simp
  filter_upwards [eventually_ge_atTop j] with n hn
  exact (hj n hn).trans eq

end Katznelson.Reading
end
end

/-! ## Katznelson.ReadTriggers -/

/-! Summable trigger bounds and stopping of the carries suffice for profile stabilization and invariance. -/
section
noncomputable section
namespace Katznelson.Reading
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

variable {X : Type} [MeasurableSpace X] {b : ℕ → X → Profile} {μ : ProbabilityMeasure X}

theorem control {δ : ℕ → ℝ≥0∞}
    (h : ∀ i, (μ : Measure X) {x | b i x ≠ b (i+1) x} ≤ δ i) (i : ℕ) :
    (μ : Measure X) (stableFrom b i)ᶜ ≤ ∑' n, δ (n+i) := by
  let B (n : ℕ) := {x | b (n+i) x ≠ b (n+i+1) x}
  refine (measure_mono ?_).trans ((measure_iUnion_le B).trans
    (ENNReal.tsum_le_tsum (fun n => h (n+i))))
  intro x hx
  by_contra he
  apply hx
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have e : b k x = b (k+1) x := by
      by_contra hne
      exact he (mem_iUnion.mpr ⟨k-i,by simpa [B,Nat.sub_add_cancel hk] using hne⟩)
    exact e.symm.trans ih

variable [TopologicalSpace X] {T : System X}

theorem fixed_tail
    (h : ∀ j : ℤ, Tendsto (fun i => (μ : Measure X)
      {x | ∃ n ≥ i, b n (T j x) ≠ b n x}) atTop (𝓝 0)) :
    FixedTail b T μ := by
  intro j
  apply ae_iff.mpr
  refine nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto tendsto_const_nhds (h j) ?_)
  filter_upwards with i
  apply measure_mono
  intro x hx
  by_contra he
  apply hx
  filter_upwards [eventually_ge_atTop i] with n hn
  exact Classical.byContradiction (fun h' => he ⟨n,hn,h'⟩)


variable [BorelSpace X]
    {P : Lens X} {D : Archive} {L : ℕ → ℕ} {S : Set Profile}

theorem assemble (W : Reader P T D L)
    (cont : ∀ i, Continuous (W.b i)) (inside : ∀ i x, W.b i x ∈ S)
    (unif : ∀ μ, T.InvariantLaw μ → W.Uniform μ)
    (δ : ℕ → ℝ≥0∞) (summable : ∑' i, δ i ≠ ∞)
    (bound : ∀ μ, T.InvariantLaw μ → ∀ i, (μ : Measure X) {x | W.b i x ≠ W.b (i+1) x} ≤ δ i)
    (stop : ∀ μ, T.InvariantLaw μ → FixedTail W.b T μ)
    (unique : ∀ p ∈ S, ∀ μ ν, T.InvariantLaw μ → T.InvariantLaw ν →
      Settles W.b p μ → Settles W.b p ν → μ = ν) :
    Nonempty (Labels W S) := by
  refine ⟨{
    γ i := ∑' k, δ (k+i)
    decay := ENNReal.tendsto_sum_nat_add δ summable
    cont := cont
    uniform := unif
    assigned := ?_
    unique := ?_ }⟩
  · intro μ he
    have h := control (bound μ he.1)
    have h' := ae_stable (ENNReal.tendsto_sum_nat_add δ summable) h
    obtain ⟨p,hp,hs⟩ := eventual_label cont inside he h' (stop _ he.1)
    exact ⟨p,hp,he.1,fun i => (hs.bound i).trans (h i)⟩
  · intro p hp μ ν hm hn
    exact unique p hp μ ν hm.1 hn.1
      (fixed_profile (ENNReal.tendsto_sum_nat_add δ summable) (control (bound μ hm.1)) hm.2)
      (fixed_profile (ENNReal.tendsto_sum_nat_add δ summable) (control (bound ν hn.1)) hn.2)

end Katznelson.Reading
end
end

/-! ## Katznelson.ReadPoint -/

/-! The singleton case needs no new diagrams: the witness in Theorem A suffices and even retains the sharp cover threshold. -/
section
noncomputable section
namespace Katznelson.Reading
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

theorem point_case (S : Set Profile) (hne : S.Nonempty) (hs : S.Subsingleton) :
    ∃ R, Prescribes R S ∧ Bohr R ∧ ChromaticNumber R 4 := by
  obtain ⟨R,Y,hw⟩ := theoremA
  refine ⟨R,⟨hw.1,?_,Y,hw.2.2.2.2.2,?_⟩,hw.2.2.1,hw.exactly_four⟩
  · intro X τ c m a b ne T _ _
    obtain ⟨μ,hμ⟩ := T.ergodic_exists
    exact ⟨⟨fun _ => ⟨μ,hμ⟩,fun x y _ => Subtype.ext (hs x.property y.property)⟩⟩
  obtain ⟨p,hp⟩ := hne
  obtain ⟨μ,hμ⟩ := Y.act.ergodic_exists
  refine ⟨{
    toFun := fun _ => ⟨μ,hμ⟩
    invFun := fun _ => ⟨p,hp⟩
    left_inv := fun q => Subtype.ext (hs hp q.property)
    right_inv := fun ν => Subtype.ext (hw.2.2.2.1.unique hμ.1 ν.property.1)
    continuous_toFun := continuous_const
    continuous_invFun := continuous_const }⟩

end Katznelson.Reading
end
end

/-! ## Katznelson.ReadOdd -/

/-! Section 8: the alternating two-cycle witnesses nonrecurrence of the odd positive integers. -/
section
noncomputable section
namespace Katznelson.Reading
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

def odds : Set ℕ := {n | n % 2 = 1}
def alternating : System Bool where
  run i b := if i%2 = 0 then b else !b
  zero := by simp
  add i j b := by
    split_ifs <;> first | rfl | omega | simp
  cont _ := continuous_of_discreteTopology

theorem alt_minimal : alternating.Minimal := by
  intro x U _ h
  obtain ⟨y,hy⟩ := h
  cases x <;> cases y
  · exact ⟨0,hy⟩
  · exact ⟨1,hy⟩
  · exact ⟨1,hy⟩
  · exact ⟨0,hy⟩

theorem alt_no : ¬ alternating.Returns odds {true} := by
  rintro ⟨n,h,_,x,hx,he⟩
  change n%2 = 1 at h
  have e : (n:ℤ)%2 ≠ 0 := by omega
  change x = true at hx
  change (if (n:ℤ)%2 = 0 then x else !x) = true at he
  rw [ite_eq_right e,hx] at he
  contradiction

theorem finite_unique {A : Type} [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (T : System A) (h : T.Minimal) {μ ν : ProbabilityMeasure A}
    (hm : T.ErgodicLaw μ) (hn : T.InvariantLaw ν) : ν = μ := by
  apply hm.eq_of_ac hn
  intro s hs
  by_cases he : s = ∅
  · simp [he]
  have eq : (⋃ j, T j ⁻¹' s) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr
      (h x s (isOpen_discrete _) (nonempty_iff_ne_empty.mpr he))
  have hh : (μ : Measure A) (⋃ j, T j ⁻¹' s) = 0 :=
    measure_iUnion_null (fun j => ((hm.1 j).measure_preimage
      (isOpen_discrete s).measurableSet.nullMeasurableSet).trans hs)
  simp [eq] at hh

theorem odd_profile (S : Set Profile) (hne : S.Nonempty) (hs : S.Subsingleton) :
    Prescribes odds S := by
  obtain ⟨Y,he,⟨π⟩⟩ := binary_factor alt_minimal
    ⟨isClosed_discrete _,isOpen_discrete _⟩ (singleton_nonempty _) alt_no
  refine ⟨by simp [odds],?_,Y,he,?_⟩
  · intro X τ c m a b ne T _ _
    obtain ⟨μ,hμ⟩ := T.ergodic_exists
    exact ⟨⟨fun _ => ⟨μ,hμ⟩,fun x y _ => Subtype.ext (hs x.property y.property)⟩⟩
  obtain ⟨p,hp⟩ := hne
  obtain ⟨μ,hμ⟩ := alternating.ergodic_exists
  refine ⟨{
    toFun := fun _ => ⟨_,π.ergodic hμ⟩
    invFun := fun _ => ⟨p,hp⟩
    left_inv := fun q => Subtype.ext (hs hp q.property)
    right_inv := ?_
    continuous_toFun := continuous_const
    continuous_invFun := continuous_const }⟩
  intro ν
  obtain ⟨ρ,hρ,hν⟩ := π.lift_invariant (ν:=ν.val) ν.property.1
  rw [finite_unique _ alt_minimal hμ hρ] at hν
  exact Subtype.ext hν

end Katznelson.Reading
end
end

/-! ## Katznelson.GateData -/

/-! The two input blocks of the band recursion. A shut gate ignores its first input and a full gate ignores its second. -/
section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

abbrev Angle := Set.Icc (0:ℝ) (π/2)
def shut : Angle := ⟨0, by constructor <;> positivity⟩
def full : Angle := ⟨π/2,by constructor <;> first | positivity | exact le_rfl⟩
abbrev Gate := Angle × Spin

def gate (r : Angle) (u v : Spin) : UnitVector (Bool × Bool) :=
  ⟨fun i => if i.1 then (Real.cos r.val : ℂ)*pixel v i.2
    else (Real.sin r.val : ℂ)*pixel u i.2,by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Bool.false_eq_true,↓reduceIte,norm_mul,mul_pow,
      Complex.norm_real,Real.norm_eq_abs,sq_abs,← mul_add,pixel]
    rw [add_comm (‖w v‖^2),add_comm (‖w u‖^2),Spin.unit,Spin.unit,mul_one,mul_one,
      add_comm,Real.sin_sq_add_cos_sq]⟩

theorem gate_cont : Continuous (fun p : Gate × Spin => gate p.1.1 p.1.2 p.2) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  change Continuous (fun p : Gate × Spin => if i.1 then
      (Real.cos p.1.1.val : ℂ) * pixel p.2 i.2 else
      (Real.sin p.1.1.val : ℂ) * pixel p.1.2 i.2)
  by_cases h : i.1 = true
  · simp only [h,ite_true]
    exact (Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_fst.fst.subtype_val)).mul ((Tower.pixel_cont _).comp continuous_snd)
  simp only [h]
  exact (Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst.fst.subtype_val)).mul ((Tower.pixel_cont _).comp continuous_fst.snd)

theorem gate_shut (u u' v : Spin) : gate shut u v = gate shut u' v := by
  ext i
  simp [gate,shut]

theorem gate_full (u v v' : Spin) : gate full u v = gate full u v' := by
  ext i
  simp [gate,full]

theorem gate_turn (r : Angle) (s : ℕ) (e : ℤ) (u v : Spin) :
    gate r (twist s e * u) (twist s e * v) =
      UnitVector.turn (e • root s) (gate r u v) := by
  apply Subtype.ext
  funext i
  simp only [gate,UnitVector.turn,pixel_rotate,ch,one_smul]
  split <;> exact mul_left_comm (_:ℂ) _ _

end Katznelson.Palette
end
end

/-! ## Katznelson.GateLevels -/

/-! An infinite sequence of equivariant maps with compatible orders, independent of the cutoff. -/
section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

structure Layer (m : ℕ) where
  s : ℕ
  order : 2 ≤ s
  F : UnitVector (Bool × Bool) → Spin
  cont : Continuous F
  turn : ∀ (e : ℤ) v, F (UnitVector.turn (e • root s) v) = twist m e * F v

def build (m : ℕ) (h : 2 ≤ m) : Layer m :=
  Classical.choice (by
    obtain ⟨s,hs,_,f,hf,he⟩ := finite_sphere (Bool × Bool) h
    exact ⟨⟨s,hs,f,hf,he⟩⟩)

def orders : ℕ → {m : ℕ // 2 ≤ m}
  | 0 => ⟨2,le_rfl⟩
  | n+1 => ⟨(build _ (orders n).property).s, (build _ (orders n).property).order⟩

def modulus (n : ℕ) := (orders n).val

def transform (n : ℕ) (p : Gate) (v : Spin) :=
  (build _ (orders n).property).F (gate p.1 p.2 v)

theorem transform_cont (n : ℕ) : Continuous (Function.uncurry (transform n)) :=
  (build _ (orders n).property).cont.comp gate_cont

def rotated (n : ℕ) (e : ℤ) (p : Gate) : Gate :=
  (p.1,twist (modulus (n+1)) e * p.2)

theorem equivariant (n : ℕ) (e : ℤ) (p : Gate) (v : Spin) :
    transform n (rotated n e p) (twist (modulus (n+1)) e * v) =
    twist (modulus n) e * transform n p v := by
  unfold transform rotated
  dsimp only
  rw [gate_turn]
  exact (build _ (orders n).property).turn e _

def walk : ℕ → (ℕ → Gate) → (ℕ → Spin) → Spin → Spin
  | 0, _, _, v => v
  | n+1, g, h, v => walk n g h (transform n (g n) v * h n)

end Katznelson.Palette
end
end

/-! ## Katznelson.GateBudget -/

/-! Uniform propagation through every earlier history. The tolerance never depends on the terminal rank. -/
section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

theorem control (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (g : ℕ → Gate) (h : ℕ → Spin) (v v' : Spin),
      dist v v' < δ → dist (walk n g h v) (walk n g h v') < ε := by
  induction n generalizing ε with
  | zero => exact ⟨ε,he,fun _ _ _ _ u => u⟩
  | succ n ih =>
    obtain ⟨ρ,hρ,hc⟩ := ih ε he
    obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (transform_cont n)) ρ hρ
    refine ⟨δ,hd,fun g h v v' hv => ?_⟩
    rw [walk,walk]
    apply hc
    rw [spin_right]
    apply hu (a := (g n,v)) (b := (g n,v'))
    simpa [Prod.dist_eq] using hv

def Close (δ : ℝ) (p q : Gate) : Prop :=
  dist p q < δ ∨ (p.1 = shut ∧ q.1 = shut)

def Budget (n : ℕ) (ε δ : ℝ) : Prop :=
  ∀ g h v (p q : Gate), Close δ p q →
  dist (walk n g h (transform n p v * h n))
    (walk n g h (transform n q v * h n)) ≤ ε

theorem allowance (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ Budget n ε δ := by
  obtain ⟨ρ,hρ,hc⟩ := control n ε he
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (transform_cont n)) ρ hρ
  refine ⟨δ,hd,fun g h v p q hp => (hc g h _ _ ?_).le⟩
  rw [spin_right]
  rcases hp with h | ⟨h₁,h₂⟩
  · apply hu (a := (p,v)) (b := (q,v))
    simpa [Prod.dist_eq] using h
  unfold transform
  rw [h₁,h₂,gate_shut p.2 q.2,dist_self]
  exact hρ

end Katznelson.Palette
end
end

/-! ## Katznelson.GatePrefix -/

/-! Propagation stops at the first full angle. No hypothesis on the later history is used. -/
section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

def Lit (g : ℕ → Gate) (n : ℕ) : Prop := ∃ i < n, (g i).1 = full

theorem prefix_bound {ε δ : ℕ → ℝ} (hn : ∀ i, 0 ≤ ε i)
    (hb : ∀ i, Budget i (ε i) (δ i))
    (g g' : ℕ → Gate) (h : ℕ → Spin) (e : ℤ) (n : ℕ)
    (hp : ∀ i < n, ¬Lit g i → Close (δ i) (g' i) (rotated i e (g i)))
    (v v' : Spin) (hv : Lit g n ∨ v' = twist (modulus n) e * v) :
    dist (walk n g' h v') (twist (modulus 0) e * walk n g h v) ≤
      ∑ i ∈ Finset.range n, ε i := by
  induction n generalizing v v' with
  | zero =>
    rcases hv with ⟨i,hi,_⟩ | rfl
    · omega
    simp [walk]
  | succ n ih =>
    specialize ih (fun i hi => hp i (by omega))
    rw [walk,walk,Finset.sum_range_succ]
    by_cases hh : Lit g n
    · exact (ih _ _ (Or.inl hh)).trans (le_add_of_nonneg_right (hn _))
    let r := rotated n e (g n)
    have eq : transform n r v' = twist (modulus n) e * transform n (g n) v := by
      rcases hv with ⟨i,hi,hi'⟩ | rfl
      · have hi0 : i = n := by
          have : ¬ i < n := fun u => hh ⟨i,u,hi'⟩
          omega
        subst i
        rw [← equivariant]
        unfold transform
        change (build _ _).F (gate (g n).1 r.2 v') =
          (build _ _).F (gate (g n).1 r.2 (twist (modulus (n+1)) e * v))
        rw [hi',gate_full r.2 v' (twist (modulus (n+1)) e * v)]
      exact equivariant _ _ _ _
    have ha := hb n g' h v' _ _ (hp n (by omega) hh)
    apply (dist_triangle _ _ _).trans
    rw [add_comm (∑ i ∈ Finset.range n, ε i)]
    apply add_le_add ha
    apply ih
    exact Or.inr (by rw [show transform n (rotated n e (g n)) v' = _ from eq,mul_assoc])

end Katznelson.Palette
end
end

/-! ## Katznelson.GateTurn -/

/-! Either sign of the unit step produces the same antipode at the outer level. -/
section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

theorem half : ch 1 (root 2) = -1 := by
  have he : ch 1 (root 2) ^ 2 = (1:ℂ)^2 := by
    rw [← ch_nat,ch,show ((2:ℕ):ℤ) = (2:ℕ) by rfl,natCast_zsmul,root_order (by decide)]
    simp
  apply (eq_or_eq_neg_of_sq_eq_sq _ _ he).resolve_left
  apply ch_one_ne
  simpa using root_nonzero (q:=2) (n:=1) (by decide) (by decide)

theorem minus_turn (e : ℤ) (he : e = 1 ∨ e = -1) (v : Spin) :
    twist (modulus 0) e * v = -v := by
  have hc : ch e (root 2) = -1 := by
    rcases he with rfl | rfl
    · exact half
    simp [ch_neg,half]
  apply Subtype.ext
  change ((ch e (root 2) : ℂ) : ℍ) * v.val = -v.val
  rw [hc]
  have h1 : ((-1:ℂ) : ℍ) = -1 := by ext <;> simp
  rw [h1,neg_one_mul]

theorem active {ε δ : ℕ → ℝ} (hn : ∀ i, 0 ≤ ε i)
    (hb : ∀ i, Budget i (ε i) (δ i))
    (g g' : ℕ → Gate) (h : ℕ → Spin) (e : ℤ) (he : e = 1 ∨ e = -1) (n : ℕ)
    (hp : ∀ i < n, ¬Lit g i → Close (δ i) (g' i) (rotated i e (g i)))
    (hv : Lit g n) (v v' : Spin) :
    dist (walk n g' h v') (-walk n g h v) ≤ ∑ i ∈ Finset.range n, ε i := by
  rw [← minus_turn e he]
  exact prefix_bound hn hb g g' h e n hp v v' (Or.inl hv)

theorem stable {ε δ : ℕ → ℝ} (hn : ∀ i, 0 ≤ ε i)
    (hb : ∀ i, Budget i (ε i) (δ i))
    (g g' : ℕ → Gate) (h : ℕ → Spin) (n : ℕ)
    (hp : ∀ i < n, Close (δ i) (g' i) (g i)) (v : Spin) :
    dist (walk n g' h v) (walk n g h v) ≤ ∑ i ∈ Finset.range n, ε i := by
  have ht := prefix_bound hn hb g g' h 0 n (by simpa [rotated] using
    (show ∀ i < n, ¬Lit g i → Close (δ i) (g' i) (g i) from
      fun i hi _ => hp i hi)) v v (Or.inr (by simp))
  simpa using ht

end Katznelson.Palette
end
end

/-! ## Katznelson.GateLabel -/

/-! The eight possible signed largest-coordinate labels, with an arbitrary fixed tie rule. -/
section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

abbrev Axis := Bool × Bool
abbrev Label := Axis × Bool

def coord (q : ℍ) (i : Axis) : ℝ :=
  if i.1 then (if i.2 then q.imK else q.imJ) else (if i.2 then q.imI else q.re)

def signed (q : ℍ) (i : Label) := if i.2 then coord q i.1 else -coord q i.1

theorem energy (q : ℍ) : ∑ i : Axis, coord q i ^ 2 = ‖q‖ ^ 2 := by
  rw [sq ‖q‖,← Quaternion.normSq_eq_norm_mul_self,Quaternion.normSq_def',
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,coord,↓reduceIte,Bool.false_eq_true]
  ring

theorem narrow (q : ℍ) (i : Label) : signed q i ≤ ‖q‖ := by
  have h : signed q i ^ 2 ≤ ‖q‖^2 := by
    rw [← energy]
    have he : signed q i ^ 2 = coord q i.1 ^ 2 := by unfold signed; split <;> ring
    rw [he]
    exact Finset.single_le_sum (f:=fun j => coord q j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  nlinarith [norm_nonneg q]

theorem widest (p : Spin) : ∃ i : Label, ∀ j : Label, signed p.val j ≤ signed p.val i := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (signed p.val) Finset.univ_nonempty
  exact ⟨i,fun j => hi j (Finset.mem_univ _)⟩

def label (p : Spin) : Label := (widest p).choose

theorem visible (p : Spin) : 1/2 ≤ signed p.val (label p) := by
  by_contra! h
  have he : ∑ i : Axis, coord p.val i ^ 2 < ∑ _ : Axis, (1/4:ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    have a : coord p.val i < 1/2 := lt_of_le_of_lt
      ((widest p).choose_spec (i,true)) h
    have b : -coord p.val i < 1/2 := lt_of_le_of_lt
      ((widest p).choose_spec (i,false)) h
    nlinarith
  rw [energy,Spin.norm] at he
  norm_num [Axis] at he

theorem separated {p q : Spin} (h : label p = label q) : 1 ≤ dist p (-q) := by
  have ha := visible p
  have hb := visible q
  rw [← h] at hb
  change 1 ≤ dist p.val (-q.val)
  rw [dist_eq_norm,sub_neg_eq_add]
  apply le_trans _ (narrow _ (label p))
  have he : ∀ i : Label, signed (p.val + q.val) i = signed p.val i + signed q.val i := by
    rintro ⟨⟨a,b⟩,c⟩
    cases a <;> cases b <;> cases c <;> simp [signed,coord,neg_add_rev,add_comm]
  rw [he]
  linarith

end Katznelson.Palette
end
end

/-! ## Katznelson.GateChain -/

/-! Products in increasing order. A single central sign flip survives all intervening right randomizers. -/
section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

def chain : ℕ → (ℕ → Spin) → Spin
  | 0,_ => 1
  | n+1,f => chain n f * f n

theorem mul_dist (p q u v : Spin) : dist (p*q) (u*v) ≤ dist p u + dist q v := by
  refine (dist_triangle _ (u*q) _).trans ?_
  rw [spin_right,spin_left]

theorem chain_dist (n : ℕ) (f g : ℕ → Spin) (r : ℕ → ℝ)
    (h : ∀ k < n, dist (g k) (f k) ≤ r k) :
    dist (chain n g) (chain n f) ≤ ∑ k ∈ Finset.range n, r k := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain,chain,Finset.sum_range_succ]
    exact (mul_dist _ _ _ _).trans
      (add_le_add (ih fun i hi => h i (by omega)) (h n (by omega)))

theorem neg_left (p q : Spin) : (-p)*q = -(p*q) :=
  Subtype.ext (neg_mul p.val q.val)

theorem neg_right (p q : Spin) : p*(-q) = -(p*q) :=
  Subtype.ext (mul_neg p.val q.val)

theorem chain_minus (n j : ℕ) (hj : j < n) (f : ℕ → Spin) :
    chain n (fun i => if i = j then -f i else f i) = -chain n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [chain,chain]
    by_cases he : n = j
    · have hh : ∀ m ≤ n, chain m (fun i => if i = j then -f i else f i) = chain m f := by
        intro m hm
        induction m with
        | zero => rfl
        | succ m hi => rw [chain,chain,hi (by omega),ite_eq_right (show m ≠ j by omega)]
      rw [hh n le_rfl,ite_eq_left he,neg_right]
    rw [ih (by omega),ite_eq_right he,neg_left]

theorem chain_reverse (n j : ℕ) (hj : j < n) (f g : ℕ → Spin) (r : ℕ → ℝ)
    (h : ∀ k < n, dist (g k) (if k = j then -f k else f k) ≤ r k) :
    dist (chain n g) (-chain n f) ≤ ∑ k ∈ Finset.range n, r k := by
  rw [← chain_minus n j hj]
  exact chain_dist _ _ _ _ h

end Katznelson.Palette
end
end

/-! ## Katznelson.GateShare -/

/-! Three geometric budgets replace division by the number of active channels. The total error in each comparison is at most 1/4. -/
section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

def share (x : ℝ) (i : ℕ) : ℝ := x / 2^(i+1)

theorem parts (x : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, share x k = x - x / 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,share,pow_succ]
    ring

theorem cap {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : ∑ k ∈ Finset.range n, share x k ≤ x := by
  rw [parts]
  exact sub_le_self _ (by positivity)

def cost (i j k : ℕ) : ℝ := share (share (share (1/4) i) j) k

theorem charged (i j k : ℕ) : 0 < cost i j k := by unfold cost share; positivity

def tolerance (i j k : ℕ) := (allowance k _ (charged i j k)).choose

theorem approved (i j k : ℕ) : Budget k (cost i j k) (tolerance i j k) :=
  (allowance k _ (charged i j k)).choose_spec.2

theorem precision (B : ℕ → ℕ) (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/4 ∧ ∀ i ≤ n, ∀ j < B i, δ < tolerance i j (n-i) := by
  let L := (Finset.range (n+1)).sigma (fun i => Finset.range (B i))
  let S := insert (1/4:ℝ) (L.image fun x => tolerance x.1 x.2 (n-x.1))
  have hn : S.Nonempty := Finset.insert_nonempty _ _
  have hp : 0 < S.min' hn := by
    have hm := S.min'_mem hn
    rcases Finset.mem_insert.mp hm with h | h
    · rw [h]; norm_num
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp h
    rw [← hx]
    exact (allowance _ _ (charged _ _ _)).choose_spec.1
  have hf : ∀ a ∈ S, S.min' hn / 2 < a := fun a ha =>
    (half_lt_self hp).trans_le (Finset.min'_le S a ha)
  refine ⟨_,half_pos hp,hf _ (Finset.mem_insert_self ..),fun i hi j hj => hf _ ?_⟩
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨⟨i,j⟩,Finset.mem_sigma.mpr
    ⟨Finset.mem_range.mpr (by simpa using hi),Finset.mem_range.mpr hj⟩,rfl⟩

end Katznelson.Palette
end
end

/-! ## Katznelson.GateScene -/

/-! Finite-cutoff states. A gate's final index is the offset u from its channel's initial position i, so the absolute rank is i+u. -/
section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

open Reading

structure Cut where
  n : ℕ
  B : ℕ → ℕ
  k : ℕ → ℕ
  ρ : ℕ → Bool
  p : ℕ → Profile
  fallback : Profile
  h : Bool → ℕ → ℕ → ℕ → Spin
  c : Bool → ℕ → Spin
  g : Bool → ℕ → Spin
  z : ℕ → Code

structure View where
  gate : Bool → ℕ → ℕ → ℕ → Gate
  P : ℕ → Spin
  bad : ℕ → Bool
  w : ℕ → ℤ

variable (K : Cut)

def W (x : View) (a : Bool) (i j : ℕ) :=
  walk (K.n-i) (x.gate a i j) (K.h a i j) 1
def row (x : View) (a : Bool) (i : ℕ) :=
  chain (K.B i) (W K x a i) * K.g a i
def G (x : View) (a : Bool) := chain K.n (row K x a)
def cell (x : View) (a : Bool) (t : ℕ) :=
  (if K.ρ t = a then x.P t else 1) * K.c a t
def C (x : View) (a : Bool) := chain K.n (cell K x a)
def aux (x : View) (a : Bool) := (label (G K x a),label (C K x a))

def Still (x y : View) (a : Bool) (i j : ℕ) :=
  ∀ u < K.n-i, Close (tolerance i j u) (y.gate a i j u) (x.gate a i j u)

def QuietRow (x y : View) (a : Bool) (i : ℕ) :=
  ∀ j < K.B i, Still K x y a i j

theorem small_W {x y : View} {a : Bool} {i j : ℕ} (h : Still K x y a i j) :
    dist (W K y a i j) (W K x a i j) ≤ share (share (1/4) i) j :=
  (stable (fun u => (charged i j u).le) (approved i j) _ _ _ _ h _).trans
    (cap (by unfold share; positivity) _)

theorem small_row {x y : View} {a : Bool} {i : ℕ} (h : QuietRow K x y a i) :
    dist (row K y a i) (row K x a i) ≤ share (1/4) i := by
  unfold row
  rw [spin_right]
  exact (chain_dist (K.B i) _ _ (share (share _ i))
    (fun j hj => small_W K (h j hj))).trans (cap (by unfold share; positivity) _)

theorem small_G {x y : View} {a : Bool} (h : ∀ i < K.n, QuietRow K x y a i) :
    dist (G K y a) (G K x a) ≤ 1/4 :=
  (chain_dist K.n _ _ (share (1/4)) (fun i hi => small_row K (h i hi))).trans
    (cap (by norm_num) _)

end Katznelson.Palette
end
end

/-! ## Katznelson.GateSignal -/

/-! One full angle in a moving segment gives a detectable sign, even when dummy ranks interrupt the mask. -/
section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

variable {K : Cut} {x u y : View} {r : Record}

def masked (K : Cut) (r : Record) (t : ℕ) :=
  r.first ≤ t ∧ t < r.last ∧ K.p t (K.k r.first) ≠ r.bit

structure Segment (K : Cut) (r : Record) (u y : View) (b : ℕ) (e : ℤ) : Prop where
  band : b < K.B r.first
  sign : e = 1 ∨ e = -1
  other : ∀ i < K.n, i ≠ r.first → QuietRow K u y r.bit i
  lateral : ∀ j < K.B r.first, j ≠ b → Still K u y r.bit r.first j
  turn : ∀ d, r.first+d < r.last →
    Close (tolerance r.first b d) (y.gate r.bit r.first b d)
      (rotated d e (u.gate r.bit r.first b d))
  vertical : ∀ t, masked K r t → (u.gate r.bit r.first b (t-r.first)).1 ≠ full →
    y.P t = u.P t ∧ y.bad t = false ∧ u.bad t = false

theorem signal {b : ℕ} {e : ℤ} (seg : Segment K r u y b e) (hr : r.last < K.n)
    (d : ℕ) (hd : r.first+d < r.last) (onFull : (u.gate r.bit r.first b d).1 = full) :
    dist (G K y r.bit) (-G K u r.bit) ≤ 1/4 := by
  have hr0 := r.lt
  have hot : Lit (u.gate r.bit r.first b) (K.n-r.first) :=
    ⟨d,by omega,onFull⟩
  have hotW : dist (W K y r.bit r.first b) (-W K u r.bit r.first b) ≤
      share (share (1/4) r.first) b := by
    apply le_trans _ (cap (by unfold share; positivity) (K.n-r.first))
    apply active (fun j => (charged r.first b j).le) (approved _ _) _ _ _ _ seg.sign
      _ _ hot
    intro i _ h
    apply seg.turn
    have hle : ¬d < i := fun hdi => h ⟨d,hdi,onFull⟩
    omega
  apply le_trans _ (cap (by norm_num) K.n)
  apply chain_reverse K.n r.first (by omega)
  intro i hi
  split
  · next he =>
    subst i
    unfold row
    rw [← neg_left,spin_right]
    apply le_trans _ (cap (by unfold share; positivity) (K.B r.first))
    apply chain_reverse _ b seg.band
    intro j hj
    split
    · next h => subst j; exact hotW
    · next h => exact small_W K (seg.lateral j hj h)
  · next h => exact small_row K (seg.other i hi h)

end Katznelson.Palette
end
end

/-! ## Katznelson.GatePulse -/

/-! Equal auxiliary labels exclude moving full angles; a single high-rank reversal is also visible. -/
section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

variable {K : Cut} {x u y : View} {r : Record}

theorem no_full {b : ℕ} {e : ℤ} (seg : Segment K r u y b e) (hr : r.last < K.n)
    (hm : ∀ i < K.n, QuietRow K x u r.bit i)
    (h : aux K y = aux K x) (t : ℕ) (ht : masked K r t) :
    y.P t = u.P t ∧ y.bad t = false ∧ u.bad t = false := by
  apply seg.vertical t ht
  intro he
  have ha := signal seg hr (t-r.first) (by unfold masked at ht; omega) he
  have hv := separated (congrArg Prod.fst (congrFun h r.bit))
  have hb := small_G K hm
  have eq : dist (-G K u r.bit) (-G K x r.bit) = dist (G K u r.bit) (G K x r.bit) :=
    dist_neg_neg (G K u r.bit).val (G K x r.bit).val
  have hd := dist_triangle (G K y r.bit) (-G K u r.bit) (-G K x r.bit)
  rw [eq] at hd
  change 1 ≤ dist (G K y r.bit) (-G K x r.bit) at hv
  linarith

theorem pulse {n j : ℕ} (hj : j < n) (f g : ℕ → Spin)
    (hm : ∀ t < n, t ≠ j → g t = f t)
    (he : dist (g j) (-f j) < 1) :
    label (chain n g) ≠ label (chain n f) := by
  intro eq
  have h := separated eq
  let r (k : ℕ) : ℝ := if k = j then dist (g j) (-f j) else 0
  have hd : dist (chain n g) (-chain n f) ≤ ∑ t ∈ Finset.range n, r t := by
    apply chain_reverse n j hj
    intro i hi
    by_cases hs : i = j
    · subst i
      simp [r]
    simp [r,hs,hm i hi hs]
  have hc := h.trans hd
  simp only [r,Finset.sum_ite_eq',Finset.mem_range,ite_eq_left hj] at hc
  exact he.not_ge hc

end Katznelson.Palette
end
end

/-! ## Katznelson.GateCompare -/

/-! After excluding carries the high steps are taken first, the mask steps second. The fields are local data, not assertions about the finished colors. -/
section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

structure Comparison (K : Cut) (E : Set Record) (x u y : View) : Prop where
  reach : ∀ r ∈ E, r.last < K.n
  side : ∀ r ∈ E, K.ρ r.last = r.bit
  answer : ∀ r ∈ E, K.p r.last (K.k r.first) = r.bit
  distinct : ∀ r ∈ E, ∀ s ∈ E, s.bit = r.bit → s.last = r.last
  close : ∀ a i, i < K.n → QuietRow K x u a i
  horizontal : ∀ r ∈ E, (x.bad r.last ≠ true ∨ u.bad r.last ≠ true) →
    dist (u.P r.last) (-x.P r.last) < 1
  rest : ∀ t < K.n, (∀ r ∈ E, r.last ≠ t) → u.P t = x.P t ∧ u.bad t = x.bad t
  mask : ∀ r ∈ E, ∃ b e, Segment K r u y b e
  still : ∀ t < K.n, (∀ r ∈ E, ¬masked K r t) → y.P t = u.P t ∧ y.bad t = u.bad t

namespace Comparison
variable {K : Cut} {E : Set Record} {x u y : View}
variable (D : Comparison K E x u y) (h : aux K y = aux K x)
include D h

theorem moved {r : Record} (hr : r ∈ E) {t : ℕ} (ht : masked K r t) :
    y.P t = u.P t ∧ y.bad t = false ∧ u.bad t = false := by
  obtain ⟨b,e,hs⟩ := D.mask r hr
  exact no_full hs (D.reach r hr) (D.close _) h t ht

theorem vertical {t : ℕ} (ht : t < K.n) : y.P t = u.P t ∧ y.bad t = u.bad t := by
  by_cases hm : ∃ r ∈ E, masked K r t
  · obtain ⟨r,hr,hm⟩ := hm
    obtain ⟨a,b,c⟩ := D.moved h hr hm
    exact ⟨a,b.trans c.symm⟩
  exact D.still _ ht (fun r hr hh => hm ⟨r,hr,hh⟩)

theorem triggered {r : Record} (hr : r ∈ E) :
    x.bad r.last = true ∧ u.bad r.last = true := by
  by_contra neg
  have he := D.horizontal r hr (not_and_or.mp neg)
  apply pulse (D.reach r hr) (cell K x r.bit) (cell K y r.bit) _ _
    (congrArg Prod.snd (congrFun h r.bit))
  · intro t ht hn
    unfold cell
    by_cases ha : K.ρ t = r.bit
    · have hm := D.rest t ht (by
        intro s hs hl
        have eq := D.side s hs
        rw [hl,ha] at eq
        exact hn (hl.symm.trans (D.distinct r hr s hs eq.symm)))
      rw [(D.vertical h ht).1,hm.1]
    rw [ite_eq_right ha,ite_eq_right ha]
  · unfold cell
    rw [ite_eq_left (D.side r hr),ite_eq_left (D.side r hr),← neg_left,spin_right,
      (D.vertical h (D.reach r hr)).1]
    exact he

theorem unchanged {t : ℕ} (ht : t < K.n) : y.bad t = x.bad t := by
  rw [(D.vertical h ht).2]
  by_cases ha : ∃ r ∈ E, r.last = t
  · obtain ⟨r,hr,rfl⟩ := ha
    obtain ⟨a,b⟩ := D.triggered h hr
    exact b.trans a.symm
  exact (D.rest t ht (fun r hr hh => ha ⟨r,hr,hh⟩)).2

end Comparison

end Katznelson.Palette
end
end

/-! ## Katznelson.GateChoice -/

/-! The first trigger need not match the profile of the record in every coordinate. Only the particular question asked at its first rank is resolved. -/
section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

def hits (K : Cut) (x : View) (i : ℕ) :=
  (Finset.range K.n).filter (fun t => i ≤ t ∧ x.bad t)

def choice (K : Cut) (x : View) (i : ℕ) : Profile :=
  if h : (hits K x i).Nonempty then K.p ((hits K x i).min' h) else K.fallback

theorem in_hits {K : Cut} {x : View} {i t : ℕ} :
    t ∈ hits K x i ↔ t < K.n ∧ i ≤ t ∧ x.bad t = true := by simp [hits]

theorem choice_same {K : Cut} {x y : View} (h : ∀ t < K.n, y.bad t = x.bad t) :
    choice K y = choice K x := by
  funext i
  have hh : hits K y i = hits K x i := by
    ext t
    rw [in_hits,in_hits]
    by_cases ht : t < K.n
    · rw [h t ht]
    simp [ht]
  simp only [choice,hh]

theorem choice_next {K : Cut} {x : View} {i : ℕ} (h : x.bad i = false) :
    choice K x i = choice K x (i+1) := by
  have hh : hits K x i = hits K x (i+1) := by
    ext t
    rw [in_hits,in_hits]
    by_cases ht : i = t
    · subst i; simp [h]
    rw [show i ≤ t ↔ i+1 ≤ t by omega]
  simp only [choice,hh]

theorem Comparison.bit {K : Cut} {E : Set Record} {x u y : View}
    (D : Comparison K E x u y) (h : aux K y = aux K x)
    {r : Record} (hr : r ∈ E) :
    choice K x r.first (K.k r.first) = r.bit := by
  have hm : r.last ∈ hits K x r.first :=
    in_hits.mpr ⟨D.reach r hr,r.lt.le,(D.triggered h hr).1⟩
  have hn : (hits K x r.first).Nonempty := ⟨_,hm⟩
  let t := (hits K x r.first).min' hn
  have hle : t ≤ r.last := Finset.min'_le _ _ hm
  obtain ⟨ht,hi,hb⟩ := in_hits.mp ((hits K x r.first).min'_mem hn)
  rw [choice,dite_eq_left hn]
  rcases hle.eq_or_lt with he | he
  · change K.p t _ = _
    rw [he,D.answer r hr]
  by_contra hw
  have e := (D.moved h hr (show masked K r t from ⟨hi,he,hw⟩)).2.1
  rw [D.unchanged h ht,hb] at e
  contradiction

end Katznelson.Palette
end
end

/-! ## Katznelson.GateTag -/

/-! The independent randomizing terms cancel in the additive tag. At a low place the signed displacement has residue one before reversal. -/
section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

open Reading
open Finset

def value (K : Cut) (x : View) (i : ℕ) := Reading.unit (choice K x i (K.k i))

def tag (K : Cut) (x : View) : Code :=
  ∑ i ∈ range K.n, (K.z i + (x.w i : ZMod 5) • value K x i)

def spike (i t : ℕ) : ZMod 5 := if t = i then 1 else 0

theorem spike_sum {K : Cut} (x : View) {i : ℕ} (hi : i < K.n) :
    ∑ t ∈ range K.n, spike i t • value K x t = value K x i := by
  simp only [spike,ite_smul,one_smul,zero_smul,sum_ite_eq',mem_range,ite_eq_left hi]

theorem increment {K : Cut} {x y : View} {f : ℕ → ZMod 5}
    (hs : choice K y = choice K x)
    (hd : ∀ i < K.n, (y.w i : ZMod 5) - (x.w i : ZMod 5) = f i) :
    tag K y - tag K x = ∑ i ∈ range K.n, f i • value K x i := by
  rw [tag,tag,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [add_sub_add_left_eq_sub,show value K y i = value K x i by unfold value; rw [hs],
    ← sub_smul,hd i (mem_range.mp hi)]

theorem single_value {K : Cut} {x y : View} {i : ℕ} (hi : i < K.n)
    (hs : choice K y = choice K x)
    (hd : ∀ t < K.n, (y.w t : ZMod 5) - (x.w t : ZMod 5) = spike i t) :
    tag K y - tag K x = value K x i :=
  (increment hs hd).trans (spike_sum x hi)

theorem double_value {K : Cut} {x y : View} {i j : ℕ} (hi : i < K.n) (hj : j < K.n)
    (hs : choice K y = choice K x)
    (hd : ∀ t < K.n, (y.w t : ZMod 5) - (x.w t : ZMod 5) = spike i t - spike j t) :
    tag K y - tag K x = value K x i - value K x j := by
  rw [increment (f:=fun t => spike i t - spike j t) hs hd]
  simp only [sub_smul,Finset.sum_sub_distrib,spike_sum x hi,spike_sum x hj]

theorem residue {M N : ℤ} (h : (M : ZMod 5) = 1) (e : (N : ZMod 5) = 0) (b b' : ℤ) :
    ((M+N*(b'-b) : ℤ) : ZMod 5) = 1 := by simp [h,e]

end Katznelson.Palette
end
end

/-! ## Katznelson.GatePrint -/

/-! A finite palette, independent of the cutoff. The address hypotheses refer only to integer digits and local moves if their carries vanish. -/
section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

open Carry Reading

abbrev Aux := Tags × (Bool → Label × Label)
abbrev Paint := Aux × Code

structure Canvas where
  cut : ℤ → Cut
  view : ℤ → View
  carry : ℤ → Tags

namespace Canvas
variable (C : Canvas)

def J (a : ℤ) : Aux := (C.carry a,aux (C.cut a) (C.view a))
def Z (a : ℤ) := tag (C.cut a) (C.view a)
def color (a : ℤ) : Paint := (C.J a,C.Z a)

def Addressed (a b : ℤ) (E : Set Record) (f : ℕ → ZMod 5) : Prop :=
  ∃ l : List Place, Keys (l.filterMap Place.key) ∧ b = a + displacement l ∧
    C.carry a = total l a ∧ C.carry b = total l b ∧
    (Direct l a → C.cut b = C.cut a ∧
      (∃ u, Comparison (C.cut a) E (C.view a) u (C.view b)) ∧
      ∀ t < (C.cut a).n, ((C.view b).w t : ZMod 5) - ((C.view a).w t : ZMod 5) = f t)

variable {C} {a b : ℤ} {E : Set Record} {f : ℕ → ZMod 5}

theorem decode (d : C.Addressed a b E f) (h : C.J b = C.J a) :
    C.Z b - C.Z a = ∑ i ∈ Finset.range (C.cut a).n, f i • value (C.cut a) (C.view a) i ∧
    ∀ r ∈ E, r.first < (C.cut a).n ∧ value (C.cut a) (C.view a) r.first = Reading.unit r.bit := by
  obtain ⟨l,hl,hd,ha,hb,hs⟩ := d
  have hg : C.carry b = C.carry a := congrArg Prod.fst h
  rw [ha,hb,hd] at hg
  obtain ⟨hk,⟨u,D⟩,hw⟩ := hs (carry_test l hl a hg)
  have he : aux (C.cut b) (C.view b) = aux (C.cut a) (C.view a) := congrArg Prod.snd h
  rw [hk] at he
  refine ⟨?_,fun r hr => ⟨r.lt.trans (D.reach r hr),?_⟩⟩
  · unfold Z
    rw [hk]
    exact increment (choice_same fun _ ht => D.unchanged he ht) hw
  rw [value,D.bit he hr]

end Canvas

end Katznelson.Palette
end
end

/-! ## Katznelson.GateRule -/

/-! Lemma 11.1, including the orientation change from signed differences to positive distances. -/
section
noncomputable section
namespace Katznelson.Palette
open Spin FiniteRotation
open scoped Real Quaternion

open Reading
namespace Canvas
variable {C : Canvas}

theorem single (r : Record) (a : ℤ)
    (d : C.Addressed a (a+r.d) {r} (spike r.first)) :
    C.J (a+r.d) = C.J a → C.Z (a+r.d) - C.Z a = Reading.unit r.bit := by
  intro h
  obtain ⟨he,hs⟩ := decode d h
  obtain ⟨hr,hv⟩ := hs r (Set.mem_singleton _)
  exact he.trans ((spike_sum _ hr).trans hv)

theorem double (r s : Record) (hne : r.bit ≠ s.bit) (a : ℤ)
    (d : C.Addressed a (a+(r.d-s.d)) {r,s} (fun t => spike r.first t - spike s.first t)) :
    C.color (a+(r.d-s.d)) ≠ C.color a := by
  intro h
  obtain ⟨he,hs⟩ := decode d (congrArg Prod.fst h)
  obtain ⟨hr,hv⟩ := hs r (by simp)
  obtain ⟨hw,hu⟩ := hs s (by simp)
  have hz : C.Z (a+(r.d-s.d)) = C.Z a := congrArg Prod.snd h
  simp only [hz,sub_self,sub_smul,Finset.sum_sub_distrib,spike_sum _ hr,spike_sum _ hw,
    hv,hu] at he
  exact hne (unit_inj (sub_eq_zero.mp he.symm))

theorem proper (r s : Record) (hne : r.bit ≠ s.bit)
    (d : ∀ a, C.Addressed a (a+(r.d-s.d)) {r,s}
      (fun t => spike r.first t - spike s.first t)) (a : ℤ) :
    C.color (a+((r.d-s.d).natAbs : ℤ)) ≠ C.color a := by
  rw [Int.natCast_natAbs]
  rcases le_total 0 (r.d-s.d) with hp|hm
  · rw [abs_of_nonneg hp]
    exact double r s hne a (d a)
  rw [abs_of_nonpos hm]
  have h := double r s hne _ (d (a+ -(r.d-s.d)))
  rw [neg_add_cancel_right] at h
  exact Ne.symm h

end Canvas

end Katznelson.Palette
end
end

/-! ## Katznelson.CutLimit -/

/-! A single compact limit, followed by one minimal subsystem. All eventual closed constraints are imposed on this same subsystem. -/
section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

variable {Y : Type} [TopologicalSpace Y] (T : System Y) (u : ℕ → Y)

def beyond (n : ℕ) := {x | ∃ m ≥ n, ∃ a, x = T a (u m)}
def limit := ⋂ n, closure (beyond T u n)

theorem limit_invariant : T.Invariant (limit T u) := by
  intro i x hx
  refine mem_iInter.mpr fun n => ?_
  have h : MapsTo (T i) (beyond T u n) (beyond T u n) := by
    rintro _ ⟨m,hm,a,rfl⟩
    exact ⟨m,hm,i+a,(T.add i a _).symm⟩
  exact h.closure (T.cont i) (mem_iInter.mp hx n)

theorem limit_ne [CompactSpace Y] : (limit T u).Nonempty := by
  apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
  · intro i j
    refine ⟨max i j,closure_mono ?_,closure_mono ?_⟩
    · rintro x ⟨m,hm,h⟩
      exact ⟨m,le_trans (le_max_left ..) hm,h⟩
    rintro x ⟨m,hm,h⟩
    exact ⟨m,le_trans (le_max_right ..) hm,h⟩
  · exact fun i => ⟨_,subset_closure ⟨i,le_rfl,0,rfl⟩⟩
  · exact fun _ => isClosed_closure.isCompact
  · exact fun _ => isClosed_closure

structure Core where
  space : Set Y
  sub : space ⊆ limit T u
  closed : IsClosed space
  ne : space.Nonempty
  invariant : T.Invariant space
  minimal : (T.Restricted space invariant).Minimal

theorem core_exists [CompactSpace Y] : Nonempty (Core T u) := by
  obtain ⟨B,hs,hn,hc,hi,hm⟩ := System.min_inside (limit_ne T u)
    (isClosed_iInter (fun _ => isClosed_closure)) (limit_invariant T u)
  exact ⟨⟨B,hs,hc,hn,hi,hm⟩⟩

end Katznelson.Limit
end
end

/-! ## Katznelson.CutCore -/

/-! Retain only the finite colors, selected profiles and low digits in the displayed alphabet. All are continuous observations of these names. -/
section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

namespace Core
variable {Y : Type} [TopologicalSpace Y] {T : System Y} {u : ℕ → Y}
variable (C : Core T u)

instance inhabited : Nonempty C.space := C.ne.to_subtype
instance compact [CompactSpace Y] : CompactSpace C.space := isCompact_iff_compactSpace.mp C.closed.isCompact
abbrev act := T.Restricted _ C.invariant

theorem pass {A : Set Y} (hc : IsClosed A)
    (h : ∀ᶠ n in atTop, ∀ a : ℤ, T a (u n) ∈ A) (x : C.space) :
    x.val ∈ A := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  have hs : beyond T u k ⊆ A := by
    rintro _ ⟨m,hm,a,rfl⟩
    exact hk m hm a
  exact closure_minimal hs hc (mem_iInter.mp (C.sub x.property) k)

end Core

abbrev Letter (V : ℕ → ℕ) := Paint × (ℕ → Profile) × (∀ i : ℕ, Fin (V i))
abbrev Stream (V : ℕ → ℕ) := ℤ → Letter V
abbrev move (V : ℕ → ℕ) := System.shift (Letter V)

def paint {V : ℕ → ℕ} (x : Stream V) := (x 0).1
def answer {V : ℕ → ℕ} (i : ℕ) (x : Stream V) := (x 0).2.1 i
def digit {V : ℕ → ℕ} (i : ℕ) (x : Stream V) : ℤ := ((x 0).2.2 i).val

variable {V : ℕ → ℕ}

theorem paint_cont : Continuous (paint (V:=V)) := (continuous_apply (0:ℤ)).fst
theorem answer_cont (i : ℕ) : Continuous (answer (V:=V) i) :=
  (continuous_apply i).comp (continuous_apply (0:ℤ)).snd.fst
theorem digit_cont (i : ℕ) : Continuous (digit (V:=V) i) :=
  (continuous_of_discreteTopology (f:=fun a : Fin (V i) => (a.val:ℤ))).comp
    ((continuous_apply i).comp (continuous_apply (0:ℤ)).snd.snd)

theorem compact_stream : CompactSpace (Stream V) := by unfold Stream Letter Paint Aux; infer_instance
theorem stream_metrizable {B : Type} [TopologicalSpace B] [CompactSpace B]
    [MetrizableSpace B] : MetrizableSpace (ℤ → B) := by infer_instance

theorem metric_stream : MetrizableSpace (Stream V) := by
  have h : MetrizableSpace (Letter V) := by unfold Letter; infer_instance
  exact stream_metrizable (B := Letter V)
theorem discrete_paint : DiscreteTopology Paint := by unfold Paint Aux; infer_instance

end Katznelson.Limit
end
end

/-! ## Katznelson.CutLens -/

/-! Discrete color observations yield a lens for the two closed tests and a clopen witness. -/
section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

def idx (a : Aux) : ℕ := (Fintype.equivFin Aux a).val
theorem idx_inj : Function.Injective idx :=
  Fin.val_injective.comp (Fintype.equivFin Aux).injective

variable {X : Type} [TopologicalSpace X]

theorem closed_pair (f : X → Paint) (hc : Continuous f) (q : Paint → Paint → Prop) :
    IsClosed {w : X × X | q (f w.1) (f w.2)} :=
  (isClosed_discrete {w : Paint × Paint | q w.1 w.2}).preimage
    ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))

def lens (f : X → Paint) (hc : Continuous f) : Lens X where
  J x := idx (f x).1
  Z x := (f x).2
  closed a := closed_pair f hc (fun x y => idx x.1 = idx y.1 ∧ y.2 - x.2 = Reading.unit a)
  loose a := closed_pair f hc (fun x y => idx x.1 = idx y.1 → y.2 - x.2 = Reading.unit a)

theorem cylinder [Nonempty X] (T : System X) {R : Set ℕ}
    {f : X → Paint} (hc : Continuous f)
    (sep : ∀ d ∈ R, ∀ x, f (T d x) ≠ f x) :
    ∃ U : Set X, IsClopen U ∧ U.Nonempty ∧ ¬ T.Returns R U := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨f ⁻¹' {f x},⟨(isClosed_discrete _).preimage hc,
    (isOpen_discrete _).preimage hc⟩,⟨x,rfl⟩,?_⟩
  rintro ⟨n,hn,_,y,hy,hz⟩
  exact sep n hn y ((show f (T n y) = f x from hz).trans (Eq.symm hy))

end Katznelson.Limit
end
end

/-! ## Katznelson.CutRegular -/

/-! Both implications of Lemma 11.1 survive on the same minimal system. No claim about an invariant law is required for these conclusions. -/
section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

variable {V : ℕ → ℕ}
abbrev Model (u : ℕ → Stream V) := Core (move V) u

def Core.eye {u : ℕ → Stream V} (C : Model u) :=
  lens (fun x : C.space => paint x.val) (paint_cont.comp continuous_subtype_val)

def Success (p q : Paint) (a : Bool) : Prop :=
  p.1 = q.1 → q.2 - p.2 = Reading.unit a

def Regular (D : Archive) (u : ℕ → Stream V) :=
  (∀ r ∈ D.records, ∀ᶠ n in atTop, ∀ t, Success (u n t).1 (u n (t+r.d)).1 r.bit) ∧
  (∀ d ∈ D.forbidden, ∀ᶠ n in atTop, ∀ t, (u n (t+d)).1 ≠ (u n t).1)

theorem end_pair {u : ℕ → Stream V} (C : Model u) (s : ℤ)
    (q : Paint → Paint → Prop)
    (h : ∀ᶠ n in atTop, ∀ t, q (u n t).1 (u n (t+s)).1) (x : C.space) :
    q (paint x.val) (paint (C.act s x).val) := by
  let f (y : Stream V) := (paint y,paint (move V s y))
  have hc : Continuous f := paint_cont.prodMk (paint_cont.comp ((move V).cont _))
  apply C.pass (A:=f ⁻¹' {p | q p.1 p.2}) ((isClosed_discrete _).preimage hc) _ x
  filter_upwards [h] with n hn
  intro t
  change q (u n (0+t)).1 (u n (0+s+t)).1
  simpa [add_comm s t] using hn t

theorem regular {u : ℕ → Stream V} (C : Model u) {D : Archive} (h : Regular D u) :
    C.eye.Rule D C.act ∧
    ∃ U : Set C.space, IsClopen U ∧ U.Nonempty ∧ ¬ C.act.Returns D.forbidden U := by
  constructor
  · intro r hr x he
    have ha := end_pair C r.d (fun x y => Success x y r.bit) (h.1 r hr) x
    exact ha (idx_inj he)
  apply cylinder C.act (f:=fun x => paint x.val) (paint_cont.comp continuous_subtype_val)
  intro n hn x
  exact end_pair C n (fun p q => q ≠ p) (h.2 n hn) x

theorem no_zero {u : ℕ → Stream V} {D : Archive} (h : Regular D u) : 0 ∉ D.forbidden := by
  intro he
  obtain ⟨n,hn⟩ := (h.2 0 he).exists
  simpa using hn 0

end Katznelson.Limit
end
end

/-! ## Katznelson.CutReader -/

/-! The common lag and the cut condition are read through finite, discrete observations. In particular the signed-coordinate tie rule causes no continuity assumption. -/
section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

variable {V : ℕ → ℕ} {u : ℕ → Stream V} {D : Archive} {L : ℕ → ℕ}

structure Schedule (D : Archive) (L : ℕ → ℕ) {V : ℕ → ℕ} (u : ℕ → Stream V) where
  M : ℕ → ℕ
  lo : ℕ → ℤ
  hi : ℕ → ℤ
  rare : Tendsto (fun i => (M i : ℝ≥0∞) / V i) atTop (𝓝 0)
  inspect : ∀ i, ∀ᶠ n in atTop, ∀ t : ℤ,
    let x := move V t (u n)
    let w := digit i x
    let y := move V (L i) x
    w + M i < V i → Carry.lowTag (V i) (lo i) (hi i) (w + M i) =
      Carry.lowTag (V i) (lo i) (hi i) w →
    (paint x).1 = (paint y).1 ∧ (paint y).2 - (paint x).2 = Reading.unit (answer i x (D.question i))

def Schedule.reader (H : Schedule D L u) (C : Model u) : Reader C.eye C.act D L where
  b i x := answer i x.val
  w i x := digit i x.val
  V := V
  M := H.M
  lo := H.lo
  hi := H.hi
  rare := H.rare
  lt i x := Int.ofNat_lt.mpr ((x.val 0).2.2 i).isLt
  read := by
    intro i x h1 h2
    let f (w : Stream V) := (digit i w,answer i w (D.question i),paint w,paint (move V (L i) w))
    have hc : Continuous f := (digit_cont _).prodMk
      (((continuous_apply _).comp (answer_cont i)).prodMk
       (paint_cont.prodMk (paint_cont.comp ((move V).cont _))))
    let A : Set (ℤ × Bool × Paint × Paint) := {z | z.1 + H.M i < V i →
      Carry.lowTag (V i) (H.lo i) (H.hi i) (z.1 + H.M i) =
        Carry.lowTag (V i) (H.lo i) (H.hi i) z.1 →
      z.2.2.1.1 = z.2.2.2.1 ∧ z.2.2.2.2 - z.2.2.1.2 = Reading.unit z.2.1}
    have ht := C.pass (A:=f ⁻¹' A) ((isClosed_discrete A).preimage hc) (H.inspect i) x
    obtain ⟨a,b⟩ := ht h1 h2
    exact ⟨congrArg idx a,b⟩

end Katznelson.Limit
end
end

/-! ## Katznelson.CutAverage -/

/-! Uniform finite-window bounds pass to the integral of every invariant law on a minimal limit. -/
section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

variable {Y : Type} [TopologicalSpace Y] {T : System Y} {u : ℕ → Y}

def avg (T : System Y) (m : ℕ) (f : Y → ℝ) (x : Y) :=
  (∑ i ∈ Finset.range m, f (T i x)) / m

theorem avg_cont {f : Y → ℝ} (hf : Continuous f) (m : ℕ) : Continuous (avg T m f) :=
  (continuous_finsetSum (Finset.range m) (fun i _ => hf.comp (T.cont i))).div_const _

def Envelope (T : System Y) (u : ℕ → Y) (f : Y → ℝ) (ε : ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ᶠ n in atTop, ∀ t : ℤ, |avg T m f (T t (u n))| ≤ ε

namespace Core
variable [MeasurableSpace Y] [BorelSpace Y] {C : Core T u} {μ : ProbabilityMeasure C.space}

theorem avg_integral (hμ : C.act.InvariantLaw μ) (m : ℕ) (hm : 0 < m)
    {f : Y → ℝ} (hf : Integrable (fun x : C.space => f x.val) (μ : Measure C.space)) :
    (∫ x, avg T m f x.val ∂(μ : Measure C.space)) =
      ∫ x, f x.val ∂(μ : Measure C.space) := by
  let g (x : C.space) := f x.val
  have hi (i : ℕ) : Integrable (fun x : C.space => f (T i x.val)) (μ : Measure C.space) :=
    (hμ i).integrable_comp_of_integrable hf
  have he (i : ℕ) : (∫ x, f (T i x.val) ∂(μ : Measure C.space)) =
      ∫ x, f x.val ∂(μ : Measure C.space) :=
    (hμ i).integral_comp (C.act.homeo i).measurableEmbedding g
  unfold avg
  rw [integral_div,integral_finsetSum _ (fun i _ => hi i)]
  simp only [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

variable [CompactSpace Y]

theorem average_bound (hμ : C.act.InvariantLaw μ) {f : Y → ℝ} {ε : ℝ}
    (hf : Continuous f) (h : Envelope T u f ε) :
    |∫ x, f x.val ∂(μ : Measure C.space)| ≤ ε := by
  obtain ⟨m,hm,he⟩ := h
  have ha := avg_cont (T:=T) hf m
  have hi : Integrable (fun x : C.space => avg T m f x.val) (μ : Measure C.space) :=
    (ha.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← avg_integral hμ m hm ((hf.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  apply abs_integral_le_integral_abs.trans
  have hb := integral_mono hi.abs (integrable_const ε)
    (fun x => C.pass (isClosed_le ha.abs continuous_const) he x)
  simpa using hb

end Core

end Katznelson.Limit
end
end

/-! ## Katznelson.CutCount -/

/-! Open-event visit counts: the upper bound passes to the limit by lower semicontinuity, even for a full-profile mismatch. -/
section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

variable {Y : Type} [TopologicalSpace Y] {T : System Y} {u : ℕ → Y}

def Frequency (T : System Y) (u : ℕ → Y) (A : Set Y) (r : ℝ≥0∞) :=
  ∃ m : ℕ, 0 < m ∧ ∀ᶠ n in atTop, ∀ a : ℤ,
    ∑ i ∈ Finset.range m, (A.indicator (fun _ => (1:ℝ))) (T i (T a (u n))) ≤ r.toReal * m

theorem upper {A : Set Y} (ha : IsOpen A) (m : ℕ) (b : ℝ) :
    IsClosed {x : Y | ∑ i ∈ Finset.range m,
      (A.indicator (fun _ => (1:ℝ))) (T i x) ≤ b} := by
  have h (i : ℕ) : LowerSemicontinuous
      (fun x => A.indicator (fun _ => (1:ℝ)) (T i x)) := by
    exact (ha.preimage (T.cont i)).lowerSemicontinuous_indicator zero_le_one
  exact (lowerSemicontinuous_sum (a:=Finset.range m) (fun i _ => h i)).isClosed_preimage b

namespace Core
variable [MeasurableSpace Y] [BorelSpace Y] {C : Core T u} {μ : ProbabilityMeasure C.space}

theorem visits (hμ : C.act.InvariantLaw μ) {A : Set Y} (ha : IsOpen A) {r : ℝ≥0∞}
    (hr : Frequency T u A r) : (μ : Measure C.space) {x | x.val ∈ A} ≤ r := by
  by_cases hin : r = ∞
  · rw [hin]; exact le_top
  obtain ⟨m,hm,h⟩ := hr
  let g := A.indicator (fun _ => (1:ℝ))
  have hpre : MeasurableSet {x : C.space | x.val ∈ A} :=
    ha.measurableSet.preimage measurable_subtype_coe
  have hf : Integrable (fun x : C.space => g x.val) (μ : Measure C.space) :=
    (integrable_const (1:ℝ)).indicator hpre
  have hb (x : C.space) : avg T m g x.val ≤ r.toReal :=
    (div_le_iff₀ (by positivity : (0:ℝ) < m)).mpr (C.pass (upper ha m _) h x)

  have hi : Integrable (fun x : C.space => avg T m g x.val) (μ : Measure C.space) :=
    (integrable_finsetSum _ (fun (i : ℕ) _ => show Integrable
      (fun x : C.space => g (T i x.val)) (μ : Measure C.space) from
      (hμ i).integrable_comp_of_integrable hf)).div_const _
  have he := integral_mono hi (integrable_const _) hb
  rw [avg_integral hμ m hm hf,integral_const] at he
  have eq : (∫ x, g x.val ∂(μ : Measure C.space)) =
      (μ : Measure C.space).real {x | x.val ∈ A} := integral_indicator_one hpre
  rw [eq] at he
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) hin).mp
  simpa [Measure.real] using he

end Core

end Katznelson.Limit
end
end

/-! ## Katznelson.CutBlock -/

/-! Finite sums on the integer line, using the shift convention of the dynamical system. -/
section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

open Finset

def block (m : ℕ) (f : ℤ → ℝ) (x : ℤ) := ∑ i ∈ range m, f (i+x)

theorem block_add (m k : ℕ) (f : ℤ → ℝ) (x : ℤ) :
    block (m+k) f x = block m f x + block k f (m+x) := by
  unfold block
  rw [sum_range_add]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_add,add_comm (m:ℤ) j,add_assoc]

theorem starts (m : ℕ) (f : ℤ → ℝ) (per : ∀ x : ℤ, f (m+x) = f x) (x : ℤ) :
    block m f x = block m f 0 := by
  have hs (a : ℤ) : block m f (1+a) = block m f a := by
    have h := block_add 1 m f a
    rw [add_comm 1 m,block_add m 1] at h
    simp [block,per] at h
    simp only [block]
    linarith
  induction x using Int.induction_on with
  | zero => rfl
  | succ i hi => rw [add_comm,hs,hi]
  | pred i hi => rw [← hs,show 1+(-(i:ℤ)-1) = -(i:ℤ) by ring,hi]

theorem tile (l m : ℕ) (f : ℤ → ℝ) (x : ℤ) :
    block (l*m) f x = ∑ j ∈ range l, block m f ((j:ℤ)*m+x) := by
  induction l with
  | zero => simp [block]
  | succ l ih => rw [Nat.succ_mul,block_add,ih,sum_range_succ,Nat.cast_mul]

end Katznelson.Limit
end
end

/-! ## Katznelson.CutDigits -/

/-! Exact low digit statistics by tiling one period; no independence assumptions on the colored limit. -/
section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

def raw (d v : ℕ) (x : ℤ) := (x / (d:ℤ)) % (v:ℤ)

theorem periodic (d v : ℕ) (hd : 0 < d) (z : ℤ) :
    raw d v ((↑(v*d):ℤ)+z) = raw d v z := by
  rw [raw,raw,Nat.cast_mul,add_comm,Int.add_mul_ediv_right _ _ (by omega),
    Int.add_emod_right]

theorem at_tile {m v d j : ℕ} (hd : 0 < d) (hm : m < v) (hj : j < d) :
    raw d v (j+(m:ℤ)*d) = m := by
  rw [raw,Int.add_mul_ediv_right _ _ (by omega),
    Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add,Int.emod_eq_of_lt (by omega) (by omega)]

theorem digit_sum {d v : ℕ} (hd : 0 < d) (a : ℤ) (f : ℤ → ℝ) :
    block (v*d) (fun z => f (raw d v z)) a =
      ∑ j ∈ Finset.range v, (d:ℝ) * f j := by
  rw [starts (v*d) (fun z => f (raw d v z)) (fun x => congrArg f (periodic d v hd x)),tile]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [block,add_zero]
  rw [Finset.sum_congr rfl (g:=fun _ => f j)
    (fun i hi => congrArg f (at_tile hd (Finset.mem_range.mp hj) (Finset.mem_range.mp hi)))]
  simp

theorem digit_hit {d v : ℕ} (hd : 0 < d) (a b : ℤ) :
    block (v*d) (fun z => if raw d v z = b then 1 else 0) a ≤ d := by
  rw [digit_sum (v:=v) hd a (fun i => if i = b then 1 else 0)]
  by_cases hb : 0 ≤ b
  · rw [← Int.toNat_of_nonneg hb]
    simp only [Int.natCast_inj,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq']
    split <;> first | exact le_rfl | positivity
  simp [show ∀ i : ℕ, (i:ℤ) ≠ b from fun i => by omega]

variable {V : ℕ → ℕ} {u : ℕ → Stream V}

theorem uniform {i d : ℕ} (hd : 0 < d) (hv : 0 < V i)
    (h : ∀ᶠ n in atTop, ∀ a : ℤ, digit i (move V a (u n)) = raw d (V i) a) (b : ℤ) :
    Frequency (move V) u {x | digit i x = b} (V i : ℝ≥0∞)⁻¹ := by
  refine ⟨V i*d,by positivity,?_⟩
  filter_upwards [h] with n hn
  intro a
  simp only [← (move V).add,Set.indicator,mem_ofPred_eq,hn,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,Nat.cast_mul]
  rw [inv_mul_cancel_left₀ (by positivity : (V i : ℝ) ≠ 0)]
  exact digit_hit hd a b

end Katznelson.Limit
end
end

/-! ## Katznelson.CutStop -/

/-! There are at most |s| starting residues from which a signed shift s crosses a chosen block boundary. -/
section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

def badEnd (d : ℕ) (s : ℤ) (r : ℤ) : Prop := r+s < 0 ∨ (d:ℤ) ≤ r+s

instance (d : ℕ) (s r : ℤ) : Decidable (badEnd d s r) := by unfold badEnd; infer_instance

theorem ends_size (d : ℕ) (s : ℤ) :
    ((Finset.range d).filter (fun i : ℕ => badEnd d s i)).card ≤ s.natAbs := by
  by_cases hs : 0 ≤ s
  · apply le_trans (b:=(Finset.Ico (d-s.natAbs) d).card)
    · apply Finset.card_le_card
      intro i hi
      rw [Finset.mem_filter,Finset.mem_range] at hi
      unfold badEnd at hi
      rw [Finset.mem_Ico]
      omega
    rw [Nat.card_Ico]
    omega
  apply le_trans (b:=(Finset.range s.natAbs).card)
  · apply Finset.card_le_card
    intro i hi
    rw [Finset.mem_filter,Finset.mem_range] at hi
    unfold badEnd at hi
    rw [Finset.mem_range]
    omega
  exact Finset.card_range _ |>.le

theorem ends_period (d : ℕ) (s a : ℤ) :
    block d (fun z => if badEnd d s (z%d) then 1 else 0) a ≤ s.natAbs := by
  let f (u : ℤ) : ℝ := if badEnd d s u then 1 else 0
  rw [starts d (fun z => f (z%d)) (by intro x; rw [add_comm,Int.add_emod_right])]
  have he : block d (fun z => f (z%d)) 0 = ∑ i ∈ Finset.range d, f i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [add_zero]
    exact congrArg f (Int.emod_eq_of_lt (by omega) (by omega))
  rw [he]
  simp only [f,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast ends_size d s

theorem no_carry {d : ℕ} (hd : 0 < d) (s a : ℤ) (h : ¬ badEnd d s (a%d)) :
    (s+a)/(d:ℤ) = a/(d:ℤ) := by
  have he := Int.emod_add_mul_ediv a d
  rw [show s+a = (a%d+s)+d*(a/d) by omega,Int.add_mul_ediv_left _ _ (by omega)]
  unfold badEnd at h
  rw [Int.ediv_eq_zero_of_lt (by omega) (by omega),zero_add]

variable {V : ℕ → ℕ} {u : ℕ → Stream V}

def ConstantBlock (u : ℕ → Stream V) (d i : ℕ) : Prop :=
  ∀ᶠ n in atTop, ∀ a b : ℤ, a/(d:ℤ) = b/(d:ℤ) →
    answer i (move V a (u n)) = answer i (move V b (u n))

theorem shift_freq {d i : ℕ} (hd : 0 < d) (h : ConstantBlock u d i) (s : ℤ) :
    Frequency (move V) u {x | answer i (move V s x) ≠ answer i x}
      ((s.natAbs : ℝ≥0∞) / d) := by
  refine ⟨d,hd,?_⟩
  filter_upwards [h] with n hn
  intro a
  rw [ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast,
    div_mul_cancel₀ _ (by positivity)]
  apply le_trans _ (ends_period d s a)
  apply Finset.sum_le_sum
  intro i' _
  simp only [← (move V).add,indicator,mem_ofPred_eq]
  split
  · next h =>
    rw [ite_eq_left (show badEnd d s ((i'+a)%d) by
      by_contra e
      apply h
      rw [← (move V).add,← (move V).add,← (move V).add]
      exact hn _ _ (by rw [add_assoc]; exact no_carry hd _ _ e))]
  split <;> norm_num

end Katznelson.Limit
end
end

/-! ## Katznelson.CutMoment -/

/-! A sufficient finite criterion for uniqueness, using bounded predictors of test averages. The predictor is allowed to change at every cutoff. -/
section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

structure Moment {V : ℕ → ℕ} (u : ℕ → Stream V) (F : Stream V → ℝ) where
  predictor : ℕ → Profile → ℝ
  cont : ∀ i, Continuous (predictor i)
  B : ℝ
  bound : ∀ i p, |predictor i p| ≤ B
  error : ℕ → ℝ
  vanish : Tendsto error atTop (𝓝 0)
  compare : ∀ i, Envelope (move V) u (fun x => F x - predictor i (answer i x)) (error i)

variable {V : ℕ → ℕ} {u : ℕ → Stream V} {C : Model u}
   [MeasurableSpace (Stream V)] [BorelSpace (Stream V)] {p : Profile}
   {μ ν : ProbabilityMeasure C.space} {F : Stream V → ℝ}

def assigned (C : Model u) (p : Profile) (μ : ProbabilityMeasure C.space) :=
  Settles (fun i x => answer i x.val) p μ

theorem predicted (H : Moment u F) (hp : assigned C p μ) :
    Tendsto (fun i => ∫ x, H.predictor i (answer i x.val) - H.predictor i p ∂(μ : Measure C.space))
      atTop (𝓝 0) := by
  let f (i : ℕ) (x : C.space) := H.predictor i (answer i x.val) - H.predictor i p
  have hc (i : ℕ) : Continuous (f i) :=
    ((H.cont i).comp ((answer_cont i).comp continuous_subtype_val)).sub continuous_const
  have hb (i : ℕ) (x : C.space) : ‖f i x‖ ≤ H.B+H.B := by
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (H.bound i _) (H.bound i _))
  have he : ∀ᵐ x ∂(μ : Measure C.space), Tendsto (fun i => f i x) atTop (𝓝 0) := by
    filter_upwards [hp] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with i hi
    simp [f,hi]
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (F:=f) (f:=fun _ => (0:ℝ)) (fun _ => H.B+H.B) (fun i => (hc i).aestronglyMeasurable)
      (integrable_const _) (fun i => Filter.Eventually.of_forall (hb i)) he

theorem expectation (H : Moment u F) (hc : Continuous F) (hμ : C.act.InvariantLaw μ)
    (hp : assigned C p μ) :
    Tendsto (fun i => H.predictor i p) atTop (𝓝 (∫ x, F x.val ∂(μ : Measure C.space))) := by
  have : CompactSpace (Stream V) := compact_stream
  let G (i : ℕ) (x : Stream V) := H.predictor i (answer i x)
  have hg (i : ℕ) : Continuous (G i) := (H.cont i).comp (answer_cont i)
  have hi (i : ℕ) : Integrable (fun x : C.space => G i x.val) (μ : Measure C.space) :=
    ((hg i).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi' : Integrable (fun x : C.space => F x.val) (μ : Measure C.space) :=
    (hc.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let a (i : ℕ) := ∫ x, F x.val - G i x.val ∂(μ : Measure C.space)
  have ha : Tendsto a atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun i => ?_) H.vanish
    rw [Real.norm_eq_abs]
    exact Core.average_bound hμ (hc.sub (hg i)) (H.compare i)
  have ht := (tendsto_const_nhds (x:=∫ x, F x.val ∂(μ : Measure C.space))).sub (ha.add (predicted H hp))
  rw [zero_add,sub_zero] at ht
  apply ht.congr
  intro i
  change _ - (a i + (∫ x, G i x.val - H.predictor i p ∂(μ : Measure C.space))) = _
  rw [show a i = _ from integral_sub hi' (hi i),integral_sub (hi i) (integrable_const _),
    integral_const]
  simp

theorem unique (hm : ∀ F, Continuous F → Nonempty (Moment u F))
    (hμ : C.act.InvariantLaw μ) (hν : C.act.InvariantLaw ν)
    (hp : assigned C p μ) (hq : assigned C p ν) : μ = ν := by
  have : MetrizableSpace (Stream V) := metric_stream
  have : CompactSpace (Stream V) := compact_stream
  apply ProbabilityMeasure.toMeasure_injective
  apply (MeasurableEmbedding.subtype_coe C.closed.measurableSet).map_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable]
  obtain ⟨H⟩ := hm f f.continuous
  exact tendsto_nhds_unique (expectation H f.continuous hμ hp)
    (expectation H f.continuous hν hq)

end Katznelson.Limit
end
end

/-! ## Katznelson.CutStats -/

/-! Convert finite statistical data into all the hypotheses on the invariant laws. The summability tests need no independence. -/
section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

variable {V : ℕ → ℕ} {u : ℕ → Stream V} {D : Archive} {L : ℕ → ℕ} {S : Set Profile}

structure Statistics (u : ℕ → Stream V) (S : Set Profile) : Prop where
  inside : ∀ i : ℕ, ∀ᶠ n in atTop, ∀ t : ℤ, answer i (move V t (u n)) ∈ S
  digit_bounds : ∀ i z, Frequency (move V) u {x | digit i x = z} (V i : ℝ≥0∞)⁻¹
  jumps : ∃ r : ℕ → ℝ≥0∞, ∑' i, r i ≠ ∞ ∧
    ∀ i, Frequency (move V) u {x | answer i x ≠ answer (i+1) x} (r i)
  shifts : ∀ s : ℤ, ∃ r : ℕ → ℝ≥0∞, ∑' i, r i ≠ ∞ ∧
    ∀ i, Frequency (move V) u {x | answer i (move V s x) ≠ answer i x} (r i)
  predictions : ∀ F, Continuous F → Nonempty (Moment u F)

theorem labels [MeasurableSpace (Stream V)] [BorelSpace (Stream V)]
    (C : Model u) (W : Schedule D L u) (H : Statistics u S) (hS : IsClosed S) :
    Nonempty (Labels (W.reader C) S) := by
  have : MetrizableSpace (Stream V) := metric_stream
  have : CompactSpace (Stream V) := compact_stream
  obtain ⟨r,hr,hb⟩ := H.jumps
  refine Reading.assemble _ (fun i => (answer_cont i).comp continuous_subtype_val)
    (fun i x => C.pass (hS.preimage (answer_cont i)) (H.inside i) x)
    ?_ r hr ?_ ?_ ?_
  · intro μ hμ i z
    exact Core.visits hμ ((isOpen_discrete {z}).preimage (digit_cont i)) (H.digit_bounds i z)
  · intro μ hμ i
    exact Core.visits hμ (isOpen_ne_fun (answer_cont i) (answer_cont (i+1))) (hb i)
  · intro μ hμ s
    obtain ⟨c,hc,h⟩ := H.shifts s
    let A (i : ℕ) := {x : C.space | answer i (move V s x.val) ≠ answer i x.val}
    have hv (i : ℕ) : (μ : Measure C.space) (A i) ≤ c i :=
      Core.visits hμ (isOpen_ne_fun ((answer_cont i).comp ((move V).cont s))
        (answer_cont i)) (h i)
    filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top hc (ENNReal.tsum_le_tsum hv))]
      with x hx
    filter_upwards [hx] with i hi
    exact not_not.mp hi
  intro p _ μ ν hm hn hp hq
  exact unique H.predictions hm hn hp hq

end Katznelson.Limit
end
end

/-! ## Katznelson.CutAssembly -/

/-! Sections 12–13, assembly of the minimal binary witness and the universal lower bound from finite inputs. -/
section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

variable {V : ℕ → ℕ} {u : ℕ → Stream V} {D : Archive} {L : ℕ → ℕ} {S : Set Profile}

/-- The conclusion of Theorem B for a family of finite colorings with
diagram data, the two color rules, common lags and uniform statistics.
All of these hypotheses refer to finite names or to the record schedule,
not to a pre-existing system with a specified boundary. -/
theorem limit_prescription (hS : IsClosed S) (hr : D.Repeats)
    {η : ℕ → ℝ≥0∞} (hη : ∑' i, η i ≠ ∞) (h : ∀ p ∈ S, Available D L η p)
    (d : Regular D u) (W : Schedule D L u) (H : Statistics u S) :
    Prescribes D.forbidden S := by
  let : MeasurableSpace (Stream V) := borel _
  have : BorelSpace (Stream V) := ⟨rfl⟩
  have : MetrizableSpace (Stream V) := metric_stream
  have : CompactSpace (Stream V) := compact_stream
  obtain ⟨C⟩ := core_exists (move V) u
  obtain ⟨J⟩ := labels C W H hS
  obtain ⟨ha,U,hU,hn,he⟩ := regular C d
  exact conclusion hS C.minimal (no_zero d) hr hη h J ha hU hn he

end Katznelson.Limit
end
end

/-! ## Katznelson.CutPrint -/

/-! Pass directly from the two local address lists to regularity of the finite names. -/
section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

variable {V : ℕ → ℕ}

structure Print (V : ℕ → ℕ) where
  pic : Canvas
  low : ℤ → ∀ i, Fin (V i)
  rep : ∀ a i, ((low a i).val : ℤ) = (pic.view a).w i

def Print.stream (U : Print V) : Stream V := fun a =>
  (U.pic.color a,choice (U.pic.cut a) (U.pic.view a),U.low a)

def display (P : ℕ → Print V) := fun n => (P n).stream

def Encodes (P : ℕ → Print V) (D : Archive) : Prop :=
  (∀ r ∈ D.records, ∀ᶠ n in atTop, ∀ t, (P n).pic.Addressed t (t+r.d) {r} (spike r.first)) ∧
  ∀ r s, D.Compatible r s → ∀ᶠ n in atTop, ∀ t,
    (P n).pic.Addressed t (t+(r.d-s.d)) {r,s} (fun i => spike r.first i - spike s.first i)

theorem encoded {D : Archive} {P : ℕ → Print V} (d : Encodes P D) :
    Regular D (display P) := by
  constructor
  · intro r hr
    filter_upwards [d.1 _ hr] with n hn
    intro t he
    exact Canvas.single _ _ (hn t) he.symm
  rintro _ ⟨r,s,h,rfl⟩
  filter_upwards [d.2 r s h] with n hn
  exact Canvas.proper r s h.2.2.2.2 hn

theorem digit_print (P : ℕ → Print V) (n i : ℕ) (t : ℤ) :
    digit i (move V t (display P n)) = ((P n).pic.view t).w i := by
  change (((P n).low (0+t) i).val:ℤ) = _
  rw [zero_add,(P n).rep]

end Katznelson.Limit
end
end

/-! ## Katznelson.CutClean -/

/-! The common-lag rule requires no graph move, only a low-digit change away from the exceptional cuts. -/
section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

structure Clean (C : Canvas) (a b : ℤ) (i M : ℕ) : Prop where
  reach : i < (C.cut a).n
  setup : C.cut b = C.cut a
  gates : (C.view b).gate = (C.view a).gate
  high : (C.view b).P = (C.view a).P
  bad : (C.view b).bad = (C.view a).bad
  gauge : C.carry b = C.carry a
  low : ∀ t < (C.cut a).n, (C.view b).w t = (C.view a).w t + if t = i then (M:ℤ) else 0

theorem Clean.result {C : Canvas} {a b : ℤ} {i M : ℕ} (h : Clean C a b i M)
    (hm : (M : ZMod 5) = 1) :
    C.J a = C.J b ∧ C.Z b - C.Z a = value (C.cut a) (C.view a) i := by
  constructor
  · unfold Canvas.J
    rw [h.setup,h.gauge]
    refine Prod.ext rfl ?_
    change aux _ _ = aux _ _
    unfold aux G row W Palette.C cell
    rw [h.gates,h.high]
  unfold Canvas.Z
  rw [h.setup]
  apply single_value h.reach (choice_same fun t _ => congrFun h.bad t)
  intro t ht
  rw [h.low _ ht]
  by_cases he : t = i
  · simp [spike,he,hm]
  simp [spike,he]

variable {V : ℕ → ℕ}

structure Scans (P : ℕ → Print V) (D : Archive) (L : ℕ → ℕ) where
  M : ℕ → ℕ
  lo : ℕ → ℤ
  hi : ℕ → ℤ
  rare : Tendsto (fun i => (M i : ℝ≥0∞) / V i) atTop (𝓝 0)
  one : ∀ i, (M i : ZMod 5) = 1
  free : ∀ i, ∀ᶠ n in atTop, ∀ t : ℤ,
    let c := (P n).pic
    let w := (c.view t).w i
    w + M i < V i → Carry.lowTag (V i) (lo i) (hi i) (w + M i) =
      Carry.lowTag (V i) (lo i) (hi i) w →
    (c.cut t).k i = D.question i ∧ Clean c t (t+L i) i (M i)

def Scans.schedule {P : ℕ → Print V} {D : Archive} {L : ℕ → ℕ} (s : Scans P D L) :
    Schedule D L (display P) where
  M := s.M
  lo := s.lo
  hi := s.hi
  rare := s.rare
  inspect := by
    intro i
    filter_upwards [s.free i] with n hn
    intro t
    dsimp only
    rw [digit_print]
    intro ht he
    obtain ⟨hk,h⟩ := hn t ht he
    obtain ⟨ha,hb⟩ := h.result (s.one i)
    rw [value,hk] at hb
    simp only [paint,display,Print.stream,move,System.shift,zero_add,add_comm (L i : ℤ) t,
      answer]
    exact ⟨ha,hb⟩

end Katznelson.Limit
end
end

/-! ## Katznelson.CutLaw -/

/-! Sufficiency of the explicit finite arithmetic and test estimates for prescription. -/
section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

variable {V : ℕ → ℕ} {P : ℕ → Print V} {S : Set Profile}

structure Counts (P : ℕ → Print V) (S : Set Profile) where
  D : ℕ → ℕ
  large : ∀ i, 0 < D i
  rad : ∀ i, 0 < V i
  growth : ∑' i, (D i : ℝ≥0∞)⁻¹ ≠ ∞
  low : ∀ i, ∀ᶠ n in atTop, ∀ t, ((P n).pic.view t).w i = raw (D i) (V i) t
  inside : ∀ n t, ((P n).pic.cut t).fallback ∈ S ∧ ∀ j, ((P n).pic.cut t).p j ∈ S
  tiles : ∀ i, ConstantBlock (display P) (D i) i
  r : ℕ → ℝ≥0∞
  finite : ∑' i, r i ≠ ∞
  sparse : ∀ i, ∃ m : ℕ, 0 < m ∧ ∀ᶠ n in atTop, ∀ a : ℤ, block m
    (fun t => if ((P n).pic.view t).bad i then 1 else 0) a ≤ (r i).toReal*m

theorem selected (P : ℕ → Print V) (i n : ℕ) (t : ℤ) :
    answer i (move V t (display P n)) =
      choice ((P n).pic.cut t) ((P n).pic.view t) i := by
  simp only [answer,move,System.shift,display,Print.stream,zero_add]

theorem Counts.statistics (H : Counts P S)
    (hp : ∀ F, Continuous F → Nonempty (Moment (display P) F)) :
    Statistics (display P) S := by
  refine ⟨?_,?_,⟨H.r,H.finite,?_⟩,?_,hp⟩
  · intro i
    filter_upwards with n
    intro t
    rw [selected,choice]
    split
    · exact (H.inside n t).2 _
    exact (H.inside n t).1
  · intro i z
    apply uniform (H.large i) (H.rad i) _ z
    filter_upwards [H.low i] with n hn
    intro a
    rw [digit_print,hn]
  · intro i
    obtain ⟨m,hm,h⟩ := H.sparse i
    refine ⟨m,hm,?_⟩
    filter_upwards [h] with n hn
    intro a
    apply le_trans _ (hn a)
    apply Finset.sum_le_sum
    intro j _
    rw [← (move V).add]
    dsimp only
    by_cases hbad : ((P n).pic.view ((j:ℤ)+a)).bad i = true
    · rw [ite_eq_left hbad]
      unfold indicator
      split <;> norm_num
    rw [ite_eq_right hbad,indicator_of_notMem]
    simp only [mem_ofPred_eq,selected,not_ne_iff]
    exact choice_next (Bool.eq_false_iff.mpr hbad)
  intro s
  refine ⟨fun i => (s.natAbs : ℝ≥0∞) / H.D i,?_,fun i => shift_freq (H.large i) (H.tiles i) s⟩
  simp only [div_eq_mul_inv,ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (by finiteness) H.growth

theorem finite_inputs {D : Archive} {L : ℕ → ℕ} {η : ℕ → ℝ≥0∞}
    (hS : IsClosed S) (hr : D.Repeats) (hη : ∑' i, η i ≠ ∞) (h : ∀ p ∈ S, Available D L η p)
    (d : Encodes P D) (W : Scans P D L) (H : Counts P S)
    (hp : ∀ F, Continuous F → Nonempty (Moment (display P) F)) : Prescribes D.forbidden S :=
  limit_prescription hS hr hη h (encoded d) W.schedule (H.statistics hp)

end Katznelson.Limit
end
end

/-! ## Katznelson.BandCurve -/

/-! A local spectrum has at most one large nonidentity value. Crucially, every earlier band is small. This stronger condition is preserved under arbitrary finite products, including the empty product. -/
section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {B : ℕ} {β : ℝ}

def Rough (β : ℝ) (z : ℂ) := z ≠ 1 ∧ β < ‖z‖

structure Curve (β : ℝ) (f : Fin B → ℂ) : Prop where
  bounded : ∀ b, ‖f b‖ ≤ 1
  early : ∀ i j, i < j → Rough β (f j) → ‖f i‖ ≤ β

theorem in_product {I : Type} [Fintype I] (f : I → ℂ) (h : ∀ i, ‖f i‖ ≤ 1) (i : I) :
    ‖∏ t, f t‖ ≤ ‖f i‖ := by
  classical
  rw [norm_prod,← prod_erase_mul _ _ (mem_univ i)]
  exact mul_le_of_le_one_left (norm_nonneg _) (prod_le_one₀
    (fun _ _ => norm_nonneg _) (fun j _ => h j))

theorem product {I : Type} [Fintype I] {f : I → Fin B → ℂ}
    (h : ∀ i, Curve β (f i)) : Curve β (fun b => ∏ i, f i b) := by
  constructor
  · intro b
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => (h i).bounded b)
  intro b c hbc hbad
  have ex : ∃ i, f i c ≠ 1 := by
    by_contra! he
    exact hbad.1 (prod_eq_one fun i _ => he i)
  obtain ⟨i,hi⟩ := ex
  have hu (a) := in_product (fun j => f j a) (fun j => (h j).bounded a) i
  exact (hu b).trans ((h i).early b c hbc ⟨hi,hbad.2.trans_le (hu c)⟩)

theorem unique_rough {f : Fin B → ℂ} (h : Curve β f) {i j : Fin B}
    (hi : Rough β (f i)) (hj : Rough β (f j)) : i = j := by
  rcases lt_trichotomy i j with h'|h'|h'
  · exact False.elim (hi.2.not_ge (h.early i j h' hj))
  · exact h'
  exact False.elim (hj.2.not_ge (h.early j i h' hi))

end Katznelson.Channels
end
end

/-! ## Katznelson.BandMean -/

/-! Shared-band error is paid only once, not once per rank. -/
section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {B : ℕ} {β : ℝ} {f : Fin B → ℂ}

def mean {I : Type} [Fintype I] (s : I → ℂ) := (∑ i, s i) / Fintype.card I

theorem curve_band (h : Curve β f) (hp : 0 < B) (hb : 0 ≤ β) :
    ∃ j : Fin B, ∃ g : Fin B → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ 1) ∧
      ∀ i, ‖f i - g i‖ ≤ β + if i = j then 1 else 0 := by
  classical
  obtain ⟨j,hj⟩ : ∃ j : Fin B, ∀ i, Rough β (f i) → i = j := by
    by_cases hh : ∃ j, Rough β (f j)
    · obtain ⟨j,hj⟩ := hh
      exact ⟨j,fun _ hi => unique_rough h hi hj⟩
    exact ⟨⟨0,hp⟩,fun i hi => (hh ⟨i,hi⟩).elim⟩
  refine ⟨j,fun i => if f i = 1 then 1 else 0,fun i => ?_,fun i => ?_⟩
  · dsimp only
    split <;> norm_num
  dsimp only
  by_cases he : f i = 1
  · simp [he]
    split <;> linarith
  rw [ite_eq_right he,Complex.ofReal_zero,sub_zero]
  split
  · exact (h.bounded i).trans (le_add_of_nonneg_left hb)
  · next hn =>
    rw [add_zero]
    exact le_of_not_gt (fun ht => hn (hj i ⟨he,ht⟩))

theorem curve_close (h : Curve β f) (hp : 0 < B) (hb : 0 ≤ β) :
    ∃ r : ℝ, r ∈ Set.Icc 0 1 ∧ ‖mean f - r‖ ≤ 1/(B:ℝ) + β := by
  obtain ⟨j,g,hu,hd⟩ := curve_band h hp hb
  have hB : (0:ℝ) < B := by positivity
  refine ⟨(∑ i, g i) / B,⟨div_nonneg (sum_nonneg fun i _ => (hu i).1) hB.le,?_⟩,?_⟩
  · rw [div_le_iff₀ hB,one_mul]
    simpa using sum_le_sum (s:=univ) (fun i _ => (hu i).2)
  rw [mean,Fintype.card_fin,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_sum,
    ← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast,div_le_iff₀ hB]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun i _ => hd i)).trans
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_ite_eq',
    ite_eq_left (mem_univ j),add_mul,div_mul_cancel₀ _ hB.ne']
  exact le_of_eq (by ring)

end Katznelson.Channels
end
end

/-! ## Katznelson.BandProduct -/

/-! Independent uniform choices on a product, written as ordinary complex means. -/
section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J]

theorem mean_prod (f : I × J → ℂ) :
    mean f = mean (fun i => mean (fun j => f (i,j))) := by
  unfold mean
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div]
  ring

theorem mean_pi [DecidableEq I] {U : I → Type} [∀ i, Fintype (U i)] (f : ∀ i, U i → ℂ) :
    mean (fun u : ∀ i, U i => ∏ i, f i (u i)) = ∏ i, mean (f i) := by
  unfold mean
  rw [prod_div_distrib,Fintype.prod_sum,Fintype.card_pi,Nat.cast_prod]

theorem mean_times (f : I → ℂ) (g : J → ℂ) :
    mean (fun z : I × J => f z.1 * g z.2) = mean f * mean g := by
  unfold mean
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,div_mul_div_comm,sum_mul]
  simp only [← mul_sum]

theorem mean_small (f : I → ℂ) (h : ∀ i, ‖f i‖ ≤ 1) : ‖mean f‖ ≤ 1 := by
  cases isEmpty_or_nonempty I with
  | inl _ => simp [mean]
  | inr hi =>
    rw [mean,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),one_mul]
    exact (norm_sum_le _ _).trans (by simpa using sum_le_sum (s:=univ) (fun i _ => h i))

theorem mean_trivial [Nonempty I] : mean (fun _ : I => 1) = 1 := by
  simp [mean]

end Katznelson.Channels
end
end

/-! ## Katznelson.BandFourier -/

/-! Character weights of a finite set, with the diagonal and all avoided translates evaluated exactly. -/
section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G]
abbrev Dual (G : Type) [AddCommGroup G] := AddChar G ℂ

def power (A : Finset G) (ψ : Dual G) : ℝ := ‖∑ x ∈ A, ψ x‖^2

omit [Fintype G] in
theorem power_zero (A : Finset G) : power A 0 = (A.card:ℝ)^2 := by simp [power]

theorem expansion (A : Finset G) (d : G) :
    ∑ ψ : Dual G, (power A ψ:ℂ) * ψ d =
      ∑ x ∈ A, ∑ y ∈ A, ∑ ψ : Dual G, ψ (x-y+d) := by
  have he (ψ : Dual G) :
      (power A ψ:ℂ) * ψ d = ∑ x ∈ A, ∑ y ∈ A, ψ (x-y+d) := by
    rw [power,Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum,sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,
      AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj]
  simp_rw [he]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

theorem power_sum (A : Finset G) :
    ∑ ψ : Dual G, power A ψ = A.card * (Fintype.card G:ℝ) := by
  classical
  have h := expansion A 0
  simp only [AddChar.map_zero_eq_one,mul_one,add_zero] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,h,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_natCast]
  have he (x : G) (hx : x ∈ A) :
      ∑ y ∈ A, ∑ ψ : Dual G, ψ (x-y) = (Fintype.card G:ℂ) := by
    simp only [AddChar.sum_apply_eq_ite,sub_eq_zero,sum_ite_eq,hx,↓reduceIte]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]

theorem power_no_hit {A : Finset G} {d : G}
    (h : ∀ x ∈ A, x+d ∉ A) :
    ∑ ψ : Dual G, (power A ψ:ℂ) * ψ d = 0 := by
  rw [expansion]
  refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
  apply AddChar.sum_apply_eq_zero_iff_ne_zero.mpr
  intro he
  rw [sub_add_eq_add_sub,sub_eq_zero] at he
  exact h x hx (he.symm ▸ hy)

end Katznelson.Channels
end
end

/-! ## Katznelson.BandRatio -/

/-! Hoffman's bound for the symmetric part of a possibly directed Cayley average. Repeated steps are allowed. -/
section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]

def edges (s : I → G) (x y : G) := ∃ i, y = x + s i
def eigen (s : I → G) (ψ : Dual G) := mean fun i => ψ (s i)

theorem zero_inner {A : Finset G} {s : I → G} (h : ∀ x ∈ A, ∀ y ∈ A, ¬edges s x y) :
    ∑ ψ : Dual G, power A ψ * (eigen s ψ).re = 0 := by
  have he : ∑ ψ : Dual G, (power A ψ : ℂ) * eigen s ψ = 0 := by
    simp only [eigen,mean,← mul_div_assoc,mul_sum,← sum_div]
    rw [sum_comm]
    rw [sum_eq_zero (fun i _ => power_no_hit (d:=s i)
      (fun x hx hh => h x hx _ hh ⟨i,rfl⟩)),zero_div]
  simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,Complex.zero_re] using congrArg Complex.re he

theorem eigen_norm (s : I → G) (ψ : Dual G) : ‖eigen s ψ‖ ≤ 1 :=
  mean_small _ (fun _ => (ψ.norm_apply _).le)

omit [Fintype G] in
theorem eigen_zero [Nonempty I] (s : I → G) : eigen s 0 = 1 := by
  simpa only [eigen,AddChar.zero_apply] using (mean_trivial (I:=I))

theorem ratio [Nonempty I] {s : I → G} {a : ℝ} (ha : 0 ≤ a)
    (hs : ∀ ψ, -a ≤ (eigen s ψ).re) {A : Finset G}
    (h : ∀ x ∈ A, ∀ y ∈ A, ¬edges s x y) :
    (A.card:ℝ) ≤ Fintype.card G * (a/(1+a)) := by
  have hb : power A 0 * ((eigen s 0).re+a) ≤
      ∑ ψ : Dual G, power A ψ * ((eigen s ψ).re+a) :=
    single_le_sum (f:=fun ψ => power A ψ * ((eigen s ψ).re+a))
      (fun ψ _ => mul_nonneg (sq_nonneg _) (by linarith [hs ψ])) (mem_univ _)
  simp only [eigen_zero,Complex.one_re,power_zero,mul_add,sum_add_distrib,
    zero_inner h,zero_add,← sum_mul,power_sum] at hb
  by_cases he : A.card = 0
  · rw [he,Nat.cast_zero]; positivity
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (A.card:ℝ) by positivity)
  linarith

theorem thin [Nonempty I] {s : I → G} {a : ℝ} (ha : 0 ≤ a)
    (hs : ∀ ψ, -a ≤ (eigen s ψ).re) :
    Thin (edges s) (ENNReal.ofReal a) := by
  intro A h
  have h1 := (ratio ha hs h).trans (mul_le_mul_of_nonneg_left
    (show a/(1+a) ≤ a from div_le_self ha (by linarith)) (Nat.cast_nonneg _))
  have h2 := ENNReal.ofReal_le_ofReal h1
  rwa [ENNReal.ofReal_natCast,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast] at h2

end Katznelson.Channels
end
end

/-! ## Katznelson.BandJoin -/

/-! Fourier decomposition on the product of an arbitrary finite collection of ranks. The mask samples are independent conditional on a common band. -/
section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]
  {G U : I → Type} [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] [∀ i, Fintype (U i)]

def part (ψ : Dual (∀ i, G i)) (i : I) : Dual (G i) :=
  ψ.compAddMonoidHom (AddMonoidHom.single G i)

omit [∀ i, Fintype (G i)] in
theorem decompose (ψ : Dual (∀ i, G i)) (v : ∀ i, G i) :
    ψ v = ∏ i, part ψ i (v i) := by
  have aux (t : Finset I) :
      ψ (∑ i ∈ t, Pi.single i (v i)) = ∏ i ∈ t, part ψ i (v i) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]
      rfl
  simpa only [univ_sum_single] using aux univ

variable {B : ℕ} {β : ℝ}

def simultaneous (s : ∀ i, Fin B → U i → G i) (b : Fin B) (t : ∀ i, U i) :=
  fun i => s i b (t i)

def Fair {X T : Type} [AddCommGroup X] [Fintype T] (s : Fin B → T → X) (β : ℝ) :=
  ∀ ψ, Curve β (fun b => eigen (s b) ψ)

omit [∀ i, Fintype (G i)] in
theorem joint {s : ∀ i, Fin B → U i → G i} (h : ∀ i, Fair (s i) β) :
    Fair (simultaneous s) β := by
  intro ψ
  have he : (fun b => eigen (simultaneous s b) ψ) =
      fun b => ∏ i, eigen (s i b) (part ψ i) := by
    funext b
    simp only [eigen,decompose ψ,simultaneous]
    exact mean_pi (fun i v => part ψ i (s i b v))
  rw [he]
  exact product (f:=fun i b => eigen (s i b) (part ψ i)) (fun i => h i (part ψ i))

end Katznelson.Channels
end
end

/-! ## Katznelson.BandSpectrum -/

/-! The precise spectral and density estimates of Appendix C, before adjoining the low complete-graph factor. -/
section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {X U : Type} [AddCommGroup X] [Fintype U] {B : ℕ} {β : ℝ}

def mixed (s : Fin B → U → X) (t : Fin B × U) := s t.1 t.2

theorem mixed_value {s : Fin B → U → X} (h : Fair s β) (hb : 0 < B) (hp : 0 ≤ β)
    (ψ : Dual X) : ∃ r : ℝ, r ∈ Set.Icc 0 1 ∧ ‖eigen (mixed s) ψ - r‖ ≤ 1/(B:ℝ) + β := by
  unfold eigen
  rw [mean_prod]
  exact curve_close (h ψ) hb hp

theorem mixed_real {s : Fin B → U → X} (h : Fair s β) (hb : 0 < B) (hp : 0 ≤ β)
    (ψ : Dual X) : -(1/(B:ℝ) + β) ≤ (eigen (mixed s) ψ).re := by
  obtain ⟨r,hr,he⟩ := mixed_value h hb hp ψ
  have hh := le_trans (Complex.abs_re_le_norm _) he
  rw [Complex.sub_re,Complex.ofReal_re,abs_le] at hh
  linarith [hr.1]

variable [Fintype X] [Nonempty U]

theorem mask_ratio {s : Fin B → U → X} (h : Fair s β) (hb : 0 < B) (hp : 0 ≤ β)
    {A : Finset X} (ha : ∀ x ∈ A, ∀ y ∈ A, ¬edges (mixed s) x y) :
    (A.card:ℝ) ≤ Fintype.card X * ((1/(B:ℝ)+β)/(1+(1/(B:ℝ)+β))) := by
  have : Nonempty (Fin B) := ⟨⟨0,hb⟩⟩
  exact ratio (by positivity) (mixed_real h hb hp) ha

end Katznelson.Channels
end
end

/-! ## Katznelson.BandModes -/

/-! Nonzero eigenvectors have a nonzero Fourier coefficient. -/
section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {X U : Type} [AddCommGroup X] [Fintype X] [Fintype U]

def project (f : X → ℂ) (ψ : Dual X) := ∑ x, f x * ψ (-x)

theorem detects {f : X → ℂ} (h : f ≠ 0) : ∃ ψ, project f ψ ≠ 0 := by
  classical
  by_contra! he
  apply h
  funext z
  have hc : ∑ ψ : Dual X, project f ψ * ψ z = f z * (Fintype.card X:ℂ) := by
    simp only [project,sum_mul,mul_assoc,← AddChar.map_add_eq_mul]
    rw [sum_comm]
    simp only [← mul_sum,AddChar.sum_apply_eq_ite,neg_add_eq_zero, mul_ite,mul_zero,
      sum_ite_eq',mem_univ,↓reduceIte]
  simp only [he,zero_mul,sum_const_zero] at hc
  exact (mul_eq_zero.mp hc.symm).resolve_right (by exact_mod_cast Fintype.card_ne_zero)

theorem project_shift (f : X → ℂ) (ψ : Dual X) (d : X) :
    ∑ x, f (x+d) * ψ (-x) = project f ψ * ψ d := by
  rw [project,sum_mul]
  refine Fintype.sum_equiv (Equiv.addRight d) _ _ fun x => ?_
  rw [show (Equiv.addRight d) x = x + d from rfl,mul_assoc,← AddChar.map_add_eq_mul]
  congr 2
  abel

theorem character_value {f : X → ℂ} (hf : f ≠ 0) {s : U → X} {a : ℂ}
    (h : ∀ x, mean (fun j => f (x+s j)) = a * f x) :
    ∃ ψ, a = eigen s ψ := by
  obtain ⟨ψ,hψ⟩ := detects hf
  refine ⟨ψ,mul_left_cancel₀ hψ ?_⟩
  calc
    project f ψ * a = ∑ x, (a*f x) * ψ (-x) := by
      rw [project,sum_mul]
      exact sum_congr rfl (fun _ _ => by ring)
    _ = project f ψ * eigen s ψ := by
      simp only [← h,mean,div_mul_eq_mul_div,sum_mul,← sum_div]
      rw [sum_comm]
      simp only [project_shift,eigen,mean,← mul_sum,← mul_div_assoc]

theorem every_eigenvalue {B : ℕ} {β : ℝ} {s : Fin B → U → X}
    (hs : Fair s β) (hb : 0 < B) (hp : 0 ≤ β) {f : X → ℂ} (hf : f ≠ 0)
    {a : ℂ} (h : ∀ x, mean (fun j => f (x+mixed s j)) = a * f x) :
    ∃ r : ℝ, r ∈ Set.Icc 0 1 ∧ ‖a - r‖ ≤ 1/(B:ℝ) + β := by
  obtain ⟨ψ,rfl⟩ := character_value hf h
  exact mixed_value hs hb hp ψ

end Katznelson.Channels
end
end

/-! ## Katznelson.BandLow -/

/-! The complete graph without its loops has exactly the multiplier -1/(q-1) off the constants. -/
section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {q : ℕ} [NeZero q]
abbrev Other (q : ℕ) := {z : ZMod q // z ≠ 0}

theorem count_others : Fintype.card (Other q) = q-1 := by
  simpa only [ZMod.card,Fintype.card_unique] using
    Fintype.card_subtype_compl (fun a : ZMod q => a = 0)

def avoidZero (z : Other q) := z.val

theorem others {ψ : Dual (ZMod q)} (hψ : ψ ≠ 0) :
    eigen (avoidZero (q:=q)) ψ = (-1:ℂ)/(q-1:ℕ) := by
  have h : ∑ x : ZMod q, ψ x = 0 := AddChar.sum_eq_zero_iff_ne_zero.mpr hψ
  have he : ∑ a : Other q, ψ a.val = -1 := by
    rw [← sum_subtype (univ.erase (0:ZMod q)) (by intro x; simp) ψ]
    have hs := add_sum_erase univ ψ (mem_univ (0:ZMod q))
    rw [h,AddChar.map_zero_eq_one] at hs
    exact eq_neg_of_add_eq_zero_right hs
  rw [eigen,mean,count_others]
  exact congrArg (fun t : ℂ => t / ((q-1:ℕ):ℂ)) he

theorem other_ne (h : 2 ≤ q) : Nonempty (Other q) :=
  Fintype.card_pos_iff.mp (by rw [count_others]; omega)

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]

def combine (s : I → G) (v : Other q × I) := (v.1.val,s v.2)

omit [Fintype G] in
theorem separate (ψ : Dual (ZMod q × G)) (s : I → G) :
    eigen (combine s) ψ =
      eigen avoidZero (ψ.compAddMonoidHom (AddMonoidHom.inl _ _)) *
      eigen s (ψ.compAddMonoidHom (AddMonoidHom.inr _ _)) := by
  unfold eigen
  rw [← mean_times]
  apply congrArg mean
  funext v
  change ψ (v.1.val,s v.2) = ψ (v.1.val,0)*ψ (0,s v.2)
  rw [← AddChar.map_add_eq_mul]
  simp

end Katznelson.Channels
end
end

/-! ## Katznelson.BandDiagram -/

/-! Diagram role: one uniformly different low label and an independent common-band mask step. The graph has the required thinness bound. -/
section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {q : ℕ} [NeZero q] {G I : Type} [AddCommGroup G] [Fintype G]
  [Fintype I]

theorem complete_cost {s : I → G} {a : ℝ} (ha : 0 ≤ a) (hq : 2 ≤ q)
    (h : ∀ ψ, -a ≤ (eigen s ψ).re) (ψ : Dual (ZMod q × G)) :
    -(a+1/((q-1:ℕ):ℝ)) ≤ (eigen (combine s) ψ).re := by
  have : Nonempty (Other q) := other_ne hq
  let r := ψ.compAddMonoidHom (AddMonoidHom.inl _ _)
  let t := ψ.compAddMonoidHom (AddMonoidHom.inr _ _)
  rw [separate]
  change _ ≤ (eigen avoidZero r * eigen s t).re
  by_cases hr : r = 0
  · rw [hr,eigen_zero,one_mul]
    exact le_trans (neg_le_neg (le_add_of_nonneg_right (by positivity))) (h t)
  rw [others hr]
  have hn : ‖(-1:ℂ) / ((q-1:ℕ):ℂ) * eigen s t‖ ≤ 1 / ((q-1:ℕ):ℝ) := by
    rw [norm_mul,norm_div,norm_neg,norm_one,Complex.norm_natCast]
    exact mul_le_of_le_one_right (by positivity) (eigen_norm _ _)
  exact (neg_le_neg (hn.trans (le_add_of_nonneg_left ha))).trans
    (abs_le.mp (Complex.abs_re_le_norm _)).1

theorem low_ratio [Nonempty I] {B : ℕ} (hb : 0 < B) (hq : 2 ≤ q)
    {s : Fin B → I → G} (h : Fair s (1/(B:ℝ))) :
    Thin (edges (combine (q:=q) (mixed s)))
      (ENNReal.ofReal (2/(B:ℝ) + 1/((q-1:ℕ):ℝ))) := by
  have : Nonempty (Fin B) := ⟨⟨0,hb⟩⟩
  have : Nonempty (Other q) := other_ne hq
  rw [show (2:ℝ)/B = 1/(B:ℝ)+1/B by ring]
  exact thin (by positivity) (complete_cost (by positivity) hq (mixed_real h hb (by positivity)))

end Katznelson.Channels
end
end

/-! ## Katznelson.BandSteps -/

/-! Local graph input. The random part at each band ranges over a subgroup containing every later prescribed phase displacement. -/
section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {G U : Type} [AddCommGroup G] [Fintype G] [Fintype U] [Nonempty U]
  {V : Type} [AddCommGroup V] {β : ℝ}

def Bias (z : U → V) (β : ℝ) := ∀ ψ : Dual V, ψ ≠ 0 → ‖eigen z ψ‖ ≤ β

def translate (c : G) (w : V →+ G) (z : U → V) := fun j => c + w (z j)

omit [Fintype G] [Nonempty U] in
theorem phase_sum (ψ : Dual G) (c : G) (w : V →+ G) (z : U → V) :
    eigen (translate c w z) ψ = ψ c * eigen z (ψ.compAddMonoidHom w) := by
  simp only [eigen,mean,translate,AddChar.map_add_eq_mul,← mul_sum,← mul_div_assoc]
  rfl

theorem visible {c : G} {w : V →+ G} {z : U → V} (h : Bias z β)
    (ψ : Dual G) (he : β < ‖eigen (translate c w z) ψ‖) :
    eigen (translate c w z) ψ = ψ c ∧ ∀ v, ψ (w v) = 1 := by
  rw [phase_sum,norm_mul,ψ.norm_apply,one_mul] at he
  have h0 : ψ.compAddMonoidHom w = 0 := Classical.byContradiction
    (fun hh => he.not_ge (h _ hh))
  rw [phase_sum,h0,eigen_zero,mul_one]
  exact ⟨rfl,fun v => DFunLike.congr_fun h0 v⟩

theorem translated_fair {B : ℕ} {H : Fin B → Type} [∀ i, AddCommGroup (H i)]
    (c : Fin B → G) (w : ∀ i, H i →+ G) (z : ∀ i, U → H i)
    (hit : ∀ i j, i < j → ∃ v, w i v = c j) (bias : ∀ i, Bias (z i) β) :
    Fair (fun b => translate (c b) (w b) (z b)) β := by
  intro ψ
  refine ⟨fun i => eigen_norm _ _,fun i j hij hj => ?_⟩
  by_contra! hi
  obtain ⟨v,hv⟩ := hit i j hij
  apply hj.1
  exact (visible (c:=c j) (w:=w j) (bias j) ψ hj.2).1.trans
    (by rw [← hv]; exact (visible (c:=c i) (w:=w i) (bias i) ψ hi).2 v)

end Katznelson.Channels
end
end

/-! ## Katznelson.BiasWord -/

/-! Even moments by character orthogonality on finite sample spaces. -/
section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

abbrev Slots (k : ℕ) := Bool × Fin k
variable {I G : Type} [Fintype I] [AddCommGroup G] [Fintype G] {k : ℕ}

def way (b : Bool) (x : G) := if b then x else -x

def word (ψ : Dual G) (u : Slots k → I) (z : I → G) :=
  ∏ j, ψ (way j.1 (z (u j)))

theorem word_sum (ψ : Dual G) (z : I → G) (k : ℕ) :
    ∑ u : Slots k → I, word ψ u z = ((‖∑ i, ψ (z i)‖^2:ℝ):ℂ)^k := by
  have hg (i : I) : ψ (-z i) = conj (ψ (z i)) :=
    (ψ.map_neg_eq_inv _).trans (ψ.inv_apply_eq_conj _)
  unfold word
  rw [← Fintype.prod_sum (fun j : Slots k => fun i : I => ψ (way j.1 (z i))),
    Fintype.prod_prod_type,Fintype.prod_bool]
  simp only [way,↓reduceIte,Bool.false_eq_true,hg,← map_sum,prod_const,card_univ,
    Fintype.card_fin,← mul_pow,Complex.sq_norm,Complex.mul_conj]

omit [Fintype I] in
theorem word_unit (ψ : Dual G) (u : Slots k → I) (z : I → G) :
    ‖word ψ u z‖ = 1 := by simp [word,norm_prod,AddChar.norm_apply]

omit [Fintype G] in
theorem way_add (b : Bool) (x y : G) : way b (x+y) = way b x + way b y := by
  cases b <;> simp [way,neg_add_rev,add_comm]

omit [Fintype G] [Fintype I] in
theorem word_add (ψ : Dual G) (u : Slots k → I) (z v : I → G) :
    word ψ u (z+v) = word ψ u z * word ψ u v := by
  simp only [word,Pi.add_apply,way_add,AddChar.map_add_eq_mul,prod_mul_distrib]

end Katznelson.Channels
end
end

/-! ## Katznelson.BiasVanish -/

/-! Any term with an index occurring only once has zero average, by translating that sample alone. -/
section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {I G : Type} [Fintype I] [AddCommGroup G] [Fintype G] {k : ℕ}

def Alone (u : Slots k → I) (j : Slots k) := ∀ i, u i = u j → i = j

theorem cancels [DecidableEq I] {ψ : Dual G} (hp : ψ ≠ 0) {u : Slots k → I}
    {j : Slots k} (hj : Alone u j) :
    ∑ z : I → G, word ψ u z = 0 := by
  classical
  obtain ⟨x,hx⟩ := not_forall.mp (mt AddChar.eq_zero_iff.mpr hp)
  let v : I → G := Pi.single (u j) (way j.1 x)
  have hv : word ψ u v = ψ x := by
    unfold word
    rw [prod_eq_single_of_mem j (mem_univ _)]
    · simp only [v,Pi.single_eq_same]
      cases h : j.1 <;> simp [way]
    intro i _ hi
    have hn : u i ≠ u j := fun h => hi (hj i h)
    simp [v,Pi.single_eq_of_ne hn,way]
  have hs : (∑ z, word ψ u z)*ψ x = ∑ z, word ψ u z := by
    rw [sum_mul]
    exact Fintype.sum_equiv (Equiv.addRight v) _ _ (fun z => by
      change word ψ u z * ψ x = word ψ u (z+v)
      rw [word_add,hv])
  exact (mul_eq_zero.mp (show (∑ z, word ψ u z)*(ψ x - 1) = 0 by
    rw [mul_sub,hs,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr hx)

end Katznelson.Channels
end
end

/-! ## Katznelson.BiasTerms -/

/-! A word with no singleton uses at most k indices. An overcount by first choosing a table of k indices suffices here. -/
section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {I : Type} [DecidableEq I] {k : ℕ}

theorem repeated {u : Slots k → I} (h : ∀ j, ¬ Alone u j) :
    (univ.image u).card ≤ k := by
  have hle (x : I) (hx : x ∈ univ.image u) :
      2 ≤ (univ.filter (fun t => u t = x)).card := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi⟩ := not_forall.mp (h j)
    obtain ⟨he,hn⟩ := not_imp.mp hi
    exact one_lt_card.mpr ⟨i,by simp [he],j,by simp,hn⟩
  have ht := sum_le_sum hle
  rw [← card_eq_sum_card_image,sum_const,smul_eq_mul,card_univ,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin] at ht
  omega

variable [Fintype I] [Nonempty I]

theorem few (A : Finset (Slots k → I)) (h : ∀ u ∈ A, ∀ j, ¬Alone u j) :
    A.card ≤ (Fintype.card I)^k * k^(2*k) := by
  let pack (v : (Fin k → I) × (Slots k → Fin k)) := v.1 ∘ v.2
  have hh : A.card ≤ (univ : Finset ((Fin k → I) × (Slots k → Fin k))).card := by
    apply card_le_card_of_surjOn pack
    intro u hu
    let S := univ.image u
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card S ≤ Fintype.card (Fin k) by simpa only [Fintype.card_coe,Fintype.card_fin,S] using repeated (h u hu))
    let w (i : Slots k) : S := ⟨u i,mem_image_of_mem _ (mem_univ i)⟩
    let v := Function.extend e (fun x : S => x.val) (fun _ => Classical.arbitrary I)
    refine ⟨(v,e ∘ w),mem_univ _,?_⟩
    funext i
    exact e.injective.extend_apply (fun x : S => x.val) (fun _ => Classical.arbitrary I) (w i)
  simpa only [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,Slots] using hh

end Katznelson.Channels
end
end

/-! ## Katznelson.BiasMoment -/

/-! A direct even-moment bound for uniform independent samples. It applies without restrictions on the order of the nontrivial character. -/
section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {I G : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [AddCommGroup G] [Fintype G]

theorem moments {ψ : Dual G} (hp : ψ ≠ 0) (k : ℕ) :
    ∑ z : I → G, ‖∑ i, ψ (z i)‖^(2*k) ≤
      ((Fintype.card I:ℝ)^k * (k:ℝ)^(2*k)) * Fintype.card (I → G) := by
  classical
  let A : Finset (Slots k → I) := univ.filter fun u => ∀ j, ¬Alone u j
  have small : (A.card:ℝ) ≤ (Fintype.card I:ℝ)^k * (k:ℝ)^(2*k) := by
    exact_mod_cast few A (fun _ h => (mem_filter.mp h).2)
  have he : ((∑ z : I → G, ‖∑ i, ψ (z i)‖^(2*k) : ℝ) : ℂ) =
      ∑ u ∈ A, ∑ z : I → G, word ψ u z := by
    rw [Complex.ofReal_sum]
    have hw (z : I → G) : ((‖∑ i, ψ (z i)‖^(2*k):ℝ):ℂ) =
        ∑ u : Slots k → I, word ψ u z := by
      rw [pow_mul,Complex.ofReal_pow,word_sum]
    simp_rw [hw]
    rw [sum_comm]
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro u _ hu
    simp only [mem_filter,mem_univ,true_and,not_forall,not_not] at hu
    obtain ⟨j,hj⟩ := hu
    exact cancels hp hj
  have hn : 0 ≤ ∑ z : I → G, ‖∑ i, ψ (z i)‖^(2*k) := sum_nonneg (by intros; positivity)
  rw [← Real.norm_of_nonneg hn,← Complex.norm_real,he]
  apply (norm_sum_le _ _).trans
  have bound (u : Slots k → I) :
      ‖∑ z : I → G, word ψ u z‖ ≤ (Fintype.card (I → G) : ℝ) :=
    (norm_sum_le _ _).trans (by simp [word_unit])
  apply (sum_le_sum (s:=A) (fun u _ => bound u)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right small (by positivity)

end Katznelson.Channels
end
end

/-! ## Katznelson.BiasBound -/

/-! Finite Markov bound stated over natural numbers so all later size comparisons are exact. -/
section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {I G : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [AddCommGroup G] [Fintype G]

theorem outliers {ψ : Dual G} (hp : ψ ≠ 0) (k t : ℕ) (ht : 0 < t)
    (A : Finset (I → G)) (bad : ∀ z ∈ A, 1/(t:ℝ) ≤ ‖eigen z ψ‖) :
    A.card * (Fintype.card I)^k ≤ (t*k)^(2*k) * Fintype.card (I → G) := by
  have hl : (A.card:ℝ)*(Fintype.card I:ℝ)^(2*k) ≤
      (t:ℝ)^(2*k)* ∑ z : I → G, ‖∑ i, ψ (z i)‖^(2*k) := by
    rw [mul_sum,← nsmul_eq_mul,← sum_const]
    apply le_trans (b:=∑ z ∈ A, (t:ℝ)^(2*k) * ‖∑ i, ψ (z i)‖^(2*k))
    · apply sum_le_sum
      intro z hz
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      have hu := bad z hz
      rw [eigen,mean,norm_div,Complex.norm_natCast,div_le_div_iff₀ (by positivity)
        (by positivity),one_mul,mul_comm] at hu
      exact hu
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
  have hb := hl.trans (mul_le_mul_of_nonneg_left (moments hp k) (by positivity))
  have hn : A.card * (Fintype.card I)^(2*k) ≤
      t^(2*k)*(((Fintype.card I)^k * k^(2*k)) * Fintype.card (I → G)) := by exact_mod_cast hb
  apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card I)^k by positivity)
  rw [mul_pow]
  rw [show 2*k = k+k by omega,pow_add] at hn
  convert hn using 1 <;> ring

end Katznelson.Channels
end
end

/-! ## Katznelson.BiasMass -/

/-! Union bound over all characters, with normalized probabilities cleared of denominators. -/
section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {Ω Λ : Type} [Fintype Λ]

theorem covering (A : Finset Ω) (z : Λ → Finset Ω) (p q : ℕ)
    (h : ∀ x ∈ A, ∃ i, x ∈ z i) (hsize : ∀ i, (z i).card * p ≤ q) :
    A.card * p ≤ Fintype.card Λ * q := by
  classical
  have he : A ⊆ univ.biUnion z := fun x hx => by
    obtain ⟨i,hi⟩ := h x hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  apply (Nat.mul_le_mul_right p ((card_le_card he).trans card_biUnion_le)).trans
  rw [sum_mul]
  simpa using sum_le_sum (s:=univ) (fun i _ => hsize i)

section
variable {I G : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [AddCommGroup G] [Fintype G]

theorem bias_mass (k t : ℕ) (ht : 0 < t) (A : Finset (I → G))
    (bad : ∀ z ∈ A, ¬ Bias z (1/(t:ℝ))) :
    A.card * (Fintype.card I)^k ≤ Fintype.card G * (t*k)^(2*k) * Fintype.card (I → G) := by
  classical
  let U (ψ : Dual G) := univ.filter fun z : I → G =>
    ψ ≠ 0 ∧ 1/(t:ℝ) < ‖eigen z ψ‖
  have hc (z : I → G) (hz : z ∈ A) : ∃ ψ, z ∈ U ψ := by
    have h := bad z hz
    unfold Bias at h
    push Not at h
    obtain ⟨ψ,hp,he⟩ := h
    exact ⟨ψ,mem_filter.mpr ⟨mem_univ _,hp,he⟩⟩
  rw [mul_assoc (Fintype.card G)]
  apply le_trans _ (Nat.mul_le_mul_right _ (AddChar.card_addChar_le (G:=G) (R:=ℂ)))
  apply covering _ _ _ _ hc
  intro ψ
  by_cases hp : ψ = 0
  · simp [U,hp]
  exact outliers hp k t ht _ (fun _ hz => (mem_filter.mp hz).2.2.le)
end

end Katznelson.Channels
end
end

/-! ## Katznelson.BiasLength -/

/-! The integral displacement lattice, with the word length for signed generator moves. -/
section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {I : Type} [Fintype I]

def length (v : I → ℤ) : ℕ := ∑ i, (v i).natAbs

@[simp] theorem len_zero : length (0 : I → ℤ) = 0 := by simp [length]
theorem len_one (v : I → ℤ) (i : I) : (v i).natAbs ≤ length v :=
  single_le_sum (f:=fun j => (v j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem length_pos {v : I → ℤ} (h : v ≠ 0) : 0 < length v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact lt_of_lt_of_le (Int.natAbs_pos.mpr hi) (len_one v i)

theorem length_add (v w : I → ℤ) : length (v+w) ≤ length v + length w := by
  unfold length
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => Int.natAbs_add_le _ _

@[simp] theorem length_neg (v : I → ℤ) : length (-v) = length v := by simp [length]

theorem length_sub (v w : I → ℤ) : length (v-w) ≤ length v + length w := by
  simpa only [sub_eq_add_neg,length_neg] using length_add v (-w)

variable [DecidableEq I]

theorem length_single (i : I) (z : ℤ) :
    length (Pi.single i z : I → ℤ) = z.natAbs := by
  unfold length
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j _ h
  simp [Pi.single_eq_of_ne h]

theorem drop {v : I → ℤ} {i : I} (h : v i ≠ 0) :
    length (v - Pi.single i (v i).sign) + 1 = length v := by
  unfold length
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _
    (fun j => (v j).natAbs) (mem_univ i)]
  have he : ∀ j ∈ univ.erase i,
      ((v - Pi.single i (v i).sign : I → ℤ) j).natAbs = (v j).natAbs := by
    intro j hj
    simp [Pi.single_eq_of_ne (mem_erase.mp hj).1]
  rw [sum_congr rfl he,Pi.sub_apply,Pi.single_eq_same]
  rcases lt_or_gt_of_ne h with h'|h'
  · rw [Int.sign_eq_neg_one_of_neg h']; omega
  rw [Int.sign_eq_one_of_pos h']; omega

end Katznelson.Channels
end
end

/-! ## Katznelson.BiasSpan -/

/-! Sparse displacements and their projection onto the prime cyclic group. -/
section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {I F G : Type} [Fintype I] [AddCommGroup F] [AddCommGroup G]

def span (v : I → ℤ) (a : I → F) := ∑ i, v i • a i

theorem span_add (v w : I → ℤ) (a : I → F) :
    span (v+w) a = span v a + span w a := by
  simp only [span,Pi.add_apply,add_smul,sum_add_distrib]

theorem span_sub (v w : I → ℤ) (a : I → F) :
    span (v-w) a = span v a - span w a := by
  simp only [span,Pi.sub_apply,sub_smul,sum_sub_distrib]

theorem span_single [DecidableEq I] (i : I) (z : ℤ) (a : I → F) :
    span (Pi.single i z) a = z • a i := by
  unfold span
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j _ hj
  simp [Pi.single_eq_of_ne hj]

def Free (a : I → F) (L : ℕ) := ∀ v, length v ≤ L → span v a = 0 → v = 0

theorem span_shift [DecidableEq I] (v : I → ℤ) (a : I → F × G) (i : I) (c : F) :
    span v (fun j => ((a + Pi.single i (c,0) : I → F × G) j).1) =
      span v (fun j => (a j).1) + v i • c := by
  simp only [span,Pi.add_apply,Prod.fst_add,smul_add,sum_add_distrib]
  congr 1
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp
  intro j _ hj
  simp [Pi.single_eq_of_ne hj]

variable {p : ℕ} [Fact p.Prime] [DecidableEq I] [Fintype G]

omit [DecidableEq I] in
theorem short_cast {v : I → ℤ} {i : I} (hv : v i ≠ 0) (hs : length v < p) :
    (v i : ZMod p) ≠ 0 := by
  intro e
  have h := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e)
  have hge := Nat.le_of_dvd (Int.natAbs_pos.mpr hv) h
  rw [Int.natAbs_natCast] at hge
  exact hs.not_ge (hge.trans (len_one v i))

end Katznelson.Channels
end
end

/-! ## Katznelson.BiasShort -/

/-! A short integer vector admits a padded signed word, with no choice of an ordering of the generators. -/
section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Symbol (I : Type) := Option (Bool × I)
def weight : Symbol I → (I → ℤ)
  | none => 0
  | some (b,i) => Pi.single i (if b then 1 else -1)
def read {L : ℕ} (u : Fin L → Symbol I) := ∑ j, weight (u j)

theorem short_word {v : I → ℤ} {L : ℕ} (h : length v ≤ L) :
    ∃ u : Fin L → Symbol I, read u = v := by
  induction L generalizing v with
  | zero =>
    have he : v = 0 := Classical.byContradiction (fun hv => (length_pos hv).not_ge h)
    exact ⟨fun _ => none,by simp [read,he]⟩
  | succ L ih =>
    by_cases hv : v = 0
    · exact ⟨fun _ => none,by simp [read,hv,weight]⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    change v i ≠ 0 at hi
    have := drop hi
    obtain ⟨u,hu⟩ := ih (v:=v - Pi.single i (v i).sign) (by omega)
    let b := decide (0 < v i)
    have he : (if b then 1 else -1 : ℤ) = (v i).sign := by
      simp only [b,decide_eq_true_eq]
      rcases lt_or_gt_of_ne hi with h'|h'
      · rw [Int.sign_eq_neg_one_of_neg h',ite_eq_right (by omega)]
      rw [Int.sign_eq_one_of_pos h',ite_eq_left h']
    refine ⟨Fin.cons (some (b,i)) u,?_⟩
    rw [read,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    change weight (some (b,i)) + read u = v
    rw [hu,weight,he]
    abel

end Katznelson.Channels
end
end

/-! ## Katznelson.BiasCollide -/

/-! A translating injection for one nonzero relation, retaining every independent phase coordinate. -/
section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {G I : Type} [AddCommGroup G] [Fintype G]
  [Fintype I] [DecidableEq I]

abbrev Samples (I : Type) (p : ℕ) (G : Type) := I → ZMod p × G

def fst (a : Samples I p G) (i : I) := (a i).1

theorem one_relation {v : I → ℤ} (hv : v ≠ 0) (hs : length v < p)
    (A : Finset (Samples I p G)) (h : ∀ a ∈ A, span v (fst a) = 0) :
    A.card * p ≤ Fintype.card (Samples I p G) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have hc : (v i : ZMod p) ≠ 0 := short_cast hi hs
  let encode (z : A × ZMod p) : Samples I p G := z.1.val + Pi.single i (z.2,0)
  have eq (z : A × ZMod p) : span v (fst (encode z)) = (v i : ZMod p) * z.2 := by
    have hh := span_shift v z.1.val i z.2
    change span v (fst (encode z)) = span v (fst z.1.val) + v i • z.2 at hh
    rw [h _ z.1.property,zero_add,zsmul_eq_mul] at hh
    exact hh
  have inj : Function.Injective encode := by
    rintro ⟨⟨a,ha⟩,x⟩ ⟨⟨b,hb⟩,y⟩ he
    have e := congrArg (fun g => span v (fst g)) he
    simp only [eq] at e
    have hi : x = y := mul_left_cancel₀ hc e
    subst y
    have hz : a = b := add_right_cancel (show a + Pi.single i (x,0) = b + Pi.single i (x,0)
      from he)
    subst b
    rfl
  simpa [Fintype.card_prod,ZMod.card] using Fintype.card_le_of_injective _ inj

end Katznelson.Channels
end
end

/-! ## Katznelson.BiasFree -/

/-! Both exceptional events are strictly smaller than half of the same sample space. This supplies the random generators simultaneously. -/
section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {G I : Type} [AddCommGroup G] [Fintype G]
  [Fintype I] [DecidableEq I]

theorem relation_mass {L : ℕ} (hs : L < p)
    (A : Finset (Samples I p G)) (h : ∀ a ∈ A, ¬Free (fst a) L) :
    A.card * p ≤ (2*Fintype.card I+1)^L * Fintype.card (Samples I p G) := by
  classical
  let U (w : Fin L → Symbol I) := univ.filter (fun a : Samples I p G =>
    read w ≠ 0 ∧ length (read w) ≤ L ∧ span (read w) (fst a) = 0)
  have cover (a : Samples I p G) (ha : a ∈ A) : ∃ w, a ∈ U w := by
    have hb := h a ha
    unfold Free at hb
    push Not at hb
    obtain ⟨v,hv,hc,hn⟩ := hb
    obtain ⟨w,rfl⟩ := short_word hv
    exact ⟨w,mem_filter.mpr ⟨mem_univ _,hn,hv,hc⟩⟩
  have hsize (w) : (U w).card * p ≤ Fintype.card (Samples I p G) := by
    by_cases hn : (U w).Nonempty
    · obtain ⟨a,ha⟩ := hn
      obtain ⟨_,hv,hl,_⟩ := mem_filter.mp ha
      exact one_relation hv (hl.trans_lt hs) _ (fun _ hz => (mem_filter.mp hz).2.2.2)
    simp [not_nonempty_iff_eq_empty.mp hn]
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_option,Symbol,
    Fintype.card_prod,Fintype.card_bool] using covering A U _ _ cover hsize

theorem minority {c p Q R : ℕ} (hr : 0 < R) (hs : 2*Q < p)
    (he : c*p ≤ Q*R) : 2*c < R := by
  apply lt_of_mul_lt_mul_right (a:=p) _ (Nat.zero_le _)
  calc
    2*c*p = 2*(c*p) := by ring
    _ ≤ 2*(Q*R) := Nat.mul_le_mul_left _ he
    _ = 2*Q*R := by ring
    _ < R*p := by rw [mul_comm R]; exact Nat.mul_lt_mul_of_pos_right hs hr

theorem fresh [Nonempty I] (L k t : ℕ) (ht : 0 < t) (hs : L < p)
    (small : 2*(2*Fintype.card I+1)^L < p)
    (large : 2*(Fintype.card (ZMod p × G)*(t*k)^(2*k)) < (Fintype.card I)^k) :
    ∃ a : Samples I p G, Free (fst a) L ∧ Bias a (1/(t:ℝ)) := by
  classical
  let A := univ.filter (fun a : Samples I p G => ¬Free (fst a) L)
  let B := univ.filter (fun a : Samples I p G => ¬Bias a (1/(t:ℝ)))
  have ha := minority Fintype.card_pos small (relation_mass hs A (fun _ h => (mem_filter.mp h).2))
  have hb := minority Fintype.card_pos large (bias_mass k t ht B (fun _ h => (mem_filter.mp h).2))
  by_contra! h
  have hu : univ ⊆ A ∪ B := by
    intro a _
    by_cases hh : Free (fst a) L
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h a hh⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have he := (card_le_card hu).trans (card_union_le A B)
  rw [card_univ] at he
  change 2*B.card < Fintype.card (Samples I p G) at hb
  omega

end Katznelson.Channels
end
end

/-! ## Katznelson.BiasScale -/

/-! Explicit polynomial-in-the-walk-count primes, with N^6 independent samples and moment index 64L. This replaces the concentration and prime-number estimates. -/
section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {N L p t : ℕ}

theorem base_power (hN : 6 ≤ N) (e : ℕ) (he : 0 < e) : N ≤ N^e :=
  le_self_pow₀ (by omega) he.ne'

theorem relation_size (hN : 6 ≤ N) (hL : 0 < L) (hp : N^(20*L) < p) :
    2*(2*N^6+1)^(2*L) < p := by
  have hs : 2*N^6+1 ≤ N^7 := by
    have he : 1 ≤ N^6 := by have := base_power hN 6 (by decide); omega
    rw [show 7=6+1 by decide,pow_succ N 6]
    nlinarith
  apply lt_of_le_of_lt _ hp
  calc
    _ ≤ N * (N^7)^(2*L) := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hs _)
    _ = N^(1+7*(2*L)) := by rw [pow_add,pow_one,pow_mul N 7]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem sample_size {g : ℕ} (hN : 6 ≤ N) (hL : 0 < L) (hp : p ≤ N^(60*L))
    (hg : g ≤ N) (ht : t*(64*L) ≤ N^2) :
    2*(p*g*(t*(64*L))^(2*(64*L))) < (N^6)^(64*L) := by
  calc
    _ ≤ N * (N^(60*L)*N*(N^2)^(2*(64*L))) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul hp hg)
        (Nat.pow_le_pow_left ht _))
    _ = N^(1+(60*L+1+2*(2*(64*L)))) := by
      rw [pow_add,pow_one,pow_add,pow_add,pow_one,pow_mul N 2]
    _ < N^(6*(64*L)) := by
      exact pow_lt_pow_right₀ (by omega) (by omega)
    _ = _ := pow_mul _ _ _

theorem choices_large {J : Type} [Fintype J] (hN : 6 ≤ N) (hL : 0 < L)
    (hj : Fintype.card J ≤ N^2) :
    ∃ p : J → ℕ, Function.Injective p ∧ ∀ j, (p j).Prime ∧ N^(20*L) < p j ∧ p j ≤ N^(60*L) := by
  have ht := base_power hN (10*L) (by omega)
  obtain ⟨f,hi,h⟩ := FiniteRotation.fresh_primes (hN.trans ht)
    (hj.trans (Nat.pow_le_pow_left ht 2))
  refine ⟨f,hi,fun j => ?_⟩
  simpa only [← pow_mul,show 10*L*2=20*L by ring,show 10*L*6=60*L by ring] using h j

theorem generators {G : Type} [AddCommGroup G] [Fintype G] [Fact p.Prime] (hN : 6 ≤ N) (hL : 0 < L)
    (hp : N^(20*L) < p) (hp' : p ≤ N^(60*L)) (hg : Fintype.card G ≤ N)
    (ht : 0 < t) (ht' : t*(64*L) ≤ N^2) :
    ∃ a : Samples (Fin (N^6)) p G, Free (fst a) (2*L) ∧ Bias a (1/(t:ℝ)) := by
  have hM : 0 < N^6 := by positivity
  have : Nonempty (Fin (N^6)) := ⟨⟨0,hM⟩⟩
  have hl : 2*L < p := lt_trans
    ((show 2*L ≤ 20*L by omega).trans_lt (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left (show 2 ≤ N by omega) _))) hp
  apply fresh _ (64*L) t ht hl
  · rw [Fintype.card_fin]; exact relation_size hN hL hp
  rw [Fintype.card_prod,ZMod.card,Fintype.card_fin]
  exact sample_size hN hL hp' hg ht'

end Katznelson.Channels
end
end

/-! ## Katznelson.ProbeAxis -/

/-! A single real projection detects a quarter of the coordinates, without any continuous random variables. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

abbrev Point (m : ℕ) := Fin (4*m)

theorem choose_axis {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ∃ d : Dir, 1/2 ≤ (z * direction d).re := by
  have hp : 0 < ‖z‖ := by linarith
  have hu : ‖z/(‖z‖:ℂ)‖ = 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_self hp.ne']
  obtain ⟨d,hd⟩ := favorable _ hu
  refine ⟨d,?_⟩
  rw [div_mul_eq_mul_div,Complex.div_ofReal_re,le_div_iff₀ hp] at hd
  linarith

theorem many {m : ℕ} (f : Point m → Dir) :
    ∃ d : Dir, ∃ e : Fin m ↪ Point m, ∀ i, f (e i) = d := by
  let A (d : Dir) := univ.filter fun i => f i = d
  have ex : ∃ d, m ≤ (A d).card := by
    by_contra! hh
    have hc := sum_lt_sum_of_nonempty univ_nonempty (fun d _ => hh d)
    have ht : (univ : Finset (Point m)).card = ∑ d, (A d).card :=
      card_eq_sum_card_fiberwise (f:=f) (fun _ _ => mem_univ _)
    rw [← ht,sum_const,card_univ,card_univ,nsmul_eq_mul,Fintype.card_fin] at hc
    norm_num [Dir] at hc
  obtain ⟨d,hd⟩ := ex
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card (A d) by simpa only [Fintype.card_fin,
      Fintype.card_coe] using hd)
  exact ⟨d,⟨fun i => (e i).val,fun i j h => e.injective (Subtype.ext h)⟩,
    fun i => (mem_filter.mp (e i).property).2⟩

theorem good_row {m : ℕ} (z : Point m → ℂ) (h : ∀ j, 1 ≤ ‖z j‖) :
    ∃ d : Dir, ∃ e : Fin m ↪ Point m, ∀ i, 1/2 ≤ (z (e i) * direction d).re := by
  choose f hf using fun j => choose_axis (h j)
  obtain ⟨d,e,he⟩ := many f
  exact ⟨d,e,fun i => by rw [← he i]; exact hf _⟩

end Katznelson.Probes
end
end

/-! ## Katznelson.ProbeBits -/

/-! A simultaneous small-ball estimate for an array of binary perturbations. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m R N : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ]
abbrev Bits (τ : Type) (m : ℕ) := τ × Point m → Bool

theorem bits_bound (hn : (4*R+1)^2 * N ≤ m / 2 + 1)
    (v z : τ → Point m → ℂ) (hv : ∀ t j, 1 ≤ ‖v t j‖)
    (A : Finset (Bits τ m))
    (ha : ∀ b ∈ A, ∀ t, ‖∑ j, (z t j + if b (t,j) then v t j else 0)‖ ≤ R) :
    A.card ^ 2 * N^Fintype.card τ ≤ (Fintype.card (Bits τ m))^2 := by
  choose d w hw using fun t => good_row _ (hv t)
  let e (t : τ) : Fin m ↪ τ × Point m :=
    ⟨fun i => (t,w t i),fun _ _ h => (w t).injective (congrArg Prod.snd h)⟩
  let cost (t : τ) (j : Point m) := (v t j * direction (d t)).re
  let g (t : τ) (b : Bits τ m) :=
    ((∑ j, z t j) * direction (d t)).re + coins (Prod.mk t) (cost t) b
  refine test_saving g e (R := R) (by simpa using hn) ?_ ?_ A ?_
  · intro t b
    have hc : Rises (fun s => coins (Prod.mk t) (cost t) (put (e t) b s)) := by
      refine coins_rise _ _ _ (fun i => ⟨w t i,rfl⟩) ?_ b
      intro j i h
      have he : j = w t i := congrArg Prod.snd h
      rw [he]
      exact hw t i
    intro S T h
    dsimp only [g]
    rw [add_assoc]
    exact add_le_add_right (hc S T h) _
  · intro t u hne b s
    unfold g
    congr 1
    apply sum_congr rfl
    intro j _
    have h : (u,j) ∉ Set.range (e t) := by
      rintro ⟨a,he⟩
      exact hne (congrArg Prod.fst he)
    rw [put_out _ _ _ _ h]
  intro b hb t
  let y := ∑ j, (z t j + if b (t,j) then v t j else 0)
  have he : g t b = (y * direction (d t)).re := by
    simp only [g,coins,cost,y,sum_add_distrib,add_mul,Complex.add_re,sum_mul,
      Complex.re_sum,ite_mul,zero_mul,apply_ite Complex.re,Complex.zero_re]
  rw [he]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,direction_norm,mul_one]
  exact ha b hb t

end Katznelson.Probes
end
end

/-! ## Katznelson.ProbeAverage -/

/-! Eliminating auxiliary switches by translation-averaging on a finite group. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {X B : Type} [AddCommGroup X] [Fintype X] [Fintype B] [Nonempty B]

theorem shift_bound (A : Finset X) (s : B → X) (W : ℕ)
    (h : ∀ x : X, ∀ D : Finset B, (∀ b ∈ D, x + s b ∈ A) →
      D.card ^ 2 * W ≤ (Fintype.card B)^2) :
    A.card ^ 2 * W ≤ (Fintype.card X)^2 := by
  classical
  let D (x : X) := univ.filter fun b => x + s b ∈ A
  have hs : ∑ x, (D x).card = Fintype.card B * A.card := by
    simp only [D,card_filter]
    rw [sum_comm]
    have hu (b : B) : ∑ x : X, (if x + s b ∈ A then 1 else 0 : ℕ) = A.card := by
      have he := Equiv.sum_comp (Equiv.addRight (s b)) (fun x : X => if x ∈ A then (1 : ℕ) else 0)
      exact he.trans (by rw [← card_filter]; simp)
    simp [hu]
  obtain ⟨x,hx⟩ : ∃ x : X, Fintype.card B * A.card ≤ Fintype.card X * (D x).card := by
    obtain ⟨x,_,hxm⟩ := exists_max_image univ (fun x => (D x).card) univ_nonempty
    refine ⟨x,?_⟩
    rw [← hs]
    simpa using sum_le_sum (s:=univ) hxm
  have hb := h x (D x) (fun b hb => (mem_filter.mp hb).2)
  have hm := Nat.mul_le_mul_right W (Nat.pow_le_pow_left hx 2)
  rw [mul_pow,mul_pow,mul_assoc,mul_assoc] at hm
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card B)^2 by positivity)
  exact hm.trans (by rw [mul_comm ((Fintype.card B)^2) ((Fintype.card X)^2)]
                     exact Nat.mul_le_mul_left _ hb)

end Katznelson.Probes
end
end

/-! ## Katznelson.ProbeGrid -/

/-! The high address is a grid of cyclic groups; half-turns supply the simultaneous perturbations. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m R N r M : ℕ}

abbrev Axis (r m : ℕ) := Fin r × Point m
abbrev Grid (q : Axis r m → ℕ) := ∀ i, ZMod (q i)

def array {q : Axis r m → ℕ} (x : Grid q) (t : Fin r) : ℂ :=
  ∑ j, signal (x (t,j))

def flip (q : Axis r m → ℕ) (b : Bits (Fin r) m) : Grid q :=
  fun i => if b i then (tuning (q i) 2 1 : ZMod (q i)) else 0

def gap {p : ℕ} (u : ZMod p) := signal (u + (tuning p 2 1 : ZMod p)) - signal u

theorem gap_norm {p : ℕ} [NeZero p] (hp : M^2 < p) (hM : Real.pi ≤ M) (u : ZMod p) :
    1 ≤ ‖gap u‖ := by
  have h := signal_move hp hM 2 1 u
  rw [Palette.half,neg_one_mul] at h
  have he : 1 ≤ (M:ℝ) := by
    have hpos : 0 < M := by exact_mod_cast lt_of_lt_of_le Real.pi_pos hM
    exact_mod_cast hpos
  have hf := h.trans (div_le_self (by norm_num) he)
  have hh := norm_sub_le (signal (u+(tuning p 2 1:ZMod p)) - -signal u) (gap u)
  have hx : (signal (u+(tuning p 2 1:ZMod p)) - -signal u) - gap u = 2 * signal u := by
    unfold gap
    ring
  rw [hx,norm_mul,signal_unit,Complex.norm_ofNat] at hh
  linarith

theorem perturbed {q : Axis r m → ℕ} (x : Grid q) (b : Bits (Fin r) m) (t : Fin r) :
    array (x + flip q b) t =
      ∑ j, (signal (x (t,j)) + if b (t,j) then gap (x (t,j)) else 0) := by
  apply sum_congr rfl
  intro j _
  simp only [Pi.add_apply,flip,gap]
  split <;> simp

end Katznelson.Probes
end
end

/-! ## Katznelson.ProbeBatch -/

/-! One count covers both the fixed-mask and the fixed-address rarity requirements. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m R N r M : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]
    {X ι : Type} [AddCommGroup X] [Fintype X] [Fintype ι]

theorem batch (hn : (4*R+1)^2 * N ≤ m / 2 + 1)
    (hq : ∀ i, M^2 < q i) (hM : Real.pi ≤ M)
    (f : X → ι → Grid q)
    (lift : ∀ u : ι → Grid q, ∃ s, ∀ x i, f (x+s) i = f x i + u i)
    (A : Finset X) (ha : ∀ x ∈ A, ∀ i t, ‖array (f x i) t‖ ≤ R) :
    A.card ^ 2 * N^(Fintype.card ι * r) ≤ (Fintype.card X)^2 := by
  classical
  let u (b : Bits (ι × Fin r) m) (i : ι) :=
    flip q (fun tj => b ((i,tj.1),tj.2))
  choose s hs using fun b => lift (u b)
  refine shift_bound A s _ ?_
  intro x D hD
  let v (k : ι × Fin r) (j : Point m) := gap (f x k.1 (k.2,j))
  let z (k : ι × Fin r) (j : Point m) := signal (f x k.1 (k.2,j))
  rw [show Fintype.card ι * r = Fintype.card (ι × Fin r) by simp]
  apply bits_bound hn v z (fun k j => gap_norm (hq (k.2,j)) hM _) D
  intro b hb k
  have h := ha _ (hD b hb) k.1 k.2
  rw [hs] at h
  unfold u at h
  rw [perturbed] at h
  exact h

theorem masks {Y : Type} [Fintype Y] [DecidableEq Y] (hn : (4*R+1)^2 * N ≤ m / 2 + 1)
    (hq : ∀ i, M^2 < q i) (hM : Real.pi ≤ M)
    (x : ι → Grid q) (y : ι → Y) (hy : Function.Injective y)
    (A : Finset (Y → Grid q))
    (ha : ∀ a ∈ A, ∀ i t, ‖array (x i + a (y i)) t‖ ≤ R) :
    A.card ^ 2 * N^(Fintype.card ι * r) ≤ (Fintype.card (Y → Grid q))^2 := by
  classical
  refine batch (X := Y → Grid q) (ι := ι) hn hq hM (fun a i => x i + a (y i)) ?_ A ha
  intro u
  exact ⟨Function.extend y u (fun _ => 0), fun a i => by
    simp only [Pi.add_apply,hy.extend_apply,add_assoc]⟩

theorem addresses (hn : (4*R+1)^2 * N ≤ m / 2 + 1)
    (hq : ∀ i, M^2 < q i) (hM : Real.pi ≤ M)
    (a : Grid q) (A : Finset (Grid q))
    (ha : ∀ x ∈ A, ∀ t, ‖array (x+a) t‖ ≤ R) :
    A.card ^ 2 * N^r ≤ (Fintype.card (Grid q))^2 := by
  have h := batch (X := Grid q) hn hq hM (fun x (_ : Unit) => x+a) (fun u =>
    ⟨u (),fun x i => by cases i; abel⟩) A (fun x hx _ => ha x hx)
  simpa using h

end Katznelson.Probes
end
end

/-! ## Katznelson.ProbePatterns -/

/-! Avoiding an entire finite family of rare patterns of arbitrary, prescribed addresses. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m R N r M : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]
    {Y : Type} [Fintype Y] [DecidableEq Y]

theorem clear_sq {a b n v w : ℕ} (hn : 0 < n) (hv : 2*v ≤ w)
    (h : a^2 * n^w ≤ b^2) : a * n^v ≤ b := by
  have he : (a * n^v)^2 ≤ b^2 := by
    rw [mul_pow,← pow_mul,mul_comm v]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn hv)).trans h
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _) he

structure Trial (q : Axis r m → ℕ) (Y : Type) (k : ℕ) where
  high : Fin k → Grid q
  site : Fin k → Y

def Low {q : Axis r m → ℕ} (R : ℕ) (x : Grid q) : Prop :=
  ∀ i, ‖array x i‖ ≤ R

variable {k : ℕ} {Λ : Type} [Fintype Λ]

def Bad (R : ℕ) (p : Λ → Trial q Y k) (u : Y → Grid q) :=
  ∃ l, Function.Injective (p l).site ∧ ∀ i, Low R ((p l).high i + u ((p l).site i))

theorem patterns (hn : (4*R+1)^2 * N ≤ m / 2 + 1)
    (hq : ∀ i, M^2 < q i) (hM : Real.pi ≤ M)
    {v : ℕ} (hN : 0 < N) (hv : 2*v ≤ k*r)
    (p : Λ → Trial q Y k) (A : Finset (Y → Grid q))
    (ha : ∀ u ∈ A, Bad R p u) :
    A.card * N^v ≤ Fintype.card Λ * Fintype.card (Y → Grid q) := by
  classical
  let D (l : Λ) := univ.filter fun u : Y → Grid q => Function.Injective (p l).site ∧
    ∀ i, Low R ((p l).high i + u ((p l).site i))
  apply Channels.covering _ D
  · intro u hu
    obtain ⟨l,hl⟩ := ha u hu
    exact ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩⟩
  intro l
  by_cases hi : Function.Injective (p l).site
  · apply clear_sq hN hv
    simpa only [Fintype.card_fin] using masks hn hq hM (p l).high (p l).site hi (D l)
      (fun _ hu => (mem_filter.mp hu).2.2)
  simp [D,hi]

end Katznelson.Probes
end
end

/-! ## Katznelson.ProbeBlocks -/

/-! Testing just one family of translates suffices for a pointwise-in-x bound, by double counting. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m R N r M : ℕ} {q : Axis r m → ℕ}
    {Y : Type} [Fintype Y] [DecidableEq Y]

variable {k T : ℕ} [AddCommGroup Y]
abbrev Sample (q : Axis r m → ℕ) (Y : Type) (k T : ℕ) :=
  Grid q × Y × (Fin k → Fin T)

def sample (q : Axis r m → ℕ) (k : ℕ) (e : Fin T ↪ Y)
    (a : Sample q Y k T) : Trial q Y k :=
  ⟨fun _ => a.1,fun i => a.2.1 + e (a.2.2 i)⟩

theorem few (e : Fin T ↪ Y) {u : Y → Grid q} (h : ¬Bad R (sample q k e) u)
    (x : Grid q) (A : Finset Y) (ha : ∀ y ∈ A, Low R (x + u y)) :
    A.card * T ≤ Fintype.card Y * k := by
  classical
  let D (y : Y) := univ.filter fun i => y + e i ∈ A
  have hD (y : Y) : (D y).card ≤ k := by
    by_contra! hbig
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin k) ≤ Fintype.card (D y) by
        rw [Fintype.card_fin,Fintype.card_coe]; omega)
    apply h
    refine ⟨(x,y,fun i => (g i).val),?_,fun i => ha _ (mem_filter.mp (g i).property).2⟩
    exact fun _ _ he => g.injective (Subtype.ext (e.injective (add_left_cancel he)))
  have hs := sum_le_sum (s:=univ) (fun y _ => hD y)
  have he (i : Fin T) : ∑ y : Y, (if y + e i ∈ A then 1 else 0 : ℕ) = A.card := by
    have hx := Equiv.sum_comp (Equiv.addRight (e i)) (fun y : Y => if y ∈ A then (1:ℕ) else 0)
    exact hx.trans (by rw [← card_filter]; simp)
  simp only [D,card_filter] at hs
  rw [sum_comm] at hs
  simpa [he,mul_comm T] using hs

end Katznelson.Probes
end
end

/-! ## Katznelson.ProbeChoice -/

/-! Choosing one array with both pointwise bounds and a family of walk exclusions. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m R N r M : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]
    {Y : Type} [Fintype Y] [DecidableEq Y]

variable {k v : ℕ} [AddCommGroup Y] {Λ : Type} [Fintype Λ]

def Rare (D R : ℕ) (u : Y → Grid q) :=
  (∀ x (A : Finset Y), (∀ y ∈ A, Low R (x + u y)) → A.card * D ≤ Fintype.card Y) ∧
  ∀ y (A : Finset (Grid q)), (∀ x ∈ A, Low R (x + u y)) →
    A.card * D ≤ Fintype.card (Grid q)

theorem pick (hn : (4*R+1)^2 * N ≤ m / 2 + 1)
    (hq : ∀ i, M^2 < q i) (hM : Real.pi ≤ M)
    (hN : 0 < N) (hk : 0 < k) (hv : 2*v ≤ r)
    (hd : k*N^v ≤ Fintype.card Y) (p : Λ → Trial q Y k)
    (hsize : Fintype.card Λ + Fintype.card (Grid q)*Fintype.card Y*(k*N^v)^k <
      N^(k*(r/2))) :
    ∃ u, Rare (N^v) R u ∧ ¬ Bad R p u := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (k*N^v)) ≤ Fintype.card Y by simpa)
  let W := Sum.elim p (sample q k e)
  obtain ⟨u,hu⟩ : ∃ u, ¬Bad R W u := by
    by_contra! h
    have he := patterns hn hq hM hN (show 2*(k*(r/2)) ≤ k*r by
      rw [mul_left_comm]; exact Nat.mul_le_mul_left k (by omega)) W univ (fun u _ => h u)
    rw [card_univ,mul_comm] at he
    have hf := le_of_mul_le_mul_right he Fintype.card_pos
    apply hsize.not_ge
    simpa only [Sample,Fintype.card_sum,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_fin,mul_assoc] using hf
  refine ⟨u,⟨?_,?_⟩,?_⟩
  · intro x A ha
    have hs : ¬ Bad R (sample q k e) u := by
      rintro ⟨l,hl⟩
      exact hu ⟨Sum.inr l,hl⟩
    have ha' := few e hs x A ha
    rw [mul_left_comm,mul_comm (Fintype.card Y)] at ha'
    exact le_of_mul_le_mul_left ha' hk
  · exact fun y A ha => clear_sq hN hv (addresses hn hq hM (u y) A ha)
  rintro ⟨l,hl⟩
  exact hu ⟨Sum.inl l,hl⟩

end Katznelson.Probes
end
end

/-! ## Katznelson.ProbeSnap -/

/-! Phase arithmetic and two endpoint errors for snapping the Hamming graph. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

theorem product_dist {x y u v : ℂ} (hy : ‖y‖ = 1) (hu : ‖u‖ = 1) :
    ‖x*y - u*v‖ ≤ ‖x-u‖ + ‖y-v‖ := by
  have h := norm_sub_le (x*y-u*y) (u*v-u*y)
  rw [sub_sub_sub_cancel_right,← sub_mul,← mul_sub,norm_mul,norm_mul,hy,hu,
    mul_one,one_mul,norm_sub_rev v] at h
  exact h

variable {p Q M : ℕ} [NeZero p]
omit [NeZero p] in
@[simp] theorem sig_zero : signal (0 : ZMod p) = 1 := by simp [signal]

theorem sig_int (a : ℤ) : signal (a:ZMod p) = ch a (root p) := by
  simpa using signal_step (0:ZMod p) a

theorem sig_add (x y : ZMod p) : signal (x+y) = signal x * signal y := by
  have h := signal_step x y.val
  rw [← sig_int,Int.cast_natCast,ZMod.natCast_zmod_val,mul_comm] at h
  exact h

theorem sig_rev (x y : ZMod p) :
    ‖signal (-x) - signal (-y)‖ = ‖signal x - signal y‖ := by
  rw [← mul_one ‖signal (-x) - signal (-y)‖,← signal_unit (x+y),
    ← norm_mul,sub_mul,← sig_add,← sig_add,neg_add_cancel_left,
    show -y + (x+y) = x by abel,norm_sub_rev]

def snap (Q : ℕ) (u : ZMod p) : ZMod Q := (tuning Q p u.val : ZMod Q)

theorem next_snap [NeZero Q] (hQ : M^2 < Q) (hM : Real.pi ≤ M)
    {x y : ZMod p} {a : ℤ} (h : y-x = (a:ZMod p)) :
    ‖signal (snap Q y - snap Q x) - ch a (root p)‖ ≤ 1/M + 1/(M:ℝ) := by
  have hs (u : ZMod p) : ‖signal (snap Q u) - signal u‖ ≤ 1/(M:ℝ) := by
    have ht := tuned hQ hM p u.val
    rw [← sig_int,← sig_int,Int.cast_natCast,ZMod.natCast_zmod_val] at ht
    exact ht
  rw [← mul_one ‖_ - _‖,← signal_unit (snap Q x),← norm_mul,sub_mul,← sig_add,sub_add_cancel,signal_unit]
  have ht := norm_sub_le_norm_sub_add_norm_sub (signal (snap Q y)) (signal y)
    (ch a (root p)*signal (snap Q x))
  apply ht.trans
  refine add_le_add (hs y) ?_
  have he : signal y = ch a (root p) * signal x := by
    rw [← sig_int,← h,← sig_add,sub_add_cancel]
  rw [he,← mul_sub,norm_mul,ch_norm,one_mul,norm_sub_rev]
  exact hs x

end Katznelson.Probes
end
end

/-! ## Katznelson.ProbeHigh -/

/-! The graph on the product of fresh prime cycles receives a homomorphism from the uniform-exception graph. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m r M d s : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]

def Edge (s d M : ℕ) (a : Grid q) :=
  ∃ B : Finset (Axis r m), B.card ≤ d ∧
    ∀ i ∉ B, ‖signal (a i) - ch 1 (root s)‖ ≤ 3/(M:ℝ)

def Horiz (q : Axis r m → ℕ) (s d M : ℕ) (x y : Grid q) := Edge s d M (y-x)

omit [∀ i, NeZero (q i)] in
theorem transport {p K : ℕ} [Fact p.Prime] (hK : 2 ≤ K)
    (hd : 3*K ≤ d) (ha : d < Fintype.card (Axis r m))
    (hq : ∀ i, M^2 < q i) (hM : Real.pi ≤ M)
    {a : ℤ} (h : (a:ZMod p) ≠ 0)
    (ht : ‖ch a (root p) - ch 1 (root s)‖ ≤ 1/(M:ℝ)) :
    High (Horiz q s d M) K := by
  let e := Fintype.equivFin (Axis r m)
  let f (x : Hamming.Word (Fintype.card (Axis r m)) p) : Grid q := fun i => snap (q i) (x (e i))
  intro c
  obtain ⟨x,y,_,hx,hc⟩ := (Hamming.uniform_exception hK h
    ((Hamming.budget_bound (p:=p) (by omega : 0 < K)).trans (by omega)) ha).2 (c ∘ f)
  refine ⟨f x,f y,?_,hc⟩
  let B := univ.filter fun i => y i - x i ≠ (a:ZMod p)
  refine ⟨B.map e.symm.toEmbedding,by rw [card_map]; exact hx,?_⟩
  intro i hi
  have he : y (e i) - x (e i) = (a:ZMod p) := by
    by_contra hn
    exact hi (mem_map.mpr ⟨e i,mem_filter.mpr ⟨mem_univ _,hn⟩,e.symm_apply_apply i⟩)
  have : NeZero (q i) := ⟨(lt_of_le_of_lt (Nat.zero_le _) (hq i)).ne'⟩
  exact (norm_sub_le_norm_sub_add_norm_sub _ (ch a (root p)) _).trans
    ((add_le_add (next_snap (hq i) hM he) ht).trans (le_of_eq (by ring)))


omit [∀ i, NeZero (q i)] in
theorem high {K : ℕ} (hK : 2 ≤ K)
    (hd : 3*K ≤ d) (ha : d < Fintype.card (Axis r m))
    (hq : ∀ i, M^2 < q i) (hM : Real.pi ≤ M)
    (hs : 3/(M:ℝ) < ‖1 - ch 1 (root s)‖) :
    High (Horiz q s d M) K := by
  obtain ⟨p,hp,hpp⟩ := Nat.exists_infinite_primes (M^2+1)
  have : Fact p.Prime := ⟨hpp⟩
  have ht := tuned (p:=p) (by omega : M^2 < p) hM s 1
  refine transport hK hd ha hq hM ?_ ht
  intro he
  rw [← sig_int,he,sig_zero] at ht
  exact hs.not_ge (ht.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)))

omit [∀ i, NeZero (q i)] in
theorem loopless (ha : d < Fintype.card (Axis r m))
    (hs : 3/(M:ℝ) < ‖1 - ch 1 (root s)‖) (x : Grid q) :
    ¬ Horiz q s d M x x := by
  rintro ⟨B,hb,h⟩
  obtain ⟨i,hi⟩ : ∃ i, i ∉ B := by
    by_contra! hn
    have he := card_le_card (show univ ⊆ B from fun i _ => hn i)
    rw [card_univ] at he
    omega
  have he := h i hi
  rw [sub_self,Pi.zero_apply,sig_zero] at he
  exact hs.not_ge he

end Katznelson.Probes
end
end

/-! ## Katznelson.ProbePatch -/

/-! Only exceptional coordinates are recorded in a ticket. Every unrecorded coordinate uses the same prescribed rotation, rounded to its own grid. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m r M d s : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]

abbrev Ticket (q : Axis r m → ℕ) (d : ℕ) :=
  Fin d → Option (Σ i, ZMod (q i))

def fallback (s : ℕ) (u : Ticket q d) : Grid q := by
  classical
  exact fun i => if h : ∃ z, ∃ j, u j = some ⟨i,z⟩ then h.choose
    else (tuning (q i) s 1 : ZMod (q i))

omit [∀ i, NeZero (q i)] in
theorem record (B : Finset (Axis r m)) (hb : B.card ≤ d) (a : Grid q) :
    ∃ u : Ticket q d, ∀ i z, (∃ j, u j = some ⟨i,z⟩) ↔ i ∈ B ∧ z = a i := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card B ≤ Fintype.card (Fin d) by simpa)
  let f (i : B) : Option (Σ j, ZMod (q j)) := some ⟨i.val,a i.val⟩
  let u : Ticket q d := Function.extend e f (fun _ => none)
  refine ⟨u,fun i z => ⟨?_,?_⟩⟩
  · rintro ⟨j,hj⟩
    by_cases he : ∃ b, e b = j
    · obtain ⟨b,rfl⟩ := he
      rw [show u (e b) = some ⟨b.val,a b.val⟩ from e.injective.extend_apply f _ b] at hj
      cases hj
      exact ⟨b.property,rfl⟩
    simp [u,he] at hj
  rintro ⟨hi,rfl⟩
  exact ⟨e ⟨i,hi⟩,e.injective.extend_apply f _ _⟩

theorem compress (hq : ∀ i, M^2 < q i) (hM : Real.pi ≤ M)
    {a : Grid q} (he : Edge s d M a) :
    ∃ u : Ticket q d, ∀ i, ‖signal (a i) - signal (fallback s u i)‖ ≤ 4/(M:ℝ) := by
  classical
  obtain ⟨B,hb,h⟩ := he
  obtain ⟨u,hu⟩ := record B hb a
  refine ⟨u,fun i => ?_⟩
  unfold fallback
  split
  · rename_i he
    rw [(hu _ _).mp he.choose_spec |>.2,sub_self,norm_zero]
    positivity
  rename_i he
  have hi : i ∉ B := fun hi => he ⟨a i,(hu _ _).mpr ⟨hi,rfl⟩⟩
  rw [sig_int]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (ch 1 (root s)) _).trans
  rw [norm_sub_rev (ch 1 _)]
  exact (add_le_add (h i hi) (tuned (hq i) hM _ _)).trans (le_of_eq (by ring))

end Katznelson.Probes
end
end

/-! ## Katznelson.ProbeDistance -/

/-! A translation-invariant chord bound controls the change in each projected row. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m r M d s : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]

def Near {q : Axis r m → ℕ} (x y : Grid q) (ε : ℝ) :=
  ∀ i, ‖signal (x i) - signal (y i)‖ ≤ ε

variable {x x' y y' : Grid q} {ε η : ℝ}

omit [∀ i, NeZero (q i)] in
theorem near_self (x : Grid q) : Near x x 0 := fun _ => by simp

theorem Near.add (h : Near x y ε) (g : Near x' y' η) : Near (x+x') (y+y') (ε+η) := by
  intro i
  rw [Pi.add_apply,Pi.add_apply,sig_add,sig_add]
  exact (product_dist (signal_unit _) (signal_unit _)).trans (add_le_add (h i) (g i))

theorem Near.neg (h : Near x y ε) : Near (-x) (-y) ε := by
  intro i
  rw [Pi.neg_apply,Pi.neg_apply,sig_rev]
  exact h i

theorem Near.translate (h : Near x y ε) (a : Grid q) : Near (x+a) (y+a) ε := by
  simpa only [add_zero] using h.add (near_self a)

omit [∀ i, NeZero (q i)] in
theorem Near.bound (h : Near x y ε) (i : Fin r) :
    ‖array x i - array y i‖ ≤ (4*m:ℕ)*ε := by
  rw [array,array,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun j _ => h (i,j))

theorem Near.mask {R T : ℕ} (h : Near x y ε) (a : Grid q) (hl : Low R (x+a))
    (he : (4*m:ℕ)*ε + R ≤ (T:ℝ)) : Low T (y+a) := by
  intro i
  have hb := norm_sub_le (array (x+a) i) (array (x+a) i - array (y+a) i)
  rw [sub_sub_cancel] at hb
  exact hb.trans ((add_le_add (hl i) ((h.translate a).bound i)).trans (by rwa [add_comm]))

end Katznelson.Probes
end
end

/-! ## Katznelson.ProbeRow -/

/-! The total cost of all exceptional entries in a single row is at most twice the exception budget. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m r M d s : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]

theorem row (x : Grid q) {a : Grid q} (he : Edge s d M a) (t : Fin r) :
    ‖array (x+a) t - ch 1 (root s)*array x t‖ ≤
      (4*m:ℕ)*(3/(M:ℝ)) + 2*d := by
  obtain ⟨B,hb,h⟩ := he
  let C := univ.filter fun j => (t,j) ∈ B
  have hC : C.card ≤ d := by
    apply le_trans _ hb
    exact card_le_card_of_injOn (Prod.mk t) (fun _ hj => (mem_filter.mp hj).2)
      (fun _ _ _ _ hh => congrArg Prod.snd hh)
  rw [array,array,mul_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hu (j : Point m) :
      ‖signal ((x+a) (t,j)) - ch 1 (root s)*signal (x (t,j))‖ ≤
        3/(M:ℝ) + if j ∈ C then 2 else 0 := by
    rw [Pi.add_apply,add_comm,sig_add,← sub_mul,norm_mul,signal_unit,mul_one]
    by_cases hj : j ∈ C
    · rw [ite_eq_left hj]
      apply (norm_sub_le _ _).trans
      rw [signal_unit,ch_norm,show (1:ℝ)+1=2 by norm_num]
      exact le_add_of_nonneg_left (by positivity)
    rw [ite_eq_right hj,add_zero]
    exact h _ (fun hh => hj (mem_filter.mpr ⟨mem_univ _,hh⟩))
  apply (sum_le_sum (s:=univ) (fun i _ => hu i)).trans
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul,filter_mem_eq_inter,univ_inter,mul_comm _ (2:ℝ)]
  gcongr

end Katznelson.Probes
end
end

/-! ## Katznelson.Tolls -/

/-! Real charges (the integer version is used earlier). Local drift estimates give approximate real heights. Use the
largest future profit after charging a cost per move. Paths of
length N have nonpositive profit, so no long-path duality is needed. -/
section
noncomputable section
namespace Katznelson.Tolls
open Finset

def drift (d : ℕ → ℝ) (k : ℕ) := ∑ i ∈ range k, d i

@[simp] theorem drift_zero (d : ℕ → ℝ) : drift d 0 = 0 := by simp [drift]
theorem drift_succ (d : ℕ → ℝ) (k : ℕ) : drift d (k+1) = drift d k + d k :=
  sum_range_succ d k

def prepend {X : Type} (a : X) (f : ℕ → X) : ℕ → X
  | 0 => a
  | i+1 => f i

theorem drift_prepend (z : ℝ) (d : ℕ → ℝ) (k : ℕ) :
    drift (prepend z d) (k+1) = z + drift d k := by
  induction k with
  | zero => simp [drift,prepend]
  | succ k ih =>
    rw [drift_succ,ih,drift_succ,prepend,add_assoc]

variable {X : Type} {N : ℕ} {ν : ℝ} {J : X → X → ℝ → Prop}

def Travels (J : X → X → ℝ → Prop) (f : ℕ → X) (d : ℕ → ℝ) (k : ℕ) :=
  ∀ i < k, J (f i) (f (i+1)) (d i)

def Limited (J : X → X → ℝ → Prop) (N : ℕ) (ν : ℝ) :=
  ∀ f d, Travels J f d N → (drift d N:ℝ) ≤ ν * N

def profits (J : X → X → ℝ → Prop) (N : ℕ) (ν : ℝ) (x : X) : Set ℝ :=
  {v | ∃ k ≤ N, ∃ f d, f 0 = x ∧ Travels J f d k ∧ v = (drift d k:ℝ) - ν*k}

theorem zero_profit (x : X) : 0 ∈ profits J N ν x :=
  ⟨0,Nat.zero_le _,fun _ => x,fun _ => 0,rfl,by simp [Travels],by simp⟩

theorem drift_bound {d : ℕ → ℝ} {k : ℕ} (h : ∀ i < k, |d i| ≤ 1) :
    |drift d k| ≤ k := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s := range k) (f := fun i => |d i|) (g := fun _ => (1:ℝ))
    (fun i hi => h i (mem_range.mp hi))

theorem bounded_profit (x : X) (hν : 0 < ν)
    (hb : ∀ x y e, J x y e → |e| ≤ 1) : BddAbove (profits J N ν x) := by
  refine ⟨N,?_⟩
  rintro _ ⟨k,hk,f,d,_,ht,rfl⟩
  have hl := (le_abs_self _).trans (drift_bound (fun i hi => hb _ _ _ (ht i hi)))
  apply (sub_le_self _ (show 0 ≤ ν * k by positivity)).trans
  exact hl.trans (by exact_mod_cast hk)

theorem travel_prepend {x y : X} {z : ℝ} (h : J x y z)
    {f : ℕ → X} {d : ℕ → ℝ} {k : ℕ} (hf : f 0 = y) (ht : Travels J f d k) :
    Travels J (prepend x f) (prepend z d) (k+1) := by
  intro i hi
  cases i with
  | zero => simpa [prepend,hf] using h
  | succ i => exact ht i (by omega)

def potential (J : X → X → ℝ → Prop) (N : ℕ) (ν : ℝ) (x : X) :=
  -sSup (profits J N ν x)

theorem potential_lower (hN : 0 < N) (hν : 0 < ν)
    (hb : ∀ x y e, J x y e → |e| ≤ 1) (hlim : Limited J N ν)
    {x y : X} {z : ℝ} (h : J x y z) :
    (z:ℝ)-ν ≤ potential J N ν y - potential J N ν x := by
  let P := profits J N ν
  have hc {k : ℕ} (hk : k < N) {f : ℕ → X} {d : ℕ → ℝ}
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
      simp only [drift_zero,Nat.cast_zero,mul_zero,sub_zero] at he
      exact (sub_nonpos.mpr (hlim _ _ ht)).trans he
    exact hc hke hf ht
  change _ ≤ -sSup (P y) - -sSup (P x)
  linarith

theorem heights (hN : 0 < N) (hν : 0 < ν) (hb : ∀ x y e, J x y e → |e| ≤ 1)
    (hs : ∀ x y e, J x y e → J y x (-e)) (hlim : Limited J N ν) :
    ∃ h : X → ℝ, ∀ x y e, J x y e → |h y - h x - (e:ℝ)| ≤ ν := by
  refine ⟨potential J N ν,fun x y e h => ?_⟩
  have hu := potential_lower hN hν hb hlim (hs x y e h)
  rw [abs_le]
  constructor <;> linarith [potential_lower hN hν hb hlim h]

end Katznelson.Tolls
end
end

/-! ## Katznelson.Crossing -/

/-! A walk with large real charge meets separated levels immediately before positive moves. -/
section
noncomputable section
namespace Katznelson.Tolls
open Finset

variable {L k W : ℕ} {d : ℕ → ℝ}

theorem cross {a : ℝ} (ha : 0 ≤ a) (hu : ∀ i < L, |d i| ≤ 1)
    (h : a < drift d L) :
    ∃ i : Fin L, 0 < d i.val ∧ a - 1 < drift d i.val ∧ drift d i.val ≤ a := by
  induction L with
  | zero => simp only [drift_zero] at h; linarith
  | succ L ih =>
    by_cases he : drift d L ≤ a
    · have hh := (le_abs_self _).trans (hu L (by omega))
      rw [drift_succ] at h
      exact ⟨⟨L,by omega⟩,by dsimp; linarith,by dsimp; linarith,he⟩
    obtain ⟨i,h₁,h₂,h₃⟩ := ih (fun i hi => hu i (by omega)) (not_le.mp he)
    exact ⟨i.castSucc,h₁,h₂,h₃⟩

theorem spaced (hu : ∀ i < L, |d i| ≤ 1)
    (h : k * (2*(W:ℝ)+2) < drift d L) :
    ∃ f : Fin k → Fin L, (∀ j, 0 < d (f j).val) ∧
      ∀ j l, j < l → drift d (f j).val + 2*W < drift d (f l).val := by
  have hc (j : Fin k) := cross (a:=(j.val:ℝ)*(2*W+2)) (by positivity) hu
    (lt_trans (mul_lt_mul_of_pos_right (by exact_mod_cast j.isLt : (j.val:ℝ) < k)
      (by positivity)) h)
  choose f hf h₁ h₂ using hc
  refine ⟨f,hf,fun j l hj => ?_⟩
  have hg : (j.val:ℝ)+1 ≤ l.val := by exact_mod_cast (show j.val+1 ≤ l.val from hj)
  nlinarith [h₂ j,h₁ l,mul_le_mul_of_nonneg_right hg (show 0 ≤ 2*(W:ℝ)+2 by positivity)]

end Katznelson.Tolls
end
end

/-! ## Katznelson.ProbeSites -/

/-! A separated drift profile forces distinct sites even after arbitrary short corrections. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

open Channels
variable {I Y : Type} [Fintype I] [AddCommGroup Y] {c : I → ℝ} {a : I → Y}
    {L W k : ℕ}

theorem cost_abs (hc : ∀ i, |c i| ≤ 1) (v : I → ℤ) :
    |span v c| ≤ (length v:ℝ) := by
  apply (abs_sum_le_sum_abs _ _).trans
  unfold length
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro i _
  rw [zsmul_eq_mul,abs_mul]
  have h : ((v i).natAbs : ℝ) = |(v i:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [h]
  exact mul_le_of_le_one_right (abs_nonneg _) (hc i)

theorem separate (hc : ∀ i, |c i| ≤ 1) (hf : Free a (2*(L+W)))
    (v w : Fin k → I → ℤ) (hv : ∀ i, length (v i) ≤ L)
    (hw : ∀ i, length (w i) ≤ W)
    (hs : ∀ i j, i < j → span (v i) c + 2*W < span (v j) c)
    (y : Y) : Function.Injective (fun i => y + span (v i + w i) a) := by
  have h (i j : Fin k) (hij : i < j) : span (v i + w i) a ≠ span (v j + w j) a := by
    intro he
    have hl (b : Fin k) : length (v b+w b) ≤ L+W :=
      (length_add _ _).trans (Nat.add_le_add (hv b) (hw b))
    have hu := hf (v i + w i - (v j+w j)) ((length_sub _ _).trans
      ((Nat.add_le_add (hl i) (hl j)).trans (by omega))) (by rw [span_sub,he,sub_self])
    have hg := congrArg (fun b => span b c) (sub_eq_zero.mp hu)
    rw [span_add,span_add] at hg
    have hb (b : Fin k) : |span (w b) c| ≤ (W:ℝ) :=
      (cost_abs hc _).trans (by exact_mod_cast hw b)
    linarith [hs i j hij,(abs_le.mp (hb i)).2,(abs_le.mp (hb j)).1]
  intro i j h'
  rcases lt_trichotomy i j with hi|hi|hi
  · exact (h i j hi (add_left_cancel h')).elim
  · exact hi
  exact (h j i hi (add_left_cancel h'.symm)).elim

end Katznelson.Probes
end
end

/-! ## Katznelson.ProbeMove -/

/-! Every admitted move has a short description in both orientations. Positive charge is possible only in the enlarged active region. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

open Channels
variable {m r M d s k W R L : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]
    {I Y : Type} [Fintype I] [DecidableEq I] [AddCommGroup Y]
    {c : I → ℝ} {a : I → Y} {u : Y → Grid q}

abbrev Letter (q : Axis r m → ℕ) (d : ℕ) (I : Type) := Symbol (Ticket q d) × Symbol I

def delta (s : ℕ) : Symbol (Ticket q d) → Grid q
  | none => 0
  | some (b,w) => if b then fallback s w else - fallback s w

def Active (R W : ℕ) (u : Y → Grid q) (a : I → Y) (x : Grid q × Y) :=
  ∃ v, length v ≤ W ∧ Low R (x.1 + u (x.2 + span v a))

def Move (s M W R : ℕ) (u : Y → Grid q) (a : I → Y) (c : I → ℝ)
    (x y : Grid q × Y) (e : ℝ) (b : Letter q d I) :=
  Near y.1 (x.1 + delta s b.1) (4/(M:ℝ)) ∧
  y.2 = x.2 + span (Channels.weight b.2) a ∧ e = span (Channels.weight b.2) c ∧
  (0 < e → Active R W u a x)

def Road (s d M W R : ℕ) (u : Y → Grid q) (a : I → Y) (c : I → ℝ)
    (x y : Grid q × Y) (e : ℝ) :=
  (∃ b : Letter q d I, Move s M W R u a c x y e b) ∧
  ∃ b : Letter q d I, Move s M W R u a c y x (-e) b

omit [Fintype I] in
theorem weight_neg (j : I) : Channels.weight (some (false,j)) = -Channels.weight (some (true,j)) := by
  funext i
  by_cases h : i = j
  · subst i; simp [Channels.weight]
  simp [Channels.weight,Pi.single_eq_of_ne h]

theorem weight_le (j : Symbol I) : length (Channels.weight j) ≤ 1 := by
  rcases j with _|⟨b,i⟩
  · simp [Channels.weight]
  cases b <;> simp [Channels.weight,length_single]

theorem bounded (hc : ∀ i, |c i| ≤ 1) (x y : Grid q × Y) (e : ℝ)
    (h : Road s d M W R u a c x y e) : |e| ≤ 1 := by
  obtain ⟨b,_,_,he,_⟩ := h.1
  rw [he]
  apply (cost_abs hc _).trans
  exact_mod_cast weight_le b.2

theorem reverse (x y : Grid q × Y) (e : ℝ)
    (h : Road s d M W R u a c x y e) : Road s d M W R u a c y x (-e) :=
  ⟨h.2,by rw [neg_neg]; exact h.1⟩

end Katznelson.Probes
end
end

/-! ## Katznelson.ProbeTape -/

/-! The finite word determines the exact drift and low displacement, while the high coordinate is followed with at most linear error. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

open Channels
variable {m r M d s k W R L : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]
    {I Y : Type} [Fintype I] [DecidableEq I] [AddCommGroup Y]
    {c : I → ℝ} {a : I → Y} {u : Y → Grid q}

abbrev Tape (q : Axis r m → ℕ) (d L : ℕ) (I : Type) := Fin L → Letter q d I

def symbol (z : Tape q d L I) (i : ℕ) : Letter q d I := if hi : i < L then z ⟨i,hi⟩ else (none,none)

def track (s : ℕ) (x : Grid q) (z : Tape q d L I) : ℕ → Grid q
  | 0 => x
  | i+1 => track s x z i + delta s (symbol z i).1

def disp (z : Tape q d L I) : ℕ → I → ℤ
  | 0 => 0
  | i+1 => disp z i + Channels.weight (symbol z i).2

variable {f : ℕ → Grid q × Y} {e : ℕ → ℝ} {z : Tape q d L I}

def Explains (s M W R : ℕ) (u : Y → Grid q) (a : I → Y) (c : I → ℝ)
    (f : ℕ → Grid q × Y) (e : ℕ → ℝ) (z : Tape q d L I) :=
  ∀ i < L, Move s M W R u a c (f i) (f (i+1)) (e i) (symbol z i)

theorem describe (h : Tolls.Travels (Road s d M W R u a c) f e L) :
    ∃ z : Tape q d L I, Explains s M W R u a c f e z := by
  choose z hz using fun i : Fin L => (h i i.isLt).1
  exact ⟨z,fun i hi => by simpa [symbol,hi] using hz ⟨i,hi⟩⟩

theorem Explains.trace (h : Explains s M W R u a c f e z) (i : ℕ) (hi : i ≤ L) :
    Near (f i).1 (track s (f 0).1 z i) (i * (4/(M:ℝ))) ∧
    (f i).2 = (f 0).2 + span (disp z i) a ∧
    Tolls.drift e i = span (disp z i) c ∧ length (disp z i) ≤ i := by
  induction i with
  | zero => simpa [disp,track,span] using near_self (f 0).1
  | succ i ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih (by omega)
    obtain ⟨h₅,h₆,h₇,_⟩ := h i hi
    rw [disp,span_add,span_add,Tolls.drift_succ,h₇,h₆,h₂,h₃,add_assoc]
    refine ⟨?_,rfl,rfl,(length_add _ _).trans (Nat.add_le_add h₄ (weight_le _))⟩
    intro j
    have ha := h₁.translate (delta s (symbol z i).1) j
    rw [track,Nat.cast_succ,add_mul,one_mul,add_comm _ (4/(M:ℝ))]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h₅ j) ha)

end Katznelson.Probes
end
end

/-! ## Katznelson.ProbeLog -/

/-! Encoding a walk with excessive drift as a forbidden trial, including the endpoint corrections and the accumulated approximation error. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

open Channels
variable {m r M d s k W R L : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]
    {I Y : Type} [Fintype I] [DecidableEq I] [AddCommGroup Y]
    {c : I → ℝ} {a : I → Y} {u : Y → Grid q}

abbrev Log (q : Axis r m → ℕ) (d W k L : ℕ) (I Y : Type) :=
  Grid q × Y × Tape q d L I × (Fin k → Fin L) × (Fin k → Fin W → Symbol I)

def scenario (q : Axis r m → ℕ) [∀ i, NeZero (q i)] (s d W k L : ℕ) (a : I → Y)
    (g : Log q d W k L I Y) : Trial q Y k :=
  let z := g.2.2.1
  let j := g.2.2.2.1
  let b := g.2.2.2.2
  ⟨fun i => track s g.1 z (j i).val,
    fun i => g.2.1 + span (disp z (j i).val + read (b i)) a⟩

theorem logged (hc : ∀ i, |c i| ≤ 1) (hf : Free a (2*(L+W)))
    (hM : (4*m:ℕ)*(L*(4/(M:ℝ))) ≤ 1)
    {f : ℕ → Grid q × Y} {e : ℕ → ℝ}
    (h : Tolls.Travels (Road s d M W R u a c) f e L)
    (he : k * (2*(W:ℝ)+2) < Tolls.drift e L) :
    Bad (R+1) (scenario q s d W k L a) u := by
  obtain ⟨z,hz⟩ := describe h
  obtain ⟨j,hj,hsep⟩ := Tolls.spaced (fun i hi => bounded hc _ _ _ (h i hi)) he
  have hu (i : Fin k) := (hz _ (j i).isLt).2.2.2 (hj i)
  unfold Active at hu
  choose v hv hp using hu
  choose w hw using fun i => short_word (hv i)
  have ht (i : Fin k) := hz.trace _ (j i).isLt.le
  refine ⟨((f 0).1,(f 0).2,z,j,w),?_,?_⟩
  · apply separate hc hf (fun i => disp z (j i).val) (fun i => read (w i))
    · exact fun i => (ht i).2.2.2.trans (j i).isLt.le
    · intro i
      rw [hw]
      exact hv i
    intro i l hil
    rw [← (ht i).2.2.1,← (ht l).2.2.1]
    exact hsep _ _ hil
  intro i
  simp only [scenario,hw,span_add,← add_assoc,← (ht i).2.1]
  apply (ht i).1.mask _ (hp i)
  push_cast at hM ⊢
  rw [add_comm (R:ℝ)]
  apply add_le_add_left
  apply le_trans _ hM
  gcongr
  exact (j i).isLt.le

end Katznelson.Probes
end
end

/-! ## Katznelson.ProbeRoad -/

/-! The actual horizontal steps and the active vertical moves are all covered by the symmetric charged graph. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

open Channels
variable {m r M d s k W R L : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]
    {I Y : Type} [Fintype I] [DecidableEq I] [AddCommGroup Y]
    {c : I → ℝ} {a : I → Y} {u : Y → Grid q}

theorem horizontal (hq : ∀ i, M^2 < q i) (hM : Real.pi ≤ M)
    {x x' : Grid q} (he : Horiz q s d M x x') (y : Y) :
    Road s d M W R u a c (x,y) (x',y) 0 := by
  obtain ⟨b,hb⟩ := compress hq hM he
  change Near (x'-x) (fallback s b) (4/(M:ℝ)) at hb
  have hf := hb.translate x
  have hr := hb.neg.translate x'
  rw [sub_add_cancel,add_comm (fallback s b)] at hf
  rw [neg_sub,sub_add_cancel,add_comm (-fallback s b)] at hr
  constructor
  · refine ⟨(some (true,b),none),?_⟩
    simp [Move,delta,Channels.weight,span,hf]
  refine ⟨(some (false,b),none),?_⟩
  simp [Move,delta,Channels.weight,span,hr]

theorem vertical (x : Grid q) (y : Y) (i : I)
    (h : Active R W u a (x,y)) (h' : Active R W u a (x,y+a i)) :
    Road s d M W R u a c (x,y) (x,y+a i) (c i) := by
  have hu : Near x x (4/(M:ℝ)) := fun j => by rw [sub_self,norm_zero]; positivity
  constructor
  · refine ⟨(none,some (true,i)),?_⟩
    simp [Move,delta,Channels.weight,span_single,hu,h]
  refine ⟨(none,some (false,i)),?_⟩
  simp [Move,delta,Channels.weight,span_single,hu,h']

end Katznelson.Probes
end
end

/-! ## Katznelson.ProbeHeights -/

/-! A single array gives approximate potentials simultaneously for all choices of bounded real charges. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

open Channels
variable {m r M d s k W R L : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]
    {I Y : Type} [Fintype I] [DecidableEq I] [AddCommGroup Y]
    {c : I → ℝ} {a : I → Y} {u : Y → Grid q}

def Heights (s d M R W : ℕ) (u : Y → Grid q) (a : I → Y) (ν : ℝ) :=
  ∀ c : I → ℝ, (∀ i, |c i| ≤ 1) →
  ∃ h : Grid q → Y → ℝ,
    (∀ x x', Horiz q s d M x x' → ∀ y, |h x' y - h x y| ≤ ν) ∧
    ∀ x y i, Active R W u a (x,y) → Active R W u a (x,y+a i) →
      |h x (y+a i) - h x y - c i| ≤ ν

theorem potentials (hq : ∀ i, M^2 < q i) (hM : Real.pi ≤ M)
    (hf : Free a (2*(L+W))) (hL : 0 < L) (hmesh : (4*m:ℕ)*(L*(4/(M:ℝ))) ≤ 1)
    {ν : ℝ} (hν : 0 < ν) (hcost : k * (2*(W:ℝ)+2) ≤ ν*L)
    (hu : ¬Bad (R+1) (scenario q s d W k L a) u) :
    Heights s d M R W u a ν := by
  intro c hc
  have hlim : Tolls.Limited (Road s d M W R u a c) L ν := by
    intro f e ht
    by_contra! he
    exact hu (logged hc hf hmesh ht (hcost.trans_lt he))
  obtain ⟨h,hh⟩ := Tolls.heights hL hν (bounded hc) reverse hlim
  refine ⟨fun x y => h (x,y),fun x x' he y => ?_,fun x y i h₁ h₂ => ?_⟩
  · simpa only [sub_zero] using hh _ _ _ (horizontal hq hM he y)
  exact hh _ _ _ (vertical x y i h₁ h₂)

end Katznelson.Probes
end
end

/-! ## Katznelson.ProbeSize -/

/-! Explicit price of the grid, sparse tickets and charged tapes, measured as powers of the main parameter. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m r M d s : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]

open Channels
variable {N k : ℕ}
theorem grid_size (h : ∀ i, q i ≤ N^30) (hk : Fintype.card (Axis r m) = k) :
    Fintype.card (Grid q) ≤ N^(30*k) := by
  unfold Grid
  rw [Fintype.card_pi,pow_mul]
  simpa only [ZMod.card,prod_const,card_univ,hk] using
    prod_le_prod (s:=univ) (fun i _ => h i)

theorem ticket_size (h : ∀ i, q i ≤ N^30) (hk : Fintype.card (Axis r m) ≤ N^2)
    (hn : 6 ≤ N) :
    Fintype.card (Ticket q d) ≤ N^(33*d) := by
  unfold Ticket
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_option,Fintype.card_sigma,pow_mul]
  apply Nat.pow_le_pow_left
  have hb : (∑ i, q i) ≤ N^32 := by
    have he := sum_le_sum (s:=univ) (fun i _ => h i)
    rw [sum_const,card_univ,smul_eq_mul] at he
    exact he.trans ((Nat.mul_le_mul_right _ hk).trans (le_of_eq (pow_add N 2 30).symm))
  simp only [ZMod.card]
  have hp := base_power hn 32 (by decide)
  rw [show (33:ℕ)=32+1 by decide,pow_succ]
  nlinarith

theorem sign_size {I : Type} [Fintype I] {a : ℕ} (h : Fintype.card I ≤ N^a)
    (hn : 6 ≤ N) : Fintype.card (Symbol I) ≤ N^(a+1) := by
  unfold Symbol
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_bool,pow_succ]
  have hp : 0 < N^a := by positivity
  nlinarith

theorem tape_size (h : ∀ i, q i ≤ N^30) (hk : Fintype.card (Axis r m) ≤ N^2)
    (hn : 6 ≤ N) (L : ℕ) :
    Fintype.card (Tape q d L (Fin (N^6))) ≤ N^((33*d+8)*L) := by
  unfold Tape
  rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
  apply Nat.pow_le_pow_left
  unfold Letter
  rw [Fintype.card_prod,show 33*d+8=33*d+1+(6+1) by omega,pow_add]
  exact Nat.mul_le_mul (sign_size (ticket_size h hk hn) hn)
    (sign_size (Fintype.card_fin _).le hn)

end Katznelson.Probes
end
end

/-! ## Katznelson.ProbeBudget -/

/-! Counting the two types of trials with one and the same exponent. Its value does not depend on the final accuracy of the high map. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m r M d s : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]

open Channels
variable {N k H W : ℕ} {Y : Type} [Fintype Y]

def price (d W H : ℕ) := 30 + 60*(H+W) + (33*d+8)*H + 2 + (7*W+1)
def rows (d W H : ℕ) := 2*(price d W H + 1)
def tax (W : ℕ) := 7*W+1

theorem budget (hq : ∀ i, q i ≤ N^30) (hN : 6 ≤ N)
    (hc : Fintype.card (Axis r m) = k) (hk : k ≤ N^2)
    (hy : Fintype.card Y ≤ N^(60*((H+W)*k)))
    (hl : H*k ≤ N^2) :
    Fintype.card (Log q d W k (H*k) (Fin (N^6)) Y) ≤ N^(price d W H*k) := by
  have ht := tape_size (d:=d) hq (hc.le.trans hk) hN (H*k)
  have he : Fintype.card (Fin k → Fin (H*k)) ≤ (N^2)^k := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact Nat.pow_le_pow_left hl _
  have hs : Fintype.card (Fin k → Fin W → Symbol (Fin (N^6))) ≤ ((N^7)^W)^k := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fun,Fintype.card_fin]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (sign_size (Fintype.card_fin _).le hN) W) k
  unfold Log
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod]
  apply (Nat.mul_le_mul (grid_size hq hc) (Nat.mul_le_mul hy
    (Nat.mul_le_mul ht (Nat.mul_le_mul he hs)))).trans
  simp only [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by omega)
  unfold price
  exact le_of_le_of_eq (Nat.le_add_right _ k) (by ring)

theorem sample_budget (hq : ∀ i, q i ≤ N^30) (hN : 6 ≤ N)
    (hc : Fintype.card (Axis r m) = k) (hk : k ≤ N^2)
    (hy : Fintype.card Y ≤ N^(60*((H+W)*k))) :
    Fintype.card (Grid q)*Fintype.card Y*(k*N^(tax W))^k ≤ N^(price d W H*k) := by
  apply (Nat.mul_le_mul (Nat.mul_le_mul (grid_size hq hc) hy)
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hk) k)).trans
  simp only [← pow_add,← pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  unfold tax price
  exact le_of_le_of_eq (Nat.le_add_right _ ((33*d+8)*H*k)) (by ring)

end Katznelson.Probes
end
end

/-! ## Katznelson.ProbeRoom -/

/-! The same parameter region makes both the ordinary union bound and the accumulated rounding error work. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m r M d s : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]

open Channels
variable {N k H W : ℕ} {Y : Type} [Fintype Y]


theorem room (hq : ∀ i, q i ≤ N^30) (hN : 6 ≤ N)
    (hc : Fintype.card (Axis r m) = k) (hk : k ≤ N^2)
    (hy : Fintype.card Y ≤ N^(60*((H+W)*k)))
    (hl : H*k ≤ N^2) (hp : 0 < k) (hr : r = rows d W H) :
    Fintype.card (Log q d W k (H*k) (Fin (N^6)) Y) +
    Fintype.card (Grid q)*Fintype.card Y*(k*N^(tax W))^k < N^(k*(r/2)) := by
  apply lt_of_le_of_lt (Nat.add_le_add (budget hq hN hc hk hy hl)
    (sample_budget (d:=d) hq hN hc hk hy))
  rw [← two_mul,hr,rows,Nat.mul_div_cancel_left _ (by decide),mul_add,mul_one,
    mul_comm k (price d W H),pow_add,mul_comm (N^_)]
  exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by omega) (base_power hN k hp))
    (by positivity)

theorem sample_room (hN : 6 ≤ N) (hk : k ≤ N^2) (hp : 0 < k) (hh : 0 < H)
    (hy : N^(20*((H+W)*k)) ≤ Fintype.card Y) :
    k*N^(tax W) ≤ Fintype.card Y := by
  apply le_trans _ hy
  apply le_trans (Nat.mul_le_mul_right _ hk)
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by omega)
  have ht : H+W ≤ (H+W)*k := Nat.le_mul_of_pos_right _ hp
  unfold tax
  omega

theorem mesh (hN : 6 ≤ N) (hm : 4*m ≤ N^2) (hl : H*k ≤ N^2) :
    (4*m:ℕ)*((H*k:ℕ)*(4/((N^5:ℕ):ℝ))) ≤ 1 := by
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  have hb : 4*m*(H*k*4) ≤ N^5 := by
    apply (Nat.mul_le_mul hm (Nat.mul_le_mul hl (show 4 ≤ N by omega))).trans
    exact le_of_eq (by ring)
  exact_mod_cast hb

end Katznelson.Probes
end
end

/-! ## Katznelson.ProbeArray -/

/-! One choice works simultaneously for every bounded charge vector and satisfies both uniform rarity estimates; no local lemma is used. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m r M d s : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]

open Channels
variable {N k H W : ℕ} {Y : Type} [Fintype Y]


variable [DecidableEq Y] [AddCommGroup Y]
theorem choose_array {R : ℕ} (hN : 6 ≤ N)
    (hc : Fintype.card (Axis r m) = k) (hk : k ≤ N^2) (hp : 0 < k)
    (hr : r = rows d W H) (hh : 0 < H)
    (hn : (4*(R+1)+1)^2 * N ≤ m / 2 + 1) (hl : H*k ≤ N^2)
    (hq : ∀ i, (N^5)^2 < q i) (ht : ∀ i, q i ≤ N^30) (hM : Real.pi ≤ (N^5:ℕ))
    (hy : N^(20*((H+W)*k)) ≤ Fintype.card Y)
    (hy' : Fintype.card Y ≤ N^(60*((H+W)*k)))
    {a : Fin (N^6) → Y} (hf : Free a (2*((H+W)*k)))
    {ν : ℝ} (hν : 0 < ν) (hcost : (2*(W:ℝ)+2) ≤ ν*H) :
    ∃ u : Y → Grid q, Rare (N^(tax W)) (R+1) u ∧ Heights s d (N^5) R W u a ν := by
  have hv : 2*(tax W) ≤ r := by
    rw [hr,rows,tax,price]
    omega
  have hm : 4*m ≤ N^2 := by
    have h : 0 < r := by unfold tax at hv; omega
    have hg : r*(4*m) = k := by simpa only [Axis,Point,Fintype.card_prod,Fintype.card_fin] using hc
    exact (Nat.le_mul_of_pos_left _ h).trans (hg.le.trans hk)
  obtain ⟨u,hu,he⟩ := pick hn hq hM (by omega) hp hv (sample_room hN hk hp hh hy)
    (scenario q s d W k (H*k) a) (room ht hN hc hk hy' hl hp hr)
  have hg : Free a (2*(H*k+W)) := by
    intro v h₁ h₂
    have ht' : W ≤ W*k := Nat.le_mul_of_pos_right _ hp
    apply hf v _ h₂
    rw [add_mul]
    omega
  refine ⟨u,hu,potentials hq hM hg (by positivity) (mesh hN hm hl) hν ?_ he⟩
  rw [Nat.cast_mul,← mul_assoc,mul_comm (ν * _)]
  exact mul_le_mul_of_nonneg_left hcost (by positivity)

end Katznelson.Probes
end
end

/-! ## Katznelson.ProbeStatus -/

/-! A smoothed status is a capped lower envelope. Only words of length at most six times the taper scale are needed to realize uncapped minima. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

open Channels
variable {m r M d s R L : ℕ} {q : Axis r m → ℕ}
    {I Y : Type} [Fintype I] [DecidableEq I] [AddCommGroup Y]
    {u : Y → Grid q} {a : I → Y} {A J : ℕ}

def field (A : ℕ) (u : Y → Grid q) (x : Grid q) (y : Y) :=
  (A:ℂ)⁻¹ • array (x+u y)

def charge (A J : ℕ) (u : Y → Grid q) (a : I → Y) (x : Grid q) (y : Y) (v : I → ℤ) :=
  ‖field A u x (y+span v a)‖ + length v / (J:ℝ)

theorem cheapest (A J : ℕ) (u : Y → Grid q) (a : I → Y) (x : Grid q) (y : Y) :
    ∃ v, ∀ w, length w ≤ 6*J → charge A J u a x y v ≤ charge A J u a x y w := by
  let f (w : Fin (6*J) → Symbol I) := charge A J u a x y (read w)
  obtain ⟨w,_,hw⟩ := exists_min_image univ f univ_nonempty
  refine ⟨read w,fun v hv => ?_⟩
  obtain ⟨b,rfl⟩ := short_word hv
  exact hw b (mem_univ _)

def status (A J : ℕ) (u : Y → Grid q) (a : I → Y) (x : Grid q) (y : Y) :=
  min 6 (charge A J u a x y (cheapest A J u a x y).choose)

variable {x x' : Grid q} {y : Y}

theorem status_mem : status A J u a x y ∈ Set.Icc (0:ℝ) 6 := by
  refine ⟨?_,min_le_left _ _⟩
  unfold status charge
  positivity

theorem realizes (h : status A J u a x y < 6) :
    ∃ v, status A J u a x y = charge A J u a x y v := by
  unfold status at h ⊢
  exact ⟨_,min_eq_right (by grind)⟩

theorem status_le (hJ : 0 < J) (v : I → ℤ) :
    status A J u a x y ≤ charge A J u a x y v := by
  by_cases hv : length v ≤ 6*J
  · exact (min_le_right _ _).trans ((cheapest A J u a x y).choose_spec _ hv)
  apply status_mem.2.trans
  exact le_add_of_nonneg_of_le (norm_nonneg _) ((le_div_iff₀ (by positivity : (0:ℝ) < J)).mpr
    (by exact_mod_cast (le_of_not_ge hv)))

theorem capped (hJ : 0 < J) : status A J u a x y ≤ ‖field A u x y‖ := by
  simpa [charge,span] using status_le (u:=u) (a:=a) (A:=A) (x:=x) (y:=y) hJ 0

end Katznelson.Probes
end
end

/-! ## Katznelson.ProbeTaper -/

/-! The capped minimum is stable under horizontal changes of the raw field and changes by at most one taper unit per generator. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

open Channels
variable {m r M d s R L : ℕ} {q : Axis r m → ℕ}
    {I Y : Type} [Fintype I] [DecidableEq I] [AddCommGroup Y]
    {u : Y → Grid q} {a : I → Y} {A J : ℕ}

variable {x x' : Grid q} {y y' : Y} {ε : ℝ}

theorem change (hJ : 0 < J) (hε : 0 ≤ ε)
    (h : ∀ v, ∃ w, charge A J u a x' y' w ≤ charge A J u a x y v + ε) :
    status A J u a x' y' - status A J u a x y ≤ ε := by
  rcases lt_or_eq_of_le (status_mem (A:=A) (J:=J) (a:=a) (u:=u) (x:=x) (y:=y)).2 with hl|he
  · obtain ⟨v,hv⟩ := realizes hl
    obtain ⟨w,hw⟩ := h v
    rw [hv,sub_le_iff_le_add']
    exact (status_le hJ w).trans hw
  rw [he]
  exact (sub_nonpos.mpr status_mem.2).trans hε

theorem vertical_cost (A : ℕ) (u : Y → Grid q) (a : I → Y) (x : Grid q) (y : Y)
    (hJ : 0 < J) (i : I) :
    |status A J u a x (y+a i) - status A J u a x y| ≤ 1/(J:ℝ) := by
  rw [abs_sub_le_iff]
  constructor
  · apply change hJ (by positivity)
    intro v
    refine ⟨v - Pi.single i 1,?_⟩
    have hl := length_sub v (Pi.single i 1)
    rw [length_single,Int.natAbs_one] at hl
    unfold charge
    rw [span_sub,span_single,one_zsmul,show y+a i+(span v a-a i)=y+span v a by abel,
      add_assoc _ _ (1/(J:ℝ)),← add_div]
    gcongr
    exact_mod_cast hl
  apply change hJ (by positivity)
  intro v
  refine ⟨v + Pi.single i 1,?_⟩
  have hl := length_add v (Pi.single i 1)
  rw [length_single,Int.natAbs_one] at hl
  unfold charge
  rw [span_add,span_single,one_zsmul,show y+(span v a+a i)=y+a i+span v a by abel,
    add_assoc _ _ (1/(J:ℝ)),← add_div]
  gcongr
  exact_mod_cast hl

theorem shift_cost (hJ : 0 < J) (hε : 0 ≤ ε)
    (he : ∀ z, |‖field A u x' z‖ - ‖field A u x z‖| ≤ ε) (a : I → Y) (y : Y) :
    |status A J u a x' y - status A J u a x y| ≤ ε := by
  rw [abs_sub_le_iff]
  constructor
  · apply change hJ hε
    intro v
    exact ⟨v,by unfold charge; linarith [(abs_sub_le_iff.mp (he (y+span v a))).1]⟩
  apply change hJ hε
  intro v
  exact ⟨v,by unfold charge; linarith [(abs_sub_le_iff.mp (he (y+span v a))).2]⟩

end Katznelson.Probes
end
end

/-! ## Katznelson.ProbeActive -/

/-! If the taper can be visible at either endpoint, both endpoint charges are controlled by the enlarged test. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

open Channels
variable {m r M d s R L : ℕ} {q : Axis r m → ℕ}
    {I Y : Type} [Fintype I] [DecidableEq I] [AddCommGroup Y]
    {u : Y → Grid q} {a : I → Y} {A J : ℕ}

theorem active {x : Grid q} {y : Y} (hA : 0 < A) (hJ : 0 < J)
    (h : status A J u a x y < 4) :
    Active (4*A) (4*J) u a (x,y) := by
  obtain ⟨v,hv⟩ := realizes (h.trans (by norm_num : (4:ℝ) < 6))
  rw [hv,charge] at h
  let z := y+span v a
  refine ⟨v,?_,?_⟩
  · have hh : (length v:ℝ) / J ≤ 4 :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans h.le
    have hb := (div_le_iff₀ (by positivity : (0:ℝ) < J)).mp hh
    exact_mod_cast hb
  have hh : ‖field A u x z‖ ≤ 4 :=
    (le_add_of_nonneg_right (by positivity)).trans h.le
  rw [field,norm_smul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (by positivity),mul_comm] at hh
  intro t
  exact (norm_le_pi_norm (array (x+u z)) t).trans (by push_cast; exact hh)

theorem both_active {x : Grid q} {y : Y} {i : I} (hA : 0 < A) (hJ : 0 < J)
    (h : status A J u a x y < 3 ∨ status A J u a x (y+a i) < 3) :
    Active (4*A) (4*J) u a (x,y) ∧ Active (4*A) (4*J) u a (x,y+a i) := by
  have hh := (vertical_cost A u a x y hJ i).trans
    (div_le_self (by norm_num) (show 1 ≤ (J:ℝ) by exact_mod_cast hJ))
  rw [abs_sub_le_iff] at hh
  constructor <;> apply active hA hJ <;> rcases h with h|h <;> linarith

end Katznelson.Probes
end
end

/-! ## Katznelson.ProbeUnion -/

/-! Pay for the union over every short correction, leaving a saving of one full power of N. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

open Channels
variable {m r W R J A N : ℕ} {q : Axis r m → ℕ}
    {Y : Type} [AddCommGroup Y]
    {u : Y → Grid q} {a : Fin (N^6) → Y}

theorem small_union {Z : Type} [Fintype Z] (hN : 6 ≤ N)
    (f : Z → Grid q × Y)
    (h : ∀ b (B : Finset Z), (∀ z ∈ B, Low (R+1) ((f z).1 + u ((f z).2+b))) →
      B.card * N^(tax W) ≤ Fintype.card Z)
    (C : Finset Z) (hc : ∀ z ∈ C, Active R W u a (f z)) :
    C.card * N ≤ Fintype.card Z := by
  classical
  let D (v : Fin W → Symbol (Fin (N^6))) :=
    univ.filter fun z => Low (R+1) ((f z).1 + u ((f z).2+span (read v) a))
  have he : C.card * N^(tax W) ≤
      Fintype.card (Fin W → Symbol (Fin (N^6))) * Fintype.card Z := by
    apply covering _ D
    · intro z hz
      obtain ⟨v,hv,hw⟩ := hc z hz
      obtain ⟨w,rfl⟩ := short_word hv
      exact ⟨w,mem_filter.mpr ⟨mem_univ _,fun i => (hw i).trans (by simp)⟩⟩
    exact fun w => h _ _ (fun _ hz => (mem_filter.mp hz).2)
  have ht : Fintype.card (Fin W → Symbol (Fin (N^6))) ≤ N^(7*W) := by
    rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left (sign_size (Fintype.card_fin _).le hN) W
  rw [tax,pow_succ,mul_left_comm] at he
  exact le_of_mul_le_mul_left (he.trans (Nat.mul_le_mul_right _ ht)) (by positivity)

end Katznelson.Probes
end
end

/-! ## Katznelson.ProbeTilt -/

/-! Status changes little horizontally because the entire raw field rotates almost by a common unit scalar. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

open Channels
variable {m r M d s R L : ℕ} {q : Axis r m → ℕ}
    {I Y : Type} [Fintype I] [DecidableEq I] [AddCommGroup Y]
    {u : Y → Grid q} {a : I → Y} {A J : ℕ}

variable {x x' : Grid q} {y : Y} {ε : ℝ} [∀ i, NeZero (q i)]

omit [AddCommGroup Y] in
theorem tilted (hA : 0 < A)
    (he : (4*m:ℕ)*(3/(M:ℝ))+2*d ≤ ε*A)
    (h : Horiz q s d M x x') (u : Y → Grid q) (y : Y) :
    ‖field A u x' y - ch 1 (root s) • field A u x y‖ ≤ ε := by
  have hl : ‖array (x'+u y) - ch 1 (root s) • array (x+u y)‖ ≤
      (4*m:ℕ)*(3/(M:ℝ))+2*d := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro t
    have hb := row (x+u y) h t
    rw [show x+u y+(x'-x) = x'+u y by abel] at hb
    exact hb
  rw [field,field,smul_comm (ch 1 _),← smul_sub,norm_smul,norm_inv,
    Complex.norm_natCast,inv_mul_le_iff₀ (by positivity),mul_comm (A:ℝ)]
  exact hl.trans he

theorem moved (hA : 0 < A) (hJ : 0 < J) (hε : 0 ≤ ε)
    (he : (4*m:ℕ)*(3/(M:ℝ))+2*d ≤ ε*A)
    (h : Horiz q s d M x x') (u : Y → Grid q) (a : I → Y) (y : Y) :
    |status A J u a x' y - status A J u a x y| ≤ ε := by
  apply shift_cost hJ hε _ a y
  intro z
  have hb := (abs_norm_sub_norm_le _ _).trans (tilted hA he h u z)
  rwa [norm_smul,ch_norm,one_mul] at hb

end Katznelson.Probes
end
end

/-! ## Katznelson.ProbeSparse -/

/-! Two pointwise rarity statements for the smoothed status. -/
section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

open Channels
variable {m r W R J A N : ℕ} {q : Axis r m → ℕ}
    {Y : Type} [AddCommGroup Y]
    {u : Y → Grid q} {a : Fin (N^6) → Y}

variable [∀ i, NeZero (q i)] [Fintype Y]

def Sparse (N : ℕ) (r : Grid q → Y → ℝ) :=
  (∀ x (C : Finset Y), (∀ y ∈ C, r x y < 4) → C.card * N ≤ Fintype.card Y) ∧
  ∀ y (C : Finset (Grid q)), (∀ x ∈ C, r x y < 4) → C.card * N ≤ Fintype.card (Grid q)

theorem sparse (hN : 6 ≤ N) (hA : 0 < A) (hJ : 0 < J)
    (hr : Rare (N^(tax (4*J))) (4*A+1) u) : Sparse N (status A J u a) := by
  classical
  constructor
  · intro x C hc
    apply small_union hN (fun y => (x,y)) _ C (fun y hy => active hA hJ (hc y hy))
    intro b B hb
    have hh := hr.1 x (B.map (Equiv.addRight b).toEmbedding) (by
      intro y hy
      obtain ⟨t,ht,rfl⟩ := mem_map.mp hy
      exact hb _ ht)
    rwa [card_map] at hh
  intro y C hc
  exact small_union hN (fun x => (x,y)) (fun b => hr.2 (y+b)) C
    (fun x hx => active hA hJ (hc x hx))

end Katznelson.Probes
end
end

/-! ## Katznelson.SwitchRamp -/

/-! Piecewise linear ramps used for the status and high tests. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

def clip (v : ℝ) := min 1 (max 0 v)
variable {z w ε : ℝ}

theorem clip_mem (v : ℝ) : clip v ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem clip_zero (h : z ≤ 0) : clip z = 0 := by simp [clip,max_eq_left h]
theorem clip_one (h : 1 ≤ z) : clip z = 1 :=
  min_eq_left (h.trans (le_max_right _ _))

theorem clip_shift (h : z ≤ w + ε) (he : 0 ≤ ε) : clip z ≤ clip w + ε := by
  unfold clip
  rw [← min_add_add_right,← max_add_add_right]
  exact min_le_min (le_add_of_nonneg_right he)
    (max_le_max (le_add_of_nonneg_right he) h)

theorem clip_close (h : |z-w| ≤ ε) : |clip z - clip w| ≤ ε := by
  have he := (abs_nonneg _).trans h
  rw [abs_sub_le_iff,sub_le_iff_le_add',sub_le_iff_le_add']
  exact ⟨clip_shift (by linarith [(abs_sub_le_iff.mp h).1]) he,
    clip_shift (by linarith [(abs_sub_le_iff.mp h).2]) he⟩

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchCrest -/

/-! The height of the earlier bands, with the value zero for an empty prefix. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {B : ℕ} {f g : Fin B → ℝ} {b : Fin B} {ε : ℝ}

def crest (f : Fin B → ℝ) (b : Fin B) :=
  univ.sup' ⟨b,mem_univ _⟩ (fun i => if i<b then f i else 0)

theorem under {i : Fin B} (hi : i < b) : f i ≤ crest f b := by
  simpa only [crest,ite_eq_left hi] using
    le_sup' (s:=univ) (fun j => if j<b then f j else 0) (mem_univ i)

theorem crest_le {z : ℝ} (hz : 0 ≤ z) (h : ∀ i < b, f i ≤ z) : crest f b ≤ z := by
  apply sup'_le
  intro i _
  split
  · exact h _ ‹_›
  exact hz

theorem crest_pos (f : Fin B → ℝ) (b : Fin B) : 0 ≤ crest f b := by
  simpa [crest] using le_sup' (s:=univ) (fun j => if j<b then f j else 0) (mem_univ b)

theorem crest_shift (he : 0 ≤ ε) (h : ∀ i < b, f i - g i ≤ ε) :
    crest f b - crest g b ≤ ε := by
  rw [sub_le_iff_le_add]
  exact crest_le (add_nonneg he (crest_pos _ _)) fun i hi =>
    (sub_le_iff_le_add.mp (h i hi)).trans (add_le_add_right (under hi) _)

theorem crest_close (he : 0 ≤ ε) (h : ∀ i, |f i - g i| ≤ ε) :
    |crest f b - crest g b| ≤ ε := by
  exact abs_sub_le_iff.mpr ⟨crest_shift he (fun i _ => (abs_sub_le_iff.mp (h i)).1),
    crest_shift he (fun i _ => (abs_sub_le_iff.mp (h i)).2)⟩

theorem crest_same (h : ∀ i < b, f i = g i) : crest f b = crest g b := by
  apply le_antisymm
  · exact crest_le (crest_pos _ _) fun i hi => (h i hi).le.trans (under hi)
  exact crest_le (crest_pos _ _) fun i hi => (h i hi).ge.trans (under hi)

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchLevel -/

/-! An alternative to the product cutoff: the first band reaching three halves has weight one, and a predecessor reaching two erases the whole later tail. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {B : ℕ} {f g : Fin B → ℝ} {b : Fin B} {ε : ℝ}

def level (f : Fin B → ℝ) (b : Fin B) :=
  min (clip (2*f b-2)) (clip (4-2*crest f b))

theorem level_mem (f : Fin B → ℝ) (b : Fin B) : level f b ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min (clip_mem _).1 (clip_mem _).1,(min_le_left _ _).trans (clip_mem _).2⟩

theorem level_pos (h : 0 < level f b) : 1 < f b := by
  by_contra! he
  have hd := h.trans_le (min_le_left _ _)
  rw [clip_zero (by linarith)] at hd
  exact lt_irrefl _ hd

theorem level_max (h : 3/2 ≤ f b) (hg : ∀ i < b, f i ≤ 3/2) : level f b = 1 := by
  have he := crest_le (by norm_num : (0:ℝ) ≤ 3/2) hg
  rw [level,clip_one (by linarith),clip_one (by linarith),min_self]

theorem blocked {i : Fin B} (hi : i < b) (h : 2 ≤ f i) : level f b = 0 := by
  have he := h.trans (under hi)
  rw [level,clip_zero (z:=4-2*crest f b) (by linarith),min_eq_right (clip_mem _).1]

theorem level_same (h : ∀ i ≤ b, f i = g i) : level f b = level g b := by
  rw [level,level,h b le_rfl,crest_same (f:=f) (g:=g) (fun i hi => h i hi.le)]

theorem reaches (h : ∃ i, 3/2 ≤ f i) : ∃ i, level f i = 1 := by
  classical
  let S := univ.filter fun i => 3/2 ≤ f i
  obtain ⟨i,hi⟩ := h
  have hn : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  refine ⟨S.min' hn,level_max (mem_filter.mp (S.min'_mem hn)).2 ?_⟩
  intro j hj
  exact le_of_not_gt fun hh => hj.not_ge (min'_le S j (mem_filter.mpr ⟨mem_univ _,hh.le⟩))


theorem min_close {x y p q : ℝ} (h : |x-y| ≤ ε) (a : |p-q| ≤ ε) :
    |min x p - min y q| ≤ ε := by
  rw [abs_sub_le_iff,sub_le_iff_le_add',sub_le_iff_le_add',
    ← min_add_add_right,← min_add_add_right]
  rw [abs_sub_le_iff,sub_le_iff_le_add',sub_le_iff_le_add'] at h a
  exact ⟨min_le_min h.1 a.1,min_le_min h.2 a.2⟩

theorem level_close (he : 0 ≤ ε) (h : ∀ i, |f i - g i| ≤ ε) :
    |level f b - level g b| ≤ 2*ε := by
  apply min_close
  · apply clip_close
    rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (h b) (by norm_num)
  apply clip_close
  rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (crest_close he h) (by norm_num)

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchAngle -/

/-! Angles are full before the first large band, vanish after the first blocking band, and do not depend on later bands. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {B : ℕ} {f g : Fin B → ℝ} {b : Fin B} {ε : ℝ}

def angle (f : Fin B → ℝ) (b : Fin B) : Angle :=
  ⟨π/2 * clip (3-crest f b),mul_nonneg (by positivity) (clip_mem _).1,
    mul_le_of_le_one_right (by positivity) (clip_mem _).2⟩

theorem lit (h : ∀ i < b, f i ≤ 2) : angle f b = full := by
  have he := crest_le (by norm_num : (0:ℝ) ≤ 2) h
  exact Subtype.ext (show π/2 * clip (3-crest f b) = π/2 by
    rw [clip_one (by linarith),mul_one])

theorem dark {i : Fin B} (hi : i < b) (h : 3 ≤ f i) : angle f b = shut := by
  have he := h.trans (under hi)
  exact Subtype.ext (show π/2 * clip (3-crest f b) = 0 by
    rw [clip_zero (by linarith),mul_zero])

theorem angle_same (h : ∀ i < b, f i = g i) : angle f b = angle g b := by
  apply Subtype.ext
  simp only [angle,crest_same h]

theorem angle_close (he : 0 ≤ ε) (h : ∀ i, |f i - g i| ≤ ε) :
    dist (angle f b) (angle g b) ≤ π/2 * ε := by
  simp only [angle,Subtype.dist_eq,Real.dist_eq,← mul_sub,abs_mul,
    abs_of_pos (show 0 < π/2 by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply clip_close
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact crest_close he h

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchLine -/

/-! The one-channel interface. Phases are angles on the circle and enter the proof only via pure complex unit quaternions. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

structure Lamp where
  status : ℝ
  phase : Torus
  high : Spin

abbrev Line (B : ℕ) := Fin B → Lamp
def scores {B : ℕ} (f : Line B) := fun b => (f b).status
def port {B : ℕ} (f : Line B) (b : Fin B) : Gate :=
  (angle (scores f) b,rot (f b).phase)

def output {B : ℕ} (f : Line B) (b : Fin B) :=
  if 0 < level (scores f) b then (f b).high else 1

variable {B : ℕ} {f g : Line B} {b : Fin B} {ε η : ℝ} {t m : ℕ}

structure Slide (t : ℕ) (ε η : ℝ) (f g : Line B) : Prop where
  score : ∀ i, |scores g i - scores f i| ≤ ε
  phase : ∀ i, dist (rot (g i).phase) (rot (f i).phase) ≤ η
  high : ∀ i, 1 < scores f i → 1 < scores g i →
    dist (g i).high (twist t 1 * (f i).high) ≤ η

structure Push (b : Fin B) (m : ℕ) (ε : ℝ) (f g : Line B) : Prop where
  score : ∀ i, |scores g i - scores f i| ≤ ε
  same : ∀ i, i ≠ b → scores g i = scores f i ∧ (g i).high = (f i).high
  early : ∀ i < b, (g i).phase = (f i).phase
  phase : dist (rot (g b).phase) (twist m 1 * rot (f b).phase) ≤ ε
  late : ∀ j, b < j → (scores f b < 3 ∨ scores g b < 3) →
    dist (rot (g j).phase) (rot (f j).phase) ≤ ε

theorem Push.start (h : Push b m ε f g) {i : Fin B} (hi : i ≤ b) :
    angle (scores g) i = angle (scores f) i :=
  angle_same fun j hj => (h.same j (hj.trans_le hi).ne).1

theorem Push.guard (h : Push b m ε f g)
    (hg : angle (scores f) b ≠ full) :
    ∃ i < b, 2 < scores f i ∧ 2 < scores g i := by
  by_contra! hn
  apply hg
  apply lit
  intro i hi
  by_contra! he
  exact he.not_ge (by rw [← (h.same _ hi.ne).1]; exact hn i hi he)

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchErase -/

/-! An earlier large band erases even the unweighted high input, making the vertical invariance exact. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {B : ℕ} {f g : Line B} {b : Fin B} {ε η : ℝ} {t m : ℕ}

theorem Push.hide (h : Push b m ε f g) (hp : ∃ i < b, 2 ≤ scores f i) (j : Fin B) :
    level (scores g) j = level (scores f) j ∧ output g j = output f j := by
  rcases lt_or_ge j b with hj|hj
  · have hl := level_same (b:=j) (f:=scores g) (g:=scores f) (fun i hi =>
      (h.same i (hi.trans_lt hj).ne).1)
    exact ⟨hl,by simp only [output,hl,(h.same j hj.ne).2]⟩
  obtain ⟨i,hi,he⟩ := hp
  have hg : 2 ≤ scores g i := by rwa [(h.same _ hi.ne).1]
  simp [output,blocked (hi.trans_le hj) he,blocked (hi.trans_le hj) hg]

theorem Slide.output_close (h : Slide t ε η f g) (i : Fin B)
    (hf : 0 < level (scores f) i) (hg : 0 < level (scores g) i) :
    dist (output g i) (twist t 1 * output f i) ≤ η := by
  simp only [output,ite_eq_left hf,ite_eq_left hg]
  exact h.high i (level_pos hf) (level_pos hg)

theorem Slide.close (h : Slide t ε η f g) (he : 0 ≤ ε) (b : Fin B) :
    dist (port g b) (port f b) ≤ max (π/2 * ε) η := by
  rw [port,port,Prod.dist_eq]
  exact max_le_max (angle_close he h.score) (h.phase b)

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchTurn -/

/-! Link the directed phase estimates to the two orientations required by the recursive gate test. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {B : ℕ} {f g : Line B} {b : Fin B} {ε η : ℝ} {t m : ℕ}

theorem close_sym {p q : Gate} (h : Close ε p q) : Close ε q p :=
  h.imp (fun he => by rwa [dist_comm]) And.symm

theorem Push.lateral (h : Push b m ε f g) (he : 0 ≤ ε)
    (hη : max (π/2 * ε) ε < η) (j : Fin B) (hj : j ≠ b) :
    Close η (port g j) (port f j) := by
  rcases lt_or_gt_of_ne hj with hj|hj
  · apply Or.inl
    rw [port,port,h.early j hj,h.start hj.le,dist_self]
    exact he.trans_lt ((le_max_right _ _).trans_lt hη)
  by_cases hv : scores f b < 3 ∨ scores g b < 3
  · apply Or.inl
    rw [port,port,Prod.dist_eq]
    exact (max_le_max (angle_close he h.score) (h.late _ hj hv)).trans_lt hη
  push Not at hv
  exact Or.inr ⟨dark hj hv.2,dark hj hv.1⟩

theorem Push.turn {n : ℕ} (h : Push b (modulus (n+1)) ε f g) (he : 0 ≤ ε)
    (hη : ε < η) : Close η (port g b) (rotated n 1 (port f b)) := by
  apply Or.inl
  rw [rotated,port,port,Prod.dist_eq]
  dsimp only
  rw [h.start le_rfl,dist_self]
  exact max_lt (he.trans_lt hη) (h.phase.trans_lt hη)

theorem return_turn {n : ℕ} {p q : Gate}
    (h : Close η p (rotated n 1 q)) : Close η q (rotated n (-1) p) := by
  rcases h with ht|⟨hp,hq⟩
  · apply Or.inl
    rw [rotated,Prod.dist_eq] at ht ⊢
    dsimp only at ht ⊢
    rw [dist_comm q.1,← spin_left (twist (modulus (n+1)) 1),← mul_assoc,
      ← twist_add,add_neg_cancel,twist_zero,one_mul,dist_comm _ p.2]
    exact ht
  exact Or.inr ⟨hq,hp⟩

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchBoard -/

/-! Whenever one endpoint is not bad both endpoint weight families are peaked. The high test then changes by an approximate antipode. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {I : Type} {B : I → ℕ}
abbrev Cell (B : I → ℕ) := Σ i, Fin (B i)
abbrev Board (B : I → ℕ) := ∀ i, Line (B i)

def brightness (f : Board B) (c : Cell B) := level (scores (f c.1)) c.2
def beams (f : Board B) (c : Cell B) := output (f c.1) c.2
def Bad (f : Board B) := ∀ i j, scores (f i) j < 2
def light (f : Board B) : Bool := by classical exact decide (Bad f)

@[simp] theorem light_iff (f : Board B) : light f = true ↔ Bad f := by
  classical
  simp [light]

theorem light_off {f : Board B} {i : I} {j : Fin (B i)}
    (h : 2 ≤ scores (f i) j) : light f = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  exact h.not_gt ((light_iff _).mp he i j)

theorem peak {f : Board B} (h : ∃ i j, 3/2 ≤ scores (f i) j) :
    Peaked (brightness f) := by
  obtain ⟨i,j,hj⟩ := h
  obtain ⟨b,hb⟩ := reaches ⟨j,hj⟩
  exact ⟨fun c => level_mem _ _,⟨⟨i,b⟩,hb⟩⟩

theorem peaks {f g : Board B} {ε : ℝ} (he : ε ≤ 1/2)
    (h : ∀ i j, |scores (g i) j - scores (f i) j| ≤ ε)
    (hl : light f ≠ true ∨ light g ≠ true) :
    Peaked (brightness f) ∧ Peaked (brightness g) := by
  simp only [ne_eq,light_iff,Bad] at hl
  push Not at hl
  rcases hl with ⟨i,j,hij⟩|⟨i,j,hij⟩ <;>
    have hu := abs_le.mp (h i j) <;>
    exact ⟨peak ⟨i,j,by linarith⟩,peak ⟨i,j,by linarith⟩⟩

variable {δ : ℝ}

def head (D : Blender (Cell B) 2 δ) (f : Board B) :=
  D.g (brightness f) (beams f)

theorem spins (D : Blender (Cell B) 2 δ) {f g : Board B} {ε η : ℝ} (he : 0 ≤ ε)
    (het : ε ≤ 1/2) (hw : 2*ε ≤ D.tol) (hh : η ≤ D.tol)
    (h : ∀ i, Slide D.s ε η (f i) (g i))
    (hl : light f ≠ true ∨ light g ≠ true) :
    dist (head D g) (-head D f) ≤ δ := by
  obtain ⟨ha,hb⟩ := peaks het (fun i => (h i).score) hl
  rw [← minus_turn 1 (Or.inl rfl)]
  exact D.ok 1 _ _ _ _ ha hb (fun c => (level_close he (h c.1).score).trans hw)
    (fun c hv hu => ((h c.1).output_close c.2 hv hu).trans hh)

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchFixed -/

/-! Vertical invariance of the combined high signal when a gate is not fully open, in either orientation. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {I : Type} {B : I → ℕ} {f g : Board B}
    {i : I} {b : Fin (B i)} {m : ℕ} {ε δ : ℝ}

structure Lift (i : I) (b : Fin (B i)) (m : ℕ) (ε : ℝ) (f g : Board B) : Prop where
  still : ∀ j, j ≠ i → g j = f j
  action : Push b m ε (f i) (g i)

theorem Lift.erase (h : Lift i b m ε f g) (hp : ∃ j < b, 2 ≤ scores (f i) j) :
    brightness g = brightness f ∧ beams g = beams f := by
  suffices h' : ∀ c, brightness g c = brightness f c ∧ beams g c = beams f c from
    ⟨funext fun c => (h' c).1,funext fun c => (h' c).2⟩
  rintro ⟨l,k⟩
  by_cases he : l = i
  · subst l
    exact h.action.hide hp k
  simp [brightness,beams,h.still l he]

theorem Lift.guarded (h : Lift i b m ε f g) (D : Blender (Cell B) 2 δ)
    (hp : (port (f i) b).1 ≠ full ∨ (port (g i) b).1 ≠ full) :
    head D g = head D f ∧ light g = false ∧ light f = false := by
  have hh : angle (scores (f i)) b ≠ full := by
    change angle (scores (f i)) b ≠ full ∨ angle (scores (g i)) b ≠ full at hp
    rwa [h.action.start le_rfl,or_self] at hp
  obtain ⟨j,hj,hf,hg⟩ := h.action.guard hh
  obtain ⟨hb,he⟩ := h.erase ⟨j,hj,hf.le⟩
  exact ⟨by rw [head,head,hb,he],light_off hg.le,light_off hf.le⟩

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchDial -/

/-! A cyclic phase register, its real representative, and the distance in the quaternion metric. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

open scoped Quaternion
variable {p M : ℕ}

def turn (z : ZMod p) := z.val • root p
def amount (z : ZMod p) : ℝ := z.val / (p:ℝ)

theorem amount_unit [NeZero p] (z : ZMod p) : |amount z| ≤ 1 := by
  unfold amount
  rw [abs_of_nonneg (by positivity)]
  exact div_le_one_of_le₀ (by exact_mod_cast z.val_lt.le) (by positivity)

theorem amount_turn (z : ZMod p) : ((amount z):Torus) = turn z := by
  rw [turn,root,← AddCircle.coe_nsmul,nsmul_eq_mul,mul_one_div]
  rfl

theorem turn_add [NeZero p] (x y : ZMod p) : turn (x+y) = turn x + turn y := by
  apply AddCircle.injective_toCircle one_ne_zero
  apply Subtype.ext
  have h : ch 1 (turn (x+y)) = ch 1 (turn x + turn y) := by
    rw [ch_add']
    exact sig_add x y
  simpa [ch] using h

theorem spin_dist (a b : Torus) : dist (rot a) (rot b) = ‖ch 1 a - ch 1 b‖ := by
  rw [Subtype.dist_eq,dist_eq_norm]
  have h : (rot a).val - (rot b).val = joinQ (ch 1 a - ch 1 b) 0 := by
    ext <;> simp [joinQ,rot,ch]
  rw [h]
  have he := joinQ_norm (ch 1 a - ch 1 b) 0
  rw [norm_zero,zero_pow (by decide),add_zero] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem dial [NeZero p] (hp : M^2 < p) (hm : Real.pi ≤ M) (s : ℕ) :
    dist (rot (turn (tuning p s 1 : ZMod p))) (twist s 1) ≤ 1/(M:ℝ) := by
  rw [twist_one,spin_dist]
  change ‖FiniteRotation.signal _ - ch 1 (root s)‖ ≤ _
  rw [sig_int]
  exact tuned hp hm _ _

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchPipe -/

/-! A band step translates its own phase and may affect every later phase register. It changes no earlier register and has exactly the triangular spectrum needed above. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

open Channels
variable {B : ℕ} {p q : Fin B → ℕ} {U : Type}
abbrev Ringlets (p : Fin B → ℕ) := ∀ b, ZMod (p b)
abbrev Masks (p q : Fin B → ℕ) := Ringlets p × Ringlets q
abbrev Token (p q : Fin B → ℕ) (b : Fin B) := ZMod (p b) × Ringlets q
abbrev Tokens (p q : Fin B → ℕ) (U : Type) := ∀ b, U → Token p q b

def pipe (p q : Fin B → ℕ) (b : Fin B) : Token p q b →+ Masks p q where
  toFun w := (Pi.single b w.1,fun i => if b < i then w.2 i else 0)
  map_zero' := by ext <;> simp
  map_add' x y := by
    apply Prod.ext
    · funext j
      by_cases h : j = b
      · subst j; simp
      simp [Pi.single_eq_of_ne h]
    funext j
    by_cases h : b < j <;> simp [h]

def central (p : Fin B → ℕ) (k : Ringlets q) (b : Fin B) : Masks p q :=
  (0,Pi.single b (k b))

def hop (k : Ringlets q) (a : Tokens p q U) (b : Fin B) :=
  translate (central p k b) (pipe p q b) (a b)

theorem shoots (k : Ringlets q) (p : Fin B → ℕ) (i j : Fin B) (h : i < j) :
    ∃ w, pipe p q i w = central p k j := by
  refine ⟨(0,Pi.single j (k j)),?_⟩
  apply Prod.ext
  · simp [pipe,central]
  funext b
  by_cases e : b = j
  · subst b; simp [pipe,central,h]
  simp [pipe,central,Pi.single_eq_of_ne e]

theorem hop_fair [∀ b, NeZero (p b)] [∀ b, NeZero (q b)] [Fintype U] [Nonempty U]
    (k : Ringlets q) {a : Tokens p q U} {β : ℝ} (ha : ∀ i, Bias (a i) β) :
    Fair (hop k a) β :=
  translated_fair (central p k) (pipe p q) a (shoots k p) ha

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchRegister -/

/-! Exact coordinate formulas for one triangular move. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {B : ℕ} {p q : Fin B → ℕ} {U X : Type}
    {k : Ringlets q} {a : Tokens p q U} {b j : Fin B} {i : U} {v : Masks p q}

theorem pushes (k : Ringlets q) (a : Tokens p q U) (v : Masks p q) (b : Fin B) (i : U) :
    (v + hop k a b i).1 b = v.1 b + (a b i).1 := by
  simp [hop,Channels.translate,central,pipe]

theorem keeps (k : Ringlets q) (a : Tokens p q U) (v : Masks p q) (i : U) (h : j ≠ b) :
    (v + hop k a b i).1 j = v.1 j := by
  simp [hop,Channels.translate,central,pipe,Pi.single_eq_of_ne h]

theorem same_reg (k : Ringlets q) (a : Tokens p q U) (v : Masks p q) (i : U) (h : j < b) :
    (v + hop k a b i).2 j = v.2 j := by
  simp [hop,Channels.translate,central,pipe,Pi.single_eq_of_ne h.ne,h.not_gt]

theorem own_reg (k : Ringlets q) (a : Tokens p q U) (v : Masks p q) (b : Fin B) (i : U) :
    (v + hop k a b i).2 b = v.2 b + k b := by
  simp [hop,Channels.translate,central,pipe]

theorem late_reg (k : Ringlets q) (a : Tokens p q U) (v : Masks p q) (i : U) (h : b < j) :
    (v + hop k a b i).2 j = v.2 j + (a b i).2 j := by
  simp [hop,Channels.translate,central,pipe,Pi.single_eq_of_ne h.ne',h]

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchPenalty -/

/-! The preceding-band compensators in a phase are exactly fixed on a step at that band or any later band. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {B : ℕ} {p q : Fin B → ℕ} {U X : Type}
    {k : Ringlets q} {a : Tokens p q U} {b j : Fin B} {i : U} {v : Masks p q}

abbrev Charges (X : Type) (p : Fin B → ℕ) := ∀ b, Fin B → X → ZMod (p b) → ℝ

def penalty (h : Charges X p) (x : X) (y : Ringlets p) (j : Fin B) : ℝ :=
  ∑ b ∈ Iio j, h b j x (y b)

def phase (h : Charges X p) (x : X) (v : Masks p q) (j : Fin B) : Torus :=
  turn (v.2 j) - ((penalty h x v.1 j):Torus)

theorem penalty_same (h : Charges X p) (x : X) (v : Masks p q)
    (k : Ringlets q) (a : Tokens p q U) (i : U) (hj : j ≤ b) :
    penalty h x (v + hop k a b i).1 j = penalty h x v.1 j := by
  apply sum_congr rfl
  intro l hl
  rw [keeps k a v i ((mem_Iio.mp hl).trans_le hj).ne]

theorem penalty_add (h : Charges X p) (x : X) (v : Masks p q)
    (k : Ringlets q) (a : Tokens p q U) (i : U) (hj : b < j) :
    penalty h x (v + hop k a b i).1 j - penalty h x v.1 j =
      h b j x (v.1 b + (a b i).1) - h b j x (v.1 b) := by
  rw [penalty,penalty,← sum_sub_distrib,sum_eq_single_of_mem b (mem_Iio.mpr hj),pushes]
  intro l _ hl
  rw [keeps k a v i hl,sub_self]

theorem earlier (h : Charges X p) (x : X) (v : Masks p q)
    (k : Ringlets q) (a : Tokens p q U) (i : U) (hj : j < b) :
    phase h x (v + hop k a b i) j = phase h x v j := by
  rw [phase,phase,penalty_same h x v k a i hj.le,same_reg k a v i hj]

theorem own [∀ l, NeZero (q l)] (h : Charges X p) (x : X) (v : Masks p q)
    (k : Ringlets q) (a : Tokens p q U) (b : Fin B) (i : U) (m : ℕ) :
    dist (rot (phase h x (v + hop k a b i) b)) (twist m 1 * rot (phase h x v b)) =
      dist (rot (turn (k b))) (twist m 1) := by
  have he : phase h x (v + hop k a b i) b = turn (k b) + phase h x v b := by
    rw [phase,phase,penalty_same h x v k a i le_rfl,own_reg,turn_add]
    abel
  rw [he,rot_add,spin_right]

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchError -/

/-! Exact accounting for a later phase register and the total horizontal cost of all preceding potentials. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {B : ℕ} {p q : Fin B → ℕ} {U X : Type}
    {k : Ringlets q} {a : Tokens p q U} {b j : Fin B} {i : U} {v : Masks p q}

theorem delta_dist {α β : Torus} {z : ℝ} (hz : α-β = (z:Torus)) :
    dist (rot α) (rot β) ≤ 2*π*|z| := by
  have he : α = (z:Torus)+β := sub_eq_iff_eq_add.mp hz
  rw [he,rot_add]
  have hh := spin_right (rot (z:Torus)) 1 (rot β)
  rw [one_mul] at hh
  rw [hh,← rot_zero,spin_dist]
  simpa using chord z 0

theorem later [∀ l, NeZero (q l)] (h : Charges X p) (x : X) (v : Masks p q)
    (k : Ringlets q) (a : Tokens p q U) (i : U) (hj : b < j) {ε : ℝ}
    (hh : |h b j x (v.1 b+(a b i).1) - h b j x (v.1 b) - amount ((a b i).2 j)| ≤ ε) :
    dist (rot (phase h x (v + hop k a b i) j)) (rot (phase h x v j)) ≤ 2*π*ε := by
  let z := amount ((a b i).2 j) - (h b j x (v.1 b+(a b i).1) - h b j x (v.1 b))
  have hz : |z| ≤ ε := by unfold z; rwa [abs_sub_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2*π))
  apply delta_dist
  rw [phase,phase,late_reg k a v i hj,turn_add]
  unfold z
  rw [← penalty_add h x v k a i hj,AddCircle.coe_sub,amount_turn,AddCircle.coe_sub]
  abel

theorem across (h : Charges X p) (x x' : X) (v : Masks p q) (j : Fin B) {ε : ℝ}
    (he : 0 ≤ ε) (hh : ∀ b, |h b j x' (v.1 b) - h b j x (v.1 b)| ≤ ε) :
    dist (rot (phase h x' v j)) (rot (phase h x v j)) ≤ 2*π*(B*ε) := by
  have hg : |penalty h x v.1 j - penalty h x' v.1 j| ≤ B*ε := by
    rw [abs_sub_comm,penalty,penalty,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum (s:=Iio j) (fun i _ => hh i)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by
      exact_mod_cast (card_le_univ (Iio j)).trans (Fintype.card_fin B).le) he
  apply le_trans _ (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2*π))
  apply delta_dist
  rw [phase,phase,AddCircle.coe_sub]
  abel

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchValve -/

/-! The single-band interface obtained from the common grid. The potential charge is chosen after the table has been fixed. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {X Y U : Type} [AddCommGroup Y] {B : ℕ}

structure Valve (X Y : Type) where
  score : X → Y → ℝ
  beam : X → Y → Spin

structure Behaves (G : X → X → Prop) (a : U → Y) (t : ℕ) (ε η ν : ℝ)
    (V : Valve X Y) : Prop where
  range : ∀ x y, V.score x y ∈ Set.Icc (0:ℝ) 6
  wide : ∀ x x', G x x' → ∀ y, |V.score x' y - V.score x y| ≤ ε
  go : ∀ x x', G x x' → ∀ y, 1 < V.score x y → 1 < V.score x' y →
    dist (V.beam x' y) (twist t 1 * V.beam x y) ≤ η
  step : ∀ x y i, |V.score x (y+a i) - V.score x y| ≤ η
  pay : ∀ c : U → ℝ, (∀ i, |c i| ≤ 1) → ∃ h : X → Y → ℝ,
    (∀ x x', G x x' → ∀ y, |h x' y - h x y| ≤ ν) ∧
    ∀ x y i, (V.score x y < 3 ∨ V.score x (y+a i) < 3) →
      |h x (y+a i) - h x y - c i| ≤ ν

variable {m r M d A J t : ℕ} {q : Probes.Axis r m → ℕ} [∀ i, NeZero (q i)]
    {ε η ν : ℝ} [Fintype U] [DecidableEq U]

def valve (D : Reducer (Fin r) t η) (A J : ℕ) (u : Y → Grid q) (a : U → Y) :
    Valve (Grid q) Y where
  score := status A J u a
  beam x y := D.g (field A u x y)

theorem behaves (D : Reducer (Fin r) t η) (hA : 0 < A) (hJ : 0 < J)
    (hj : 1/(J:ℝ) ≤ η) (he : 0 ≤ ε) (ht : ε ≤ D.tol)
    (hsize : (4*m:ℕ)*(3/(M:ℝ))+2*d ≤ ε*A)
    {u : Y → Grid q} {a : U → Y} (hh : Heights D.s d M (4*A) (4*J) u a ν) :
    Behaves (Horiz q D.s d M) a t ε η ν (valve D A J u a) := by
  constructor
  · exact fun _ _ => status_mem
  · exact fun _ _ h => Probes.moved hA hJ he hsize h u a
  · intro x x' h y h₁ h₂
    have hx : 1 < ‖field A u x y‖ := h₁.trans_le (capped hJ)
    have hy : 1 < ‖field A u x' y‖ := h₂.trans_le (capped hJ)
    refine (D.ok 1 _ _ (norm_pos_iff.mp (zero_lt_one.trans hx))
      (norm_pos_iff.mp (zero_lt_one.trans hy)) ?_).le
    intro i
    have hb := (pi_norm_le_iff_of_nonneg he).mp (tilted hA hsize h u y) i
    exact hb.trans (ht.trans (le_mul_of_one_le_right D.pos.le hx.le))
  · exact fun x y i => (vertical_cost A u a x y hJ i).trans hj
  intro c hc
  obtain ⟨h,hh₁,hh₂⟩ := hh c hc
  refine ⟨h,hh₁,fun x y i hv => ?_⟩
  obtain ⟨hf,hg⟩ := both_active (i:=i) (x:=x) (y:=y) (a:=a) (u:=u) hA hJ hv
  exact hh₂ x y i hf hg

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchBank -/

/-! One family of compensators controls all phase registers and all horizontal translations in the channel. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {B : ℕ} {p q : Fin B → ℕ} {U X : Type}
    {k : Ringlets q} {a : Tokens p q U} {b j : Fin B} {i : U} {v : Masks p q}

abbrev Bank (X : Type) (p : Fin B → ℕ) := ∀ b, Valve X (ZMod (p b))

variable {G : X → X → Prop} {C : Bank X p} {t : ℕ} {ε η ν : ℝ}
def Ready (G : X → X → Prop) (a : Tokens p q U) (t : ℕ) (ε η ν : ℝ) (C : Bank X p) :=
  ∀ b, Behaves G (fun i => (a b i).1) t ε η ν (C b)

def line (C : Bank X p) (h : Charges X p) (x : X) (v : Masks p q) : Line B :=
  fun b => ⟨(C b).score x (v.1 b),phase h x v b,(C b).beam x (v.1 b)⟩

structure Pays (G : X → X → Prop) (a : Tokens p q U) (C : Bank X p)
    (ν : ℝ) (h : Charges X p) : Prop where
  wide : ∀ b j x x', G x x' → ∀ y, |h b j x' y - h b j x y| ≤ ν
  move : ∀ b j x y i,
    ((C b).score x y < 3 ∨ (C b).score x (y+(a b i).1) < 3) →
    |h b j x (y+(a b i).1) - h b j x y - amount ((a b i).2 j)| ≤ ν

theorem Ready.fees [∀ j, NeZero (q j)] (hr : Ready G a t ε η ν C) :
    ∃ h, Pays G a C ν h := by
  choose h hh he using fun b j => (hr b).pay (fun i => amount ((a b i).2 j))
    (fun _ => amount_unit _)
  exact ⟨h,hh,he⟩

variable {h : Charges X p}

theorem Ready.slides (hr : Ready G a t ε η ν C) (hp : Pays G a C ν h)
    (hn : 0 ≤ ν) (hη : 2*π*(B*ν) ≤ η) {x x' : X} (he : G x x') (v : Masks p q) :
    Slide t ε η (line C h x v) (line C h x' v) :=
  ⟨fun j => (hr j).wide x x' he (v.1 j),
   fun j => (across h x x' v j hn (fun b => hp.wide b j x x' he _)).trans hη,
   fun j => (hr j).go x x' he _⟩

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchPush -/

/-! All vertical conclusions at once, including a phase estimate whenever either endpoint can open the later gate. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {B : ℕ} {p q : Fin B → ℕ} {U X : Type}
    {k : Ringlets q} {a : Tokens p q U} {b j : Fin B} {i : U} {v : Masks p q}

variable {G : X → X → Prop} {C : Bank X p} {t : ℕ} {ε η ν : ℝ}
    {h : Charges X p} [∀ j, NeZero (q j)]

theorem Ready.push (hr : Ready G a t ε η ν C) (hp : Pays G a C ν h)
    (he : 0 ≤ η) (hν : 2*π*ν ≤ η) {w : Fin B → ℕ}
    (hk : ∀ b, dist (rot (turn (k b))) (twist (w b) 1) ≤ η)
    (x : X) (v : Masks p q) (b : Fin B) (i : U) :
    Push b (w b) η (line C h x v) (line C h x (v + hop k a b i)) := by
  constructor
  · intro j
    by_cases hj : j = b
    · subst j
      simp only [scores,line,pushes]
      exact (hr b).step x _ i
    simp only [scores,line,keeps _ _ _ i hj,sub_self,abs_zero,he]
  · intro j hj
    simp [scores,line,keeps _ _ _ i hj]
  · exact fun _ hj => earlier h x v k a i hj
  · change dist (rot (phase h x _ b)) (twist (w b) 1 * rot (phase h x v b)) ≤ η
    rw [own]
    exact hk b
  intro j hj hv
  simp only [scores,line,pushes] at hv
  exact (later h x v k a i hj (hp.move b j x (v.1 b) i hv)).trans hν

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchCount -/

/-! A pointwise counting inequality pulls back along a projection with a right translation lift, without any independence assumptions. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {X Y : Type} [Fintype X] [Fintype Y] {N : ℕ}

def Saving (N : ℕ) (P : X → Prop) :=
  ∀ C : Finset X, (∀ x ∈ C, P x) → C.card*N ≤ Fintype.card X

theorem Saving.pull [AddCommGroup X] [AddCommGroup Y] {P : Y → Prop}
    (h : Saving N P) (f : X → Y) (s : Y → X) (hs : ∀ x y, f (x+s y) = f x + y) :
    Saving N (fun x => P (f x)) := by
  intro C hc
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
  rw [mul_pow]
  apply shift_bound C s
  intro x D hd
  have hh := h (D.map (Equiv.addLeft (f x)).toEmbedding) (by
    intro y hy
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    change P (f x + b)
    rw [← hs]
    exact hc _ (hd b hb))
  rw [card_map] at hh
  rw [← mul_pow]
  exact Nat.pow_le_pow_left hh _

theorem Saving.project {B : ℕ} {p : Fin B → ℕ} [∀ j, NeZero (p j)]
    {b : Fin B} {P : ZMod (p b) → Prop} (h : Saving N P) :
    Saving N (fun x : Ringlets p => P (x b)) :=
  h.pull (fun x : Ringlets p => x b) (fun v => Pi.single b v) (fun _ _ => by simp)

theorem Saving.fst [AddCommGroup X] [AddCommGroup Y] {P : X → Prop}
    (h : Saving N P) : Saving N (fun x : X × Y => P x.1) :=
  h.pull Prod.fst (fun x => (x,0)) (fun _ _ => rfl)

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchChannel -/

/-! An assembled channel: spectral, pointwise, and dynamical conclusions for the same data. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {X Y U : Type} {B N t : ℕ}
    {G : X → X → Prop} {β ε η ν : ℝ}
    {p q : Fin B → ℕ} {w : Fin B → ℕ}

structure Channel (G : X → X → Prop) (Y U : Type) [AddCommGroup Y] [Fintype Y]
    [Fintype X] [Fintype U] (w : Fin B → ℕ) (β : ℝ) (N t : ℕ) (ε η : ℝ) where
  step : Fin B → U → Y
  line : X → Y → Line B
  range : ∀ x y b, scores (line x y) b ∈ Set.Icc (0:ℝ) 6
  fair : Channels.Fair step β
  sparse : ∀ j x, Saving N (fun y => scores (line x y) j < 4)
  sparse' : ∀ j y, Saving N (fun x => scores (line x y) j < 4)
  slide : ∀ x x', G x x' → ∀ y, Slide t ε η (line x y) (line x' y)
  push : ∀ x y b i, Push b (w b) η (line x y) (line x (y+step b i))

variable [Fintype X] [Fintype U] [Nonempty U]
    [∀ j, NeZero (p j)] [∀ j, NeZero (q j)]

theorem pack {C : Bank X p} {a : Tokens p q U}
    (hr : Ready G a t ε η ν C)
    (hs : ∀ b x, Saving N (fun y => (C b).score x y < 4))
    (hs' : ∀ b y, Saving N (fun x => (C b).score x y < 4))
    (hb : ∀ i, Channels.Bias (a i) β)
    (hn : 0 ≤ ν) (he : 0 ≤ η) (hν : 2*π*ν ≤ η) (hB : 2*π*(B*ν) ≤ η)
    (k : Ringlets q) (hk : ∀ b, dist (rot (turn (k b))) (twist (w b) 1) ≤ η) :
    Nonempty (Channel G (Masks p q) U w β N t ε η) := by
  obtain ⟨h,hh⟩ := hr.fees
  exact ⟨⟨hop k a,line C h,fun x y b => (hr b).range x (y.1 b),hop_fair k hb,
    fun b x => (hs b x).project.fst,fun b y => hs' b (y.1 b),
    fun _ _ hg => hr.slides hh hn hB hg,hr.push hh he hν hk⟩⟩

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchScale -/

/-! All common scales are displayed to check the order of dependence. The row count involves neither the grid precision nor the high-map tolerance. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

structure Scale (K d t N J H r m A k T : ℕ) (ε η ν : ℝ)
    (D : Reducer (Fin r) t η) (l : Probes.Axis r m → ℕ) : Prop where
  base : 6 ≤ N
  pos : 0 < k
  grid : Fintype.card (Probes.Axis r m) = k
  cap : k ≤ N^2
  width : 0 < A
  taper : 0 < J
  toll : 0 < H
  index : 0 < T
  samples : T * (64*((H+4*J)*k)) ≤ N^2
  count : r = rows d (4*J) H
  size : (4*(4*A+1)+1)^2*N ≤ m / 2 + 1
  walk : H*k ≤ N^2
  lower : ∀ i, (N^5)^2 < l i
  upper : ∀ i, l i ≤ N^30
  pi : Real.pi ≤ (N^5:ℕ)
  cost : 2*((4*J:ℕ):ℝ)+2 ≤ ν*H
  pay : 0 < ν
  phase : 1/(J:ℝ) ≤ η
  eps : 0 < ε
  tol : ε ≤ D.tol
  horizontal : (4*m:ℕ)*(3/((N^5:ℕ):ℝ))+2*d ≤ ε*A
  threshold : 2 ≤ K
  budget : 3*K ≤ d
  enough : d < k
  separated : 3/((N^5:ℕ):ℝ) < ‖1 - ch 1 (root D.s)‖

variable {K d t N J H r m A k T : ℕ} {ε η ν : ℝ}
    {D : Reducer (Fin r) t η} {l : Probes.Axis r m → ℕ}
    (S : Scale K d t N J H r m A k T ε η ν D l)

include S
theorem Scale.high : High (Horiz l D.s d (N^5)) K :=
  Probes.high S.threshold S.budget (S.enough.trans_eq S.grid.symm)
    S.lower S.pi S.separated

theorem Scale.no_loops (x : Grid l) : ¬ Horiz l D.s d (N^5) x x :=
  loopless (S.enough.trans_eq S.grid.symm) S.separated x

theorem Scale.long : 0 < (H+4*J)*k :=
  Nat.mul_pos (Nat.add_pos_left S.toll _) S.pos

theorem Scale.samples_pos : 0 < N^6 := by
  have hb := S.base
  positivity

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchDraw -/

/-! Choose one band with any fixed later phase space whose size has been budgeted. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {K d t N J H r m A k T : ℕ} {ε η ν : ℝ}
    {D : Reducer (Fin r) t η} {l : Probes.Axis r m → ℕ}
    (S : Scale K d t N J H r m A k T ε η ν D l)

variable [∀ i, NeZero (l i)] {β : ℝ}
include S

theorem Scale.draw {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G] [Fintype G]
    (hp : N^(20*((H+4*J)*k)) < p) (hp' : p ≤ N^(60*((H+4*J)*k)))
    (hg : Fintype.card G ≤ N) (hb : 1/(T:ℝ) ≤ β) :
    ∃ (a : Channels.Samples (Fin (N^6)) p G) (V : Valve (Grid l) (ZMod p)),
      Behaves (Horiz l D.s d (N^5)) (Channels.fst a) t ε η ν V ∧
      (∀ x, Saving N (fun y => V.score x y < 4)) ∧
      (∀ y, Saving N (fun x => V.score x y < 4)) ∧
      Channels.Bias a β := by
  obtain ⟨a,hf,hβ⟩ := Channels.generators S.base S.long hp hp' hg S.index S.samples
  have hy : Fintype.card (ZMod p) = p := ZMod.card p
  obtain ⟨u,hu,he⟩ := choose_array (s:=D.s) S.base S.grid S.cap S.pos S.count
    S.toll S.size S.walk S.lower S.upper S.pi (hp.le.trans hy.ge) (hy.le.trans hp') hf S.pay S.cost
  have hs := Probes.sparse (a:=Channels.fst a) S.base S.width S.taper hu
  exact ⟨a,valve D A J u (Channels.fst a),behaves D S.width S.taper S.phase
    S.eps.le S.tol S.horizontal he,hs.1,hs.2,fun ψ hψ => (hβ ψ hψ).trans hb⟩

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchEligible -/

/-! The only cross-channel requirements are the common scales, an upper bound on the small registers, and the chosen spectral accuracy. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {K d t N J H r m A k T : ℕ} {ε η ν : ℝ}
    {D : Reducer (Fin r) t η} {l : Probes.Axis r m → ℕ}
    (S : Scale K d t N J H r m A k T ε η ν D l)

variable {B : ℕ} {p q : Fin B → ℕ} {w : Fin B → ℕ} {β : ℝ}

structure Eligible (N J H k T : ℕ) (η ν β : ℝ) (p q : Fin B → ℕ)
    [∀ j, NeZero (q j)] : Prop where
  fresh : ∀ j, N^(20*((H+4*J)*k)) < p j ∧ p j ≤ N^(60*((H+4*J)*k))
  small : Fintype.card (Ringlets q) ≤ N
  bound : 1/(T:ℝ) ≤ β
  pi : π ≤ J
  roots : ∀ i, J^2 < q i
  pay : 2*π*ν ≤ η
  total : 2*π*(B*ν) ≤ η

variable [∀ i, NeZero (l i)] [∀ j, Fact (p j).Prime] [∀ j, NeZero (q j)]

include S in
theorem Scale.channel (E : Eligible N J H k T η ν β p q) (w : Fin B → ℕ) :
    Nonempty (Channel (Horiz l D.s d (N^5)) (Masks p q) (Fin (N^6)) w β N t ε η) := by
  have : Nonempty (Fin (N^6)) := ⟨⟨0,S.samples_pos⟩⟩
  choose a V hr hs hs' hb using fun b =>
    S.draw (E.fresh b).1 (E.fresh b).2 E.small E.bound
  have h : Ready (Horiz l D.s d (N^5)) (p:=p) (q:=q) a t ε η ν V := hr
  refine pack h hs hs' hb S.pay.le ((by positivity : (0:ℝ) ≤ 1/(J:ℝ)).trans S.phase)
    E.pay E.total (fun b => (tuning (q b) (w b) 1 : ZMod (q b))) ?_
  exact fun b => (dial (E.roots b) E.pi (w b)).trans S.phase

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchScalars -/

/-! Common denominators, an arbitrary family of spectral bounds, and a fee budget chosen before the high-dimensional map. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {I : Type} [Fintype I]
theorem denominator (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ J : ℕ, B < J ∧ 6 ≤ J ∧ π ≤ J ∧ 1/(J:ℝ) ≤ δ := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (max (max (B:ℝ) 6) (max π (1/δ)))
  rw [max_lt_iff,max_lt_iff,max_lt_iff] at hJ
  have hb : B < J := by exact_mod_cast hJ.1.1
  have : 0 < J := by omega
  exact ⟨J,hb,by exact_mod_cast hJ.1.2.le,hJ.2.1.le,
    (div_le_iff₀ (by positivity : (0:ℝ) < J)).mpr (by
      rw [mul_comm]; exact ((div_lt_iff₀ hδ).mp hJ.2.2).le)⟩

theorem accuracy [Nonempty I] (β : I → ℝ) (h : ∀ i, 0 < β i) :
    ∃ T : ℕ, 0 < T ∧ ∀ i, 1/(T:ℝ) ≤ β i := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ β univ_nonempty
  obtain ⟨T,hT,_,_,ht⟩ := denominator 0 (h i)
  exact ⟨T,hT,fun j => ht.trans (hi j (mem_univ _))⟩

theorem allot (B : I → ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ ν : ℝ, 0 < ν ∧ 2*π*ν ≤ η ∧ ∀ i, 2*π*(B i*ν) ≤ η := by
  let M := ∑ i, B i
  let ν := η / (2*π*((M:ℝ)+1))
  have hv : 0 < ν := by unfold ν; positivity
  have he : 2*π*(((M:ℝ)+1)*ν) = η := by
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity : 2*π*((M:ℝ)+1) ≠ 0)]
  refine ⟨ν,hv,?_,?_⟩
  · apply le_trans _ he.le
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hv.le (by simp)) (by positivity)
  intro i
  have hm : B i ≤ M := single_le_sum (f:=B) (fun _ _ => Nat.zero_le _) (mem_univ i)
  apply le_trans _ he.le
  have hu : (B i:ℝ) ≤ M := by exact_mod_cast hm
  gcongr
  linarith

theorem factor {η : ℝ} (h : 0 < η) (z : ℝ) :
    ∃ A : ℕ, 0 < A ∧ z ≤ η*A := by
  obtain ⟨A,hA⟩ := exists_nat_gt (max 0 (z/η))
  rw [max_lt_iff] at hA
  exact ⟨A,by exact_mod_cast hA.1,by rw [mul_comm]; exact ((div_lt_iff₀ h).mp hA.2).le⟩

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchFine -/

/-! Linear growth of the number of grid coordinates leaves ample room for the sample and accuracy bounds. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {K d t J H r T : ℕ} {ε η ν : ℝ} (D : Reducer (Fin r) t η)

theorem separated (D : Reducer (Fin r) t η) :
    0 < ‖1-ch 1 (root D.s)‖ := by
  apply norm_pos_iff.mpr
  apply sub_ne_zero.mpr
  exact (ch_one_ne (by simpa using root_nonzero (n:=1) (q:=D.s) (by decide) D.order)).symm

theorem fine {m N : ℕ} (hN : 6 ≤ N) (hm : 4*m ≤ N^2) :
    (4*m:ℕ)*(3/((N^5:ℕ):ℝ)) ≤ 1 := by
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  have he : 4*m*3 ≤ N^5 := (Nat.mul_le_mul hm (show 3 ≤ N^3 by
    exact le_trans (by omega) (Channels.base_power hN 3 (by decide)))).trans
    (le_of_eq (pow_add N 2 3).symm)
  exact_mod_cast he

theorem above (U : ℕ) :
    ∃ N : ℕ, U < N ∧ 6 ≤ N ∧ π ≤ (N^5:ℕ) ∧
      3/((N^5:ℕ):ℝ) < ‖1-ch 1 (root D.s)‖ := by
  have hp := separated D
  obtain ⟨N,hb,hN,hπ,ht⟩ := denominator U (show 0 < ‖1-ch 1 (root D.s)‖/6 by positivity)
  have h5 : (N:ℝ) ≤ (N^5:ℕ) := by exact_mod_cast Channels.base_power hN 5 (by decide)
  refine ⟨N,hb,hN,hπ.trans h5,?_⟩
  apply lt_of_le_of_lt (div_le_div_of_nonneg_left (by norm_num) (by positivity) h5)
  rw [show (3:ℝ)/(N:ℝ) = 3*(1/(N:ℝ)) by ring]
  linarith

theorem count_grid {H J T c d N : ℕ} (hc : 0 < c) (hd : d < N)
    (hb : (1+H+T*(64*(H+4*J)))*c ≤ N) :
    d < c*N ∧ c*N ≤ N^2 ∧ H*(c*N) ≤ N^2 ∧ T*(64*((H+4*J)*(c*N))) ≤ N^2 := by
  have he := Nat.mul_le_mul_right N hb
  refine ⟨hd.trans_le (Nat.le_mul_of_pos_left _ hc),?_⟩
  rw [sq]
  simp only [add_mul,one_mul,mul_assoc] at he ⊢
  omega

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchWide -/

/-! After choosing the high-dimensional reducer one can meet every grid constraint beyond any prescribed lower bound. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {K d t J H r T : ℕ} {ε η ν : ℝ} (D : Reducer (Fin r) t η)

theorem wide_grid (hK : 2 ≤ K) (hd : 3*K ≤ d) (hr : r = rows d (4*J) H)
    (hJ : 0 < J) (hH : 0 < H) (hT : 0 < T) (hn : 0 < ν)
    (hc : 2*((4*J:ℕ):ℝ)+2 ≤ ν*H) (hj : 1/(J:ℝ) ≤ η)
    (he : 0 < ε) (ht : ε ≤ D.tol) (U : ℕ) :
    ∃ (N m A k : ℕ) (l : Probes.Axis r m → ℕ),
      U < N ∧ Function.Injective l ∧ (∀ i, (l i).Prime) ∧
      Scale K d t N J H r m A k T ε η ν D l := by
  obtain ⟨A,hA,ha⟩ := factor he (1+2*d)
  let v := 2*(4*(4*A+1)+1)^2
  let c := r*(4*v)
  have hr' : 0 < r := by rw [hr,rows]; positivity
  have hc' : 0 < c := by unfold c v; positivity
  obtain ⟨N,hb,hN,hπ,hs⟩ := above D (U+d+(1+H+T*(64*(H+4*J)))*c)
  obtain ⟨hu,hk,hl,hy⟩ := count_grid (H:=H) (J:=J) (T:=T) hc'
    (show d < N by omega) (by omega)
  let m := v*N
  have hsize : Fintype.card (Probes.Axis r m) = c*N := by
    simp only [Probes.Axis,Point,Fintype.card_prod,Fintype.card_fin,m,c,mul_assoc]
  have hcf : 4*m ≤ N^2 := by
    apply le_trans (Nat.le_mul_of_pos_left _ hr')
    simpa only [m,c,mul_assoc] using hk
  have hm := Channels.base_power hN 5 (by decide)
  obtain ⟨l,hi,hq⟩ := fresh_primes (hN.trans hm)
    (hsize.le.trans (hk.trans (Nat.pow_le_pow_left hm 2)))
  refine ⟨N,m,A,c*N,l,by omega,hi,fun i => (hq i).1,hN,by omega,hsize,hk,hA,hJ,hH,hT,
    hy,hr,?_,hl,fun i => (hq i).2.1,?_,hπ,hc,hn,hj,he,ht,?_,hK,hd,hu,hs⟩
  · change _ ≤ (2*(4*(4*A+1)+1)^2*N)/2+1
    rw [mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
    omega
  · exact fun i => by simpa only [← pow_mul] using (hq i).2.2
  exact (add_le_add_left (fine hN hcf) _).trans ha

end Katznelson.Switches
end
end

/-! ## Katznelson.DialPi -/

/-! One cyclic generator for a finite family of coprime cyclic registers, with natural representatives available for integer routing. -/
section
noncomputable section
namespace Katznelson.Dials
open Finset

variable {G : Type} [AddCommGroup G] [Fintype G]

theorem natural (g x : G) (h : x ∈ AddSubgroup.zmultiples g) :
    ∃ n : ℕ, n < Nat.card G ∧ n • g = x := by
  obtain ⟨z,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  have hn := Nat.card_pos (α:=G)
  have hp : 0 < (Nat.card G:ℤ) := by positivity
  have h₁ := Int.emod_nonneg z hp.ne'
  have h₂ := Int.emod_lt_of_pos z hp
  exact ⟨(z%(Nat.card G:ℤ)).toNat,by omega,by
    rw [← natCast_zsmul,Int.toNat_of_nonneg h₁,mod_natCard_zsmul]⟩

theorem cyclic_pi {I : Type} [Fintype I] {Y : I → Type}
    [∀ i, AddCommGroup (Y i)] [∀ i, Fintype (Y i)]
    (hy : ∀ i, IsAddCyclic (Y i))
    (hp : ∀ i j, i ≠ j → Nat.Coprime (Nat.card (Y i)) (Nat.card (Y j))) :
    IsAddCyclic (∀ i, Y i) := by
  classical
  choose g hg using fun i => IsAddCyclic.exists_generator (α:=Y i)
  refine ⟨g,fun x => ?_⟩
  choose n hn using fun i => natural (g i) (x i) (hg i _)
  obtain ⟨k,hk⟩ := Nat.chineseRemainderOfFinset n (fun i => Nat.card (Y i)) univ
    (fun i _ => Nat.card_pos.ne') (fun i _ j _ h => hp i j h)
  refine ⟨k,funext fun i => ?_⟩
  have he : k % Nat.card (Y i) = n i % Nat.card (Y i) := hk i (mem_univ _)
  change (k:ℤ) • g i = x i
  rw [natCast_zsmul,← mod_natCard_nsmul,he,mod_natCard_nsmul]
  exact (hn i).2

theorem prime_cycles {I : Type} [Fintype I] {p : I → ℕ} [∀ i, NeZero (p i)]
    (h : Function.Injective p) (hp : ∀ i, (p i).Prime) :
    IsAddCyclic (∀ i, ZMod (p i)) := by
  apply cyclic_pi (fun _ => inferInstance)
  intro i j he
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,ZMod.card,ZMod.card]
  exact (Nat.coprime_primes (hp i) (hp j)).mpr (h.ne he)

end Katznelson.Dials
end
end

/-! ## Katznelson.DialStrip -/

/-! Pairwise disjoint strips of large primes give cyclic registers, disjoint orders, and coprimality against every positive integer up to a prescribed cutoff. -/
section
noncomputable section
namespace Katznelson.Dials
open Finset

variable {I J : Type} {U : ℕ} {p : I → ℕ} {q : J → ℕ}

structure Strip (p : I → ℕ) (U : ℕ) : Prop where
  prime : ∀ i, (p i).Prime
  inj : Function.Injective p
  above : ∀ i, U < p i

def Fresh (G : Type) (U : ℕ) := ∀ n : ℕ, 0 < n → n ≤ U → (Nat.card G).Coprime n

theorem Strip.along (hp : Strip p U) (e : J → I) (hi : Function.Injective e) :
    Strip (fun j => p (e j)) U :=
  ⟨fun _ => hp.prime _,hp.inj.comp hi,fun _ => hp.above _⟩

variable [Fintype I] [Fintype J] [∀ i, NeZero (p i)] [∀ j, NeZero (q j)]

theorem register (p : I → ℕ) [∀ i, NeZero (p i)] :
    Nat.card (∀ i, ZMod (p i)) = ∏ i, p i := by
  simp only [Nat.card_pi,Nat.card_eq_fintype_card,ZMod.card]

theorem Strip.fresh (hp : Strip p U) : Fresh (∀ i, ZMod (p i)) U := by
  intro n hn h
  rw [register]
  exact Nat.Coprime.prod_left fun i _ => (hp.prime i).coprime_iff_not_dvd.mpr
    (fun he => (hp.above i).not_ge ((Nat.le_of_dvd hn he).trans h))

theorem Strip.separate (hp : Strip p U) (hq : Strip q U) (h : ∀ i j, p i ≠ q j) :
    Nat.Coprime (Nat.card (∀ i, ZMod (p i))) (Nat.card (∀ j, ZMod (q j))) := by
  rw [register,register]
  exact Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_right fun j _ =>
    (Nat.coprime_primes (hp.prime i) (hq.prime j)).mpr (h i j)

theorem Strip.cyclic (hp : Strip p U) : IsAddCyclic (∀ i, ZMod (p i)) :=
  prime_cycles hp.inj hp.prime

theorem Fresh.prod {G H : Type} (h : Fresh G U) (g : Fresh H U) : Fresh (G × H) U := by
  intro n hn h'
  rw [Nat.card_prod]
  exact (h n hn h').mul_left (g n hn h')

theorem Fresh.pi {G : I → Type} (h : ∀ i, Fresh (G i) U) : Fresh (∀ i, G i) U := by
  intro n hn h'
  rw [Nat.card_pi]
  exact Nat.Coprime.prod_left fun i _ => h i n hn h'

end Katznelson.Dials
end
end

/-! ## Katznelson.DialLayout -/

/-! Restrictions to one channel and coprimality between distinct channel products. -/
section
noncomputable section
namespace Katznelson.Dials
open Finset

open Switches
variable {I A : Type} {B : I → ℕ} {p q : Cell B → ℕ} {l : A → ℕ} {U : ℕ}

abbrev slots (p : Cell B → ℕ) (i : I) := fun b : Fin (B i) => p ⟨i,b⟩

abbrev SetOfMasks (p q : Cell B → ℕ) (i : I) := Masks (slots p i) (slots q i)

structure Separate (l : A → ℕ) (p q : Cell B → ℕ) (U : ℕ) : Prop where
  left : Strip l U
  big : Strip p U
  small : Strip q U
  lo : ∀ i j, q i < l j
  hi : ∀ i j, l i < p j
  gap : ∀ i j, q i < p j

theorem Strip.slots (h : Strip p U) (i : I) : Strip (Dials.slots p i) U :=
  h.along (fun b => ⟨i,b⟩) (fun _ _ he => by cases he; rfl)

variable [∀ i, NeZero (p i)] [∀ i, NeZero (q i)] (h : Separate l p q U)
include h

theorem Separate.split (i j : I) :
    Nat.Coprime (Nat.card (Ringlets (slots p i))) (Nat.card (Ringlets (slots q j))) :=
  (h.big.slots i).separate (h.small.slots j) (fun _ _ => (h.gap _ _).ne')

theorem Separate.mask (i : I) : IsAddCyclic (SetOfMasks p q i) :=
  AddGroup.isAddCyclic_prod_iff.mpr
    ⟨(h.big.slots i).cyclic,(h.small.slots i).cyclic,h.split i i⟩

theorem Separate.fresh (i : I) : Fresh (SetOfMasks p q i) U :=
  (h.big.slots i).fresh.prod (h.small.slots i).fresh

theorem Separate.different (i j : I) (hij : i ≠ j) :
    (Nat.card (SetOfMasks p q i)).Coprime (Nat.card (SetOfMasks p q j)) := by
  have hd (a : Fin (B i)) (b : Fin (B j)) : (⟨i,a⟩ : Cell B) ≠ ⟨j,b⟩ :=
    fun he => hij (congrArg Sigma.fst he)
  unfold SetOfMasks Masks
  rw [Nat.card_prod,Nat.card_prod]
  exact ((h.big.slots i).separate (h.big.slots j) (fun a b => h.big.inj.ne (hd a b))
    |>.mul_right (h.split i j)).mul_left
    ((h.split j i).symm.mul_right ((h.small.slots i).separate (h.small.slots j)
      (fun a b => h.small.inj.ne (hd a b))))

end Katznelson.Dials
end
end

/-! ## Katznelson.DialTotal -/

/-! The entire local address space has a cyclic generator and its order avoids all forbidden factors. -/
section
noncomputable section
namespace Katznelson.Dials
open Finset

open Switches
variable {I A : Type} {B : I → ℕ} {p q : Cell B → ℕ} {l : A → ℕ} {U : ℕ}
    [Fintype I] [Fintype A] [∀ i, NeZero (p i)] [∀ i, NeZero (q i)] [∀ a, NeZero (l a)]
    (h : Separate l p q U)

include h

theorem Separate.all :
    IsAddCyclic ((∀ a, ZMod (l a)) × (∀ i, SetOfMasks p q i)) ∧
    Fresh ((∀ a, ZMod (l a)) × (∀ i, SetOfMasks p q i)) U := by
  refine ⟨AddGroup.isAddCyclic_prod_iff.mpr ⟨h.left.cyclic,
    cyclic_pi h.mask h.different,?_⟩,h.left.fresh.prod (Fresh.pi h.fresh)⟩
  rw [Nat.card_pi (β:=SetOfMasks p q)]
  apply Nat.Coprime.prod_right
  intro i _
  unfold SetOfMasks Masks
  rw [Nat.card_prod]
  exact (h.left.separate (h.big.slots i) (fun _ _ => (h.hi _ _).ne)).mul_right
    (h.left.separate (h.small.slots i) (fun _ _ => (h.lo _ _).ne'))

end Katznelson.Dials
end
end

/-! ## Katznelson.SwitchKit -/

/-! The finite data of a rank, depending only on a requested cutoff, precision, channel specifications and the current chromatic target. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {I : Type} [Fintype I] {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U : ℕ} {δ : ℝ}

structure Kit (B : I → ℕ) (w : ∀ i, Fin (B i) → ℕ) (β : I → ℝ) (K U : ℕ) (δ : ℝ) where
  X : Type
  Y : I → Type
  T : Type
  [gx : AddCommGroup X]
  [fx : Fintype X]
  [gy : ∀ i, AddCommGroup (Y i)]
  [fy : ∀ i, Fintype (Y i)]
  [ft : Fintype T]
  [nt : Nonempty T]
  cycle : IsAddCyclic (X × (∀ i, Y i))
  fresh : Dials.Fresh (X × (∀ i, Y i)) U
  mask : ∀ i, IsAddCyclic (Y i)
  coprime : ∀ i j, i ≠ j → (Nat.card (Y i)).Coprime (Nat.card (Y j))
  G : X → X → Prop
  graph : High G K
  loopless : ∀ x, ¬G x x
  cayley : ∀ x y z, G x y → G (z+x) (z+y)
  N : ℕ
  lower : U < N
  E : Blender (Cell B) 2 (δ/2)
  ε : ℝ
  η : ℝ
  pos : 0 < ε
  le : ε ≤ η
  half : ε ≤ 1/2
  gain : 2*ε ≤ E.tol
  paid : η ≤ E.tol
  precision : max (π/2 * η) η < δ
  data : ∀ i, Channel G (Y i) T (w i) (β i) N E.s ε η

attribute [instance] Kit.gx Kit.fx Kit.gy Kit.fy Kit.ft Kit.nt

namespace Kit
variable (C : Kit B w β K U δ)
abbrev MasksAt := ∀ i, C.Y i
def board (x : C.X) (y : C.MasksAt) : Board B := fun i => (C.data i).line x (y i)
def P (x : C.X) (y : C.MasksAt) := head C.E (C.board x y)
def bad (x : C.X) (y : C.MasksAt) := light (C.board x y)
end Kit

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchSetup -/

/-! The setup phase: the horizontal tolerance may depend on the high map but neither the row count nor the earlier phase and toll scales does. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {I : Type} [Fintype I] {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U : ℕ} {δ : ℝ}

theorem set_phase {δ θ : ℝ} (hd : 0 < δ) (ht : 0 < θ) :
    ∃ η, 0 < η ∧ η ≤ θ ∧ max (π/2*η) η < δ := by
  let η := min θ (δ/(π+2))
  have hp : 0 < η := by unfold η; positivity
  have he : η*(π+2) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨η,hp,min_le_left _ _,max_lt ?_ ?_⟩ <;> nlinarith [mul_pos hp Real.pi_pos]

structure Setup (B : I → ℕ) (β : I → ℝ) (K U : ℕ) (δ : ℝ) where
  E : Blender (Cell B) 2 (δ/2)
  η : ℝ
  ε : ℝ
  ν : ℝ
  J : ℕ
  H : ℕ
  r : ℕ
  T : ℕ
  D : Reducer (Fin r) E.s η
  q : Cell B → ℕ
  pos : 0 < ε
  le : ε ≤ η
  half : ε ≤ 1/2
  gain : 2*ε ≤ E.tol
  paid : η ≤ E.tol
  precision : max (π/2 * η) η < δ
  toll : 0 < ν
  hT : 0 < T
  hJ : 6 ≤ J
  hH : 0 < H
  small : U < J
  cells : Fintype.card (Cell B) < J
  spec : ∀ i, 1/(T:ℝ) ≤ β i
  count : r = rows (3*K) (4*J) H
  cost : 2*((4*J:ℕ):ℝ)+2 ≤ ν*H
  total : ∀ i, 2*π*(B i*ν) ≤ η
  rate : 2*π*ν ≤ η
  pi : π ≤ J
  step : 1/(J:ℝ) ≤ η
  tol : ε ≤ D.tol
  small_primes : Dials.Strip q U
  range : ∀ i, J^2 < q i ∧ q i ≤ J^6

instance (S : Setup B β K U δ) (j) : NeZero (S.q j) := ⟨(S.small_primes.prime _).ne_zero⟩

theorem set_horizontal {θ η ψ : ℝ} (ht : 0 < θ) (he : 0 < η) (hp : 0 < ψ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧ ε ≤ 1/2 ∧ 2*ε ≤ θ ∧ ε ≤ ψ := by
  let ε := min (min η (1/2)) (min (θ/2) ψ)
  have h := min_le_left (min η (1/2)) (min (θ/2) ψ)
  have h' := min_le_right (min η (1/2)) (min (θ/2) ψ)
  refine ⟨ε,by unfold ε; positivity,h.trans (min_le_left _ _),h.trans (min_le_right _ _),
    ?_,h'.trans (min_le_right _ _)⟩
  have hh := h'.trans (min_le_left _ _)
  unfold ε
  linarith

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchPrepare -/

/-! The scales through the choice of horizontal tolerance and the small phase primes, for arbitrary band counts and tolerances. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {I : Type} [Fintype I] {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U : ℕ} {δ : ℝ}

theorem setup [Nonempty I] (B : I → ℕ) (β : I → ℝ) (K U : ℕ) (δ : ℝ)
    (hb : ∀ i, 0 < B i) (hβ : ∀ i, 0 < β i) (hδ : 0 < δ) :
    Nonempty (Setup B β K U δ) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  have : Nonempty (Cell B) := ⟨⟨i,⟨0,hb i⟩⟩⟩
  obtain ⟨E⟩ := blender (Cell B) (by decide : 2 ≤ 2) (half_pos hδ)
  obtain ⟨η,hη,ht,hp⟩ := set_phase hδ E.pos
  obtain ⟨ν,hν,hr,hc⟩ := allot B hη
  obtain ⟨T,hT,hs⟩ := accuracy β hβ
  obtain ⟨J,hj,hJ,hpi,he⟩ := denominator (U + Fintype.card (Cell B)) hη
  obtain ⟨H,hH,hf⟩ := factor hν (2*((4*J:ℕ):ℝ)+2)
  let r := rows (3*K) (4*J) H
  have hr' : 0 < r := by unfold r rows; positivity
  have : Nonempty (Fin r) := ⟨⟨0,hr'⟩⟩
  obtain ⟨D⟩ := reducer (Fin r) E.order hη
  obtain ⟨ε,hε,hl,hu,hg,hx⟩ := set_horizontal E.pos hη D.pos
  have hs' := Channels.base_power hJ 2 (by decide)
  obtain ⟨q,hi,hq⟩ := fresh_primes hJ (show Fintype.card (Cell B) ≤ J^2 by omega)
  exact ⟨⟨E,η,ε,ν,J,H,r,T,D,q,hε,hl,hu,hg,ht,hp,hν,hT,hJ,hH,by omega,by omega,
    hs,rfl,hf,hc,hr,hpi,he,hx,⟨fun b => (hq b).1,hi,
      fun b => lt_trans (by omega) (hq b).2.1⟩,fun b => (hq b).2⟩⟩

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchFresh -/

/-! Small registers, high coordinates and large registers occupy three disjoint prime ranges; the same selection meets every channel condition. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {I : Type} [Fintype I] {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U : ℕ} {δ : ℝ}

open Dials
variable (S : Setup B β K U δ)
    {N m A k : ℕ} {l : Probes.Axis S.r m → ℕ}
    (L : Scale K (3*K) S.E.s N S.J S.H S.r m A k S.T S.ε S.η S.ν S.D l)

def Setup.floor := S.J^6 + ∑ i, Fintype.card (Ringlets (slots S.q i))

theorem Setup.small_cost (hN : S.floor < N) (i : I) :
    Fintype.card (Ringlets (slots S.q i)) ≤ N := by
  let f := fun i => Fintype.card (Ringlets (slots S.q i))
  have h : f i ≤ ∑ j, f j := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact h.trans ((Nat.le_add_left _ _).trans hN.le)

theorem Setup.below (hN : S.floor < N) : S.J^6 < N :=
  (Nat.le_add_right _ _).trans_lt hN

theorem Setup.smaller (hN : S.floor < N) : S.J < N :=
  (Channels.base_power S.hJ 6 (by decide)).trans_lt (S.below hN)

include L in
theorem Setup.supply (hN : S.floor < N) (hl : Function.Injective l) (hpr : ∀ i, (l i).Prime) :
    ∃ p : Cell B → ℕ, Separate l p S.q U ∧
      ∀ i, Eligible N S.J S.H k S.T S.η S.ν (β i) (slots p i) (slots S.q i) := by
  have hm := S.smaller hN
  have hu := S.small.trans hm
  have h0 := Channels.base_power L.base 2 (by decide)
  have hh := S.cells
  obtain ⟨p,hi,hp⟩ := Channels.choices_large L.base L.long
    (show Fintype.card (Cell B) ≤ N^2 by omega)
  have hS : N ≤ (N^5)^2 := (Channels.base_power L.base 5 (by decide)).trans
    (Channels.base_power (L.base.trans (Channels.base_power L.base 5 (by decide))) _ (by decide))
  have hT : N^30 ≤ N^(20*((S.H+4*S.J)*k)) := by
    apply Nat.pow_le_pow_right (by omega)
    have h1 := Nat.le_mul_of_pos_right (S.H+4*S.J) L.pos
    have ht := S.hJ
    omega
  have hq (i) := (S.range i).2.trans_lt (S.below hN)
  have hx (j) := hS.trans_lt (L.lower j)
  have hy (i) := hT.trans_lt (hp i).2.1
  have hz (i) := (Channels.base_power L.base 30 (by decide)).trans_lt (hy i)
  refine ⟨p,⟨⟨hpr,hl,fun j => hu.trans (hx j)⟩,⟨fun i => (hp i).1,hi,
    fun i => hu.trans (hz i)⟩,S.small_primes,fun i j => (hq i).trans (hx j),
    fun i j => (L.upper i).trans_lt (hy j),fun i j => (hq i).trans (hz j)⟩,?_⟩
  exact fun i => ⟨fun j => (hp ⟨i,j⟩).2,S.small_cost hN i,S.spec i,S.pi,
    fun j => (S.range ⟨i,j⟩).1,S.rate,S.total i⟩

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchInstall -/

/-! Simultaneous installation in one finite rank, with no reference to any later chromatic target. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {I : Type} [Fintype I] {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U : ℕ} {δ : ℝ}

open Dials

theorem install [Nonempty I] (hK : 2 ≤ K) (hb : ∀ i, 0 < B i)
    (hβ : ∀ i, 0 < β i) (hδ : 0 < δ) :
    Nonempty (Kit B w β K U δ) := by
  obtain ⟨S⟩ := setup B β K U δ hb hβ hδ
  obtain ⟨N,m,A,k,l,hN,hi,hp,L⟩ := wide_grid S.D hK le_rfl S.count
    (by have := S.hJ; omega) S.hH S.hT S.toll S.cost S.step S.pos S.tol S.floor
  let : ∀ i, NeZero (l i) := fun i => ⟨(hp i).ne_zero⟩
  let : Nonempty (Fin (N^6)) := ⟨⟨0,L.samples_pos⟩⟩
  obtain ⟨p,sep,he⟩ := S.supply L hN hi hp
  let : ∀ j, Fact (p j).Prime := fun j => ⟨sep.big.prime _⟩
  have ht := sep.all
  refine ⟨{ X := Grid l, Y := SetOfMasks p S.q, T := Fin (N^6)
            cycle := ht.1, fresh := ht.2, mask := sep.mask, coprime := sep.different
            G := Horiz l S.D.s (3*K) (N^5), graph := L.high, loopless := L.no_loops
            cayley := ?_, N := N, lower := S.small.trans (S.smaller hN)
            E := S.E, ε := S.ε, η := S.η, pos := S.pos, le := S.le, half := S.half
            gain := S.gain, paid := S.paid, precision := S.precision
            data := fun i => Classical.choice (L.channel (he i) (w i)) }⟩
  intro x y z h
  unfold Horiz
  rwa [add_sub_add_left_eq_sub]

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchShare -/

/-! Two strict conditional rarity bounds on the full product, including the union over all channels and bands. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {X : Type} [Fintype X] {N : ℕ} {ξ : ℝ}

def Less (ξ : ℝ) (P : X → Prop) :=
  ∀ C : Finset X, (∀ x ∈ C, P x) → (C.card:ℝ) < ξ*Fintype.card X

theorem aggregate [Nonempty X] {J : Type} [Fintype J] {P : J → X → Prop}
    (h : ∀ j, Saving N (P j)) (_hn : 0 < N)
    (hx : (Fintype.card J:ℝ) < ξ*N) :
    Less ξ (fun x => ∃ j, P j x) := by
  classical
  intro C hc
  let D (j : J) := univ.filter (P j)
  have hs : C.card*N ≤ Fintype.card J * Fintype.card X := by
    apply Channels.covering _ D
    · intro x hh
      obtain ⟨j,hj⟩ := hc x hh
      exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    exact fun j => h j _ (fun _ hy => (mem_filter.mp hy).2)
  apply lt_of_mul_lt_mul_right _ (Nat.cast_nonneg N : 0 ≤ (N:ℝ))
  have he := mul_lt_mul_of_pos_right hx (by positivity : (0:ℝ) < Fintype.card X)
  rw [mul_right_comm ξ] at he
  exact lt_of_le_of_lt (by exact_mod_cast hs) he

variable {I : Type} [Fintype I] {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U : ℕ} {δ : ℝ}

namespace Kit
variable (C : Kit B w β K U δ)

def rare (x : C.X) (y : C.MasksAt) :=
  ∃ c : Cell B, scores (C.board x y c.1) c.2 < 4

theorem perMask (h : (Fintype.card (Cell B):ℝ) < ξ*C.N) (y : C.MasksAt) :
    Less ξ (fun x => C.rare x y) :=
  aggregate (P:=fun (c : Cell B) x => scores (C.board x y c.1) c.2 < 4)
    (fun c => (C.data c.1).sparse' _ (y c.1)) (Nat.zero_lt_of_lt C.lower) h

theorem perHigh [DecidableEq I] (h : (Fintype.card (Cell B):ℝ) < ξ*C.N) (x : C.X) :
    Less ξ (fun y => C.rare x y) := by
  classical
  apply aggregate (P:=fun (c : Cell B) y => scores (C.board x y c.1) c.2 < 4)
    _ (Nat.zero_lt_of_lt C.lower) h
  exact fun c => ((C.data c.1).sparse c.2 x).pull
    (fun y : C.MasksAt => y c.1) (fun v => Pi.single c.1 v) (fun _ _ => by simp)

end Kit

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchRare -/

/-! The trigger estimate in counting form, deduced from the stronger bound at every fixed high address. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] {ξ : ℝ}

theorem sections {P : X × Y → Prop} (h : ∀ x, Less ξ (fun y => P (x,y))) :
    Less ξ P := by
  classical
  intro C hc
  have ht (x : X) :
      ((C.filter (fun u => u.1 = x)).card:ℝ) < ξ*Fintype.card Y := by
    let D := univ.filter fun y => (x,y) ∈ C
    have hm : (C.filter (fun u => u.1 = x)).card ≤ D.card := by
      apply card_le_card_of_injOn Prod.snd
      · rintro ⟨a,b⟩ hab
        obtain ⟨h₁,h₂⟩ := mem_filter.mp hab
        exact mem_filter.mpr ⟨mem_univ _,by rw [← h₂]; exact h₁⟩
      intro a ha b hb he
      exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) he
    exact (Nat.cast_le.mpr hm).trans_lt (h x D (fun _ hy => hc _ (mem_filter.mp hy).2))
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=univ) (fun _ _ => mem_univ _),
    Nat.cast_sum,Fintype.card_prod,Nat.cast_mul]
  apply (sum_lt_sum_of_nonempty univ_nonempty (fun i _ => ht i)).trans_le
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

variable {I : Type} [Fintype I] {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U : ℕ} {δ : ℝ}

namespace Kit
variable (C : Kit B w β K U δ)

theorem trigger [Nonempty I] [DecidableEq I] (hB : ∀ i, 0 < B i)
    (h : (Fintype.card (Cell B):ℝ) < ξ*C.N) :
    Less ξ (fun v : C.X × C.MasksAt => C.bad v.1 v.2 = true) := by
  apply sections
  intro x A ha
  apply C.perHigh h x A
  intro y hy
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  let j : Fin (B i) := ⟨0,hB i⟩
  exact ⟨⟨i,j⟩,((light_iff _).mp (ha y hy) i j).trans (by norm_num)⟩

end Kit

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchMotion -/

/-! End-to-end directed tests, the reverse high test, and exact protection by any earlier status at least two. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {I : Type} {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U : ℕ} {δ : ℝ}

namespace Kit
variable (C : Kit B w β K U δ)

theorem side {x x' : C.X} (h : C.G x x') (y : C.MasksAt) (i : I) :
    Slide C.E.s C.ε C.η (C.board x y i) (C.board x' y i) :=
  (C.data i).slide _ _ h _

theorem horizontal {x x' : C.X} (h : C.G x x') (y : C.MasksAt) (i : I) (b : Fin (B i)) :
    dist (port (C.board x' y i) b) (port (C.board x y i) b) < δ :=
  ((C.side h y i).close C.pos.le b).trans_lt
    ((max_le_max (mul_le_mul_of_nonneg_left C.le (by positivity : 0 ≤ π/2)) le_rfl).trans_lt
      C.precision)

theorem high {x x' : C.X} (h : C.G x x') (y : C.MasksAt)
    (hl : C.bad x y ≠ true ∨ C.bad x' y ≠ true) :
    dist (C.P x' y) (-C.P x y) < δ := by
  have hp : 0 < δ := lt_trans (C.pos.trans_le C.le)
    ((le_max_right _ _).trans_lt C.precision)
  exact (spins C.E C.pos.le C.half C.gain C.paid (C.side h y) hl).trans_lt (by linarith)

theorem high_rev {x x' : C.X} (h : C.G x' x) (y : C.MasksAt)
    (hl : C.bad x y ≠ true ∨ C.bad x' y ≠ true) :
    dist (C.P x' y) (-C.P x y) < δ := by
  have ht := C.high h y hl.symm
  rw [Subtype.dist_eq] at ht ⊢
  have hn (a : Spin) : (-a).val = -a.val := rfl
  simpa only [hn,neg_neg] using
    (show dist (-(-C.P x' y).val) (-(C.P x y).val) < δ by rw [dist_neg_neg,dist_comm]; exact ht)

theorem vertical {i : I} {b : Fin (B i)} {v : C.T} (x : C.X) {y z : C.MasksAt}
    (h : z i = y i + (C.data i).step b v) (hs : ∀ j, j ≠ i → z j = y j) :
    Lift i b (w i b) C.η (C.board x y) (C.board x z) := by
  constructor
  · intro j hj
    simp only [board,hs j hj]
  unfold board
  rw [h]
  exact (C.data i).push x (y i) b v

theorem protected_step {i : I} {b : Fin (B i)} {x : C.X} {y z : C.MasksAt}
    (h : Lift i b (w i b) C.η (C.board x y) (C.board x z))
    (h2 : ∃ j < b, 2 ≤ scores (C.board x y i) j) :
    C.P x z = C.P x y ∧ C.bad x z = false ∧ C.bad x y = false := by
  obtain ⟨hb,he⟩ := h.erase h2
  obtain ⟨j,hj,hp⟩ := h2
  exact ⟨by rw [P,P,head,head,hb,he],light_off (hp.trans (h.action.same j hj.ne).1.ge),
    light_off hp⟩

end Kit

end Katznelson.Switches
end
end

/-! ## Katznelson.SwitchCommon -/

/-! Use any common upper bound, in particular the finite maximum of possibly different local spectral tolerances. -/
section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {G U : I → Type}
   [∀ i, AddCommGroup (G i)] [∀ i, Fintype (U i)] {B : ℕ}

theorem common {s : ∀ i, Fin B → U i → G i} {β : I → ℝ} {b : ℝ}
    (h : ∀ i, Fair (s i) (β i)) (hb : ∀ i, β i ≤ b) :
    Fair (simultaneous s) b := by
  apply joint
  intro i ψ
  exact ⟨(h i ψ).bounded,fun j k hjk hlate => ((h i ψ).early j k hjk
    ⟨hlate.1,(hb i).trans_lt hlate.2⟩).trans (hb i)⟩

end Katznelson.Channels
end
end

/-! ## Katznelson.LocalLemma -/

/-! Appendix C. Use Kit.side, Kit.horizontal, Kit.high, Kit.high_rev, Kit.vertical and Kit.protected_step for the local estimates. Channels.common, every_eigenvalue and mask_ratio handle the product assertion. -/
section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {I : Type} {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U : ℕ} {δ : ℝ}

/-- The simultaneous local construction (Lemma C.1). All the angular, graph,
cyclic and spectral data belong to the same kit. The two strict bounds include
the union over every band. Only one channel index occurs in a phase input. -/
theorem simultaneous [Fintype I] [Nonempty I] [DecidableEq I]
    (B : I → ℕ) (w : ∀ i, Fin (B i) → ℕ) (β : I → ℝ) (K U : ℕ) {δ ξ : ℝ}
    (hb : ∀ i, 0 < B i) (hβ : ∀ i, 0 < β i)
    (hK : 2 ≤ K) (hd : 0 < δ) (hx : 0 < ξ) :
    ∃ U' ≥ U, ∃ C : Kit B w β K U' δ, (∀ x, Less ξ (C.rare x)) ∧
      (∀ y, Less ξ (fun x => C.rare x y)) ∧
      Less ξ (fun v : C.X × C.MasksAt => C.bad v.1 v.2 = true) := by
  obtain ⟨A,hA⟩ := exists_nat_gt ((Fintype.card (Cell B):ℝ)/ξ)
  obtain ⟨C⟩ := install (w:=w) (U:=max U A) hK hb hβ hd
  have he : (Fintype.card (Cell B):ℝ) < ξ*C.N := by
    rw [mul_comm,← div_lt_iff₀ hx]
    exact hA.trans (by exact_mod_cast (le_max_right U A).trans_lt C.lower)
  exact ⟨_,le_max_left _ _,C,C.perHigh he,C.perMask he,C.trigger hb he⟩

variable (C : Kit B w β K U δ)

theorem Kit.high_cycle : IsAddCyclic C.X := (AddGroup.isAddCyclic_prod_iff.mp C.cycle).1

theorem Kit.mask_cycle : IsAddCyclic C.MasksAt :=
  (AddGroup.isAddCyclic_prod_iff.mp C.cycle).2.1

theorem Kit.relative : (Nat.card C.X).Coprime (Nat.card C.MasksAt) :=
  (AddGroup.isAddCyclic_prod_iff.mp C.cycle).2.2

end Katznelson.Switches
end
end

/-! ## Katznelson.LocalSpectrum -/

/-! Appendix C, product conclusion: choose the band once and use independent local sample indices. Both constants are independent of the number of factors. -/
section
noncomputable section
namespace Katznelson.Channels
open Finset
open scoped ENNReal ComplexConjugate

variable {I : Type} [Fintype I] [DecidableEq I] {G U : I → Type}
   [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] [∀ i, Fintype (U i)] {B : ℕ}

theorem product_result [∀ i, Nonempty (U i)] {s : ∀ i, Fin B → U i → G i} {β : I → ℝ} {b : ℝ}
    (h : ∀ i, Fair (s i) (β i)) (hb : ∀ i, β i ≤ b) (hp : 0 ≤ b) (hn : 0 < B) :
    (∀ f : (∀ i, G i) → ℂ, f ≠ 0 → ∀ a : ℂ, (∀ x,
      mean (fun j => f (x + mixed (simultaneous s) j)) = a * f x) →
      ∃ r : ℝ, r ∈ Set.Icc 0 1 ∧ ‖a-r‖ ≤ 1/(B:ℝ)+b) ∧
    (∀ A : Finset (∀ i, G i), (∀ x ∈ A, ∀ y ∈ A, ¬edges (mixed (simultaneous s)) x y) →
      (A.card:ℝ) ≤ Fintype.card (∀ i, G i) * ((1/(B:ℝ)+b)/(1+(1/(B:ℝ)+b)))) :=
  ⟨fun _ hf _ => every_eigenvalue (common h hb) hn hp hf,
   fun _ => mask_ratio (common h hb) hn hp⟩

end Katznelson.Channels
end
end

/-! ## Katznelson.RouteBlock -/

/-! Reverse each finite batch, but keep the physical order of all batches. This permutation will remove all circular dependencies from the finite choices. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

/-- Batch n occupies positions start n,...,start n+n. -/
def start : ℕ → ℕ
  | 0 => 0
  | n+1 => start n + n + 1

theorem order : StrictMono start := strictMono_nat_of_lt_succ fun n => by
  rw [start]; omega

theorem reach (n : ℕ) : n ≤ start n := order.id_le n

theorem locate (t : ℕ) : ∃ n, start n ≤ t ∧ t ≤ start n+n := by
  induction t with
  | zero => exact ⟨0,by simp [start]⟩
  | succ t ih =>
    obtain ⟨n,hn,ht⟩ := ih
    by_cases h : t = start n+n
    · exact ⟨n+1,by rw [start]; omega,by rw [start]; omega⟩
    exact ⟨n,by omega,by omega⟩

def batch (t : ℕ) := (locate t).choose
def role (t : ℕ) := t - start (batch t)
def rev (t : ℕ) := start (batch t) + (batch t - role t)

theorem position (t : ℕ) :
    start (batch t) ≤ t ∧ t ≤ start (batch t)+batch t := (locate t).choose_spec

theorem at_batch {n i : ℕ} (hi : i ≤ n) : batch (start n+i) = n := by
  obtain ⟨h₁,h₂⟩ := position (start n+i)
  have h₃ := order.lt_iff_lt.mp (show start (batch (start n+i)) < start (n+1) by
    rw [start]; omega)
  have h₄ := order.lt_iff_lt.mp (show start n < start (batch (start n+i)+1) by
    rw [start]; omega)
  omega

theorem at_role {n i : ℕ} (hi : i ≤ n) : role (start n+i) = i := by
  rw [role,at_batch hi,Nat.add_sub_cancel_left]

theorem at_rev {n i : ℕ} (hi : i ≤ n) : rev (start n+i) = start n+(n-i) := by
  rw [rev,at_role hi,at_batch hi]

theorem twice (t : ℕ) : rev (rev t) = t := by
  obtain ⟨h₁,h₂⟩ := position t
  unfold rev
  rw [at_role (Nat.sub_le ..),at_batch (Nat.sub_le ..)]
  unfold role
  omega

theorem prior {t n : ℕ} (ht : t < start n) : rev t < start n := by
  have h := order.lt_iff_lt.mp ((position t).1.trans_lt ht)
  have h' := order.monotone (show batch t+1 ≤ n from h)
  rw [start] at h'
  unfold rev
  omega

theorem earlier {i j n : ℕ} (h : i < j) (hj : j ≤ n) :
    rev (start n+j) < rev (start n+i) := by
  rw [at_rev hj,at_rev (h.le.trans hj)]
  omega

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteFrame -/

/-! Local frames. All tolerances, orders and summable trigger bounds are specified before choosing graph sizes. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

def q (t : ℕ) := 2^(t+5)

theorem lower (t : ℕ) : 2 ≤ q t := by
  unfold q
  exact Nat.le_self_pow (by omega) _

instance (t : ℕ) : NeZero (q t) := ⟨by unfold q; positivity⟩

abbrev Slot (t : ℕ) := Fin (t+1)
def slot {i t : ℕ} (h : i ≤ t) : Slot t := ⟨i,Nat.lt_succ_of_le h⟩

def bands (t : ℕ) (i : Slot t) := q i.val
def periods (t : ℕ) (i : Slot t) (_ : Fin (bands t i)) :=
  Palette.modulus (t-i.val+1)
def tolerance (t : ℕ) (i : Slot t) := 1/(q i.val:ℝ)
def δ (t : ℕ) := (Palette.precision q t).choose
def dust (t : ℕ) : ℝ := 1/2^(t+4)

theorem fine (t : ℕ) : 0 < δ t ∧ δ t < 1/4 ∧
    ∀ i ≤ t, ∀ j < q i, δ t < Palette.tolerance i j (t-i) :=
  (Palette.precision q t).choose_spec

structure Frame (t : ℕ) where
  K : ℕ
  U : ℕ
  C : Kit (bands t) (periods t) (tolerance t) K U (δ t)
  rare : ∀ y, Less (dust t) (fun x => C.rare x y)

theorem frame (t k u : ℕ) : ∃ A : Frame t, k ≤ A.K ∧ u ≤ A.U := by
  obtain ⟨w,h,C,_,hc,_⟩ := simultaneous (bands t) (periods t) (tolerance t) (max k 2) u
    (fun i => NeZero.pos (q i.val))
    (fun i => by unfold tolerance q; positivity) (le_max_right _ _) (fine t).1
    (show 0 < dust t by unfold dust; positivity)
  exact ⟨⟨_,_,C,hc⟩,le_max_left _ _,h⟩

abbrev Fleet := ∀ t, Frame t

def Frame.mass {t : ℕ} (A : Frame t) :=
  Nat.card (A.C.X × A.C.MasksAt)

def Frame.budget {t : ℕ} (A : Frame t) :=
  max (q t) A.mass

theorem Frame.high_bound {t : ℕ} (A : Frame t) : Fintype.card A.C.X ≤ A.budget := by
  have h : Nat.card A.C.X ≤ A.mass :=
    Nat.card_le_card_of_injective (fun x => (x,(0:A.C.MasksAt))) (by
      intro _ _ he; exact congrArg Prod.fst he)
  rw [Nat.card_eq_fintype_card] at h
  exact h.trans (le_max_right _ _)

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteRuler -/

/-! The printed question sequence, including a closed formula for infinitely many occurrences of each coordinate. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

/-- The question at rank i, with both ranks and profile coordinates
numbered from zero: this is v₂(i+1). -/
def ruler (i : ℕ) := (i+1).factorization 2

theorem ruler_le (i : ℕ) : ruler i ≤ i := by
  have hd : 2^ruler i ∣ i+1 := Nat.ordProj_dvd (i+1) 2
  have hm := Nat.le_of_dvd (Nat.succ_pos _) hd
  exact Nat.le_of_lt_succ (Nat.lt_two_pow_self.trans_le hm)

theorem odd_multiple (k n : ℕ) : ruler (2^k*(2*n+1)-1) = k := by
  have hp : 0 < 2^k*(2*n+1) := by positivity
  rw [ruler,Nat.sub_add_cancel hp,Nat.factorization_mul (by positivity) (by positivity),
    Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*n+1),add_zero]

theorem repeated_question (k n : ℕ) : ∃ i ≥ n, ruler i = k := by
  refine ⟨_,?_,odd_multiple k n⟩
  have := Nat.le_mul_of_pos_left (2*n+1) (Nat.two_pow_pos k)
  omega

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteAsk -/

/-! Every finite prefix in question order gets a whole batch, with its complete representative profile, not only the individual answers. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

def ask (i : ℕ) := ruler i

theorem ask_le (i : ℕ) : ask i ≤ i := ruler_le i

theorem repeats (k n : ℕ) : ∃ i ≥ n, ask i = k :=
  repeated_question k n

def entry (m : ℕ) (p : Profile) :=
  (Fintype.equivFin (Fin m → Bool) (fun i => p (ask i.val))).val

theorem entry_eq {p p' : Profile} {m : ℕ} (h : entry m p = entry m p') :
    ∀ i < m, p (ask i) = p' (ask i) := by
  have he : (fun i : Fin m => p (ask i.val)) = (fun i => p' (ask i.val)) :=
    (Fintype.equivFin _).injective (Fin.ext h)
  exact fun i hi => congrFun he ⟨i,hi⟩

structure Plan (S : Set Profile) where
  p : ℕ → Profile
  inside : ∀ n, p n ∈ S
  visits : ∀ m, ∀ z ∈ S, ∃ n ≥ m, ∀ i < m, p n (ask i) = z (ask i)

variable {S : Set Profile}

theorem plan (h : S.Nonempty) : Nonempty (Plan S) := by
  classical
  let fits (n : ℕ) (z : Profile) := entry (Nat.unpair n).1 z = (Nat.unpair n).2
  have sel (n : ℕ) : ∃ p ∈ S, ∀ z ∈ S, fits n z → fits n p := by
    by_cases he : ∃ z ∈ S, fits n z
    · obtain ⟨z,hz,hh⟩ := he
      exact ⟨z,hz,fun _ _ _ => hh⟩
    exact ⟨h.choose,h.choose_spec,fun z hz hf => (he ⟨z,hz,hf⟩).elim⟩
  choose f hf hs using sel
  refine ⟨⟨f,hf,fun m z hz => ?_⟩⟩
  let n := Nat.pair m (entry m z)
  refine ⟨n,Nat.left_le_pair m _,entry_eq ?_⟩
  simpa [fits,n] using hs n z hz (by simp [fits,n])

namespace Plan
variable (P : Plan S)

def atRank (t : ℕ) := P.p (batch t)
def answer (t : ℕ) := P.atRank t (ask (role t))

theorem same {n i : ℕ} (hi : i ≤ n) : P.atRank (start n+i) = P.p n := by
  rw [atRank,at_batch hi]

theorem bit {n i : ℕ} (hi : i ≤ n) : P.answer (start n+i) = P.p n (ask i) := by
  rw [answer,P.same hi,at_role hi]

end Plan

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteFleet -/

/-! One well-founded recursion, by reverse position. The resulting high thresholds dominate every prefix test and the full local group orders are pairwise coprime. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

def cap (t u : ℕ) := 2 ^ (t^3 * ((u * u^t)^t) * u^t)

def ceiling (t : ℕ) (f : ∀ s, rev s < rev t → Frame s) :=
  max 2 (univ.sup fun j : Fin (rev t) =>
    (f (rev j.val) (by rw [twice]; exact j.isLt)).budget)

theorem earlier_le (t : ℕ) (f : ∀ s, rev s < rev t → Frame s)
    (s : ℕ) (hs : rev s < rev t) : (f s hs).budget ≤ ceiling t f := by
  apply le_trans _ (le_max_right ..)
  have h := le_sup (f:=fun j : Fin (rev t) =>
    (f (rev j.val) (by rw [twice]; exact j.isLt)).budget) (mem_univ (⟨rev s,hs⟩ : Fin (rev t)))
  have he (a b : ℕ) (e : a = b) (ha : rev a < rev t) (hb : rev b < rev t) :
      (f a ha).budget = (f b hb).budget := by subst b; rfl
  exact le_trans (he s _ (twice s).symm hs (by rw [twice]; exact hs)).le h

def assemble (t : ℕ) : Frame t :=
  let u := ceiling t (fun s _ => assemble s)
  (frame t (cap t u) u).choose
termination_by rev t

def Ready (A : Fleet) := ∀ t, ∃ u ≥ 2, (∀ s, rev s < rev t → (A s).budget ≤ u) ∧
    u ≤ (A t).U ∧ cap t u ≤ (A t).K

theorem schedule : Ready assemble := by
  intro t
  let u := ceiling t (fun s _ => assemble s)
  have he : assemble t = (frame t (cap t u) u).choose := by
    conv => lhs; rw [assemble]
  exact ⟨u,le_max_left _ _,earlier_le t _,by rw [he]; exact (frame t (cap t u) u).choose_spec.2,
    by rw [he]; exact (frame t (cap t u) u).choose_spec.1⟩

theorem Ready.disjoint {A : Fleet} (h : Ready A) {s t : ℕ} (hs : s ≠ t) :
    (A s).mass.Coprime (A t).mass := by
  have earlier' {i j : ℕ} (hi : rev i < rev j) : (A j).mass.Coprime (A i).mass := by
    obtain ⟨u,_,hf,hu,_⟩ := h j
    exact (A j).C.fresh _ Nat.card_pos ((le_max_right _ _).trans ((hf i hi).trans hu))
  rcases lt_trichotomy (rev s) (rev t) with h'|h'|h'
  · exact (earlier' h').symm
  · apply False.elim
    apply hs
    simpa only [twice] using congrArg rev h'
  exact earlier' h'

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteCost -/

/-! The exact independence bounds for the roles have finite total cost. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

def η (i : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (2/(q i:ℝ) + 1/((q i - 1:ℕ):ℝ))

theorem small (i : ℕ) : η i ≤ testWeight i := by
  have h : 2 ≤ q i := lower i
  have hq : (q i:ℝ) = 2^i*32 := by
    simp [q,pow_add]
  have h₀ : (2:ℝ) ≤ q i := by exact_mod_cast h
  have h₁ : ((q i-1:ℕ):ℝ) = q i - 1 := Nat.cast_sub (by omega) |>.trans (by norm_num)
  have h₂ : (0:ℝ) < q i-1 := by linarith
  have h₃ : (1:ℝ)/(q i-1) ≤ 2/(q i:ℝ) := by
    rw [div_le_div_iff₀ h₂ (by linarith)]
    linarith
  have h₄ : (2:ℝ)/(q i:ℝ)+2/(q i:ℝ) ≤ (2⁻¹:ℝ)^i := by
    rw [hq,inv_pow,← one_div]
    field_simp
    norm_num
  unfold η testWeight
  rw [h₁]
  refine (ENNReal.ofReal_le_ofReal ((add_le_add le_rfl h₃).trans h₄)).trans ?_
  rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

theorem total : ∑' i, η i ≠ ∞ := by
  exact ne_of_lt ((ENNReal.tsum_le_tsum small).trans_lt
    (by unfold testWeight; rw [ENNReal.tsum_geometric_two]; norm_num))

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteRole -/

/-! The role graph has exactly one different low coordinate and a common band across all of the active earlier masks. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

variable {S : Set Profile} (P : Plan S) (A : Fleet) (n i : ℕ)

/-- Only actual channels occur. There are no such channels between
the start of the batch and the role's high endpoint. -/
abbrev Active := {u : Fin (start n) // i ≤ u.val ∧ P.atRank u.val (ask i) ≠ P.p n (ask i)}

abbrev Factor (u : Active P n i) := (A u.val.val).C.Y (slot u.property.1)
abbrev Sample (u : Active P n i) := (A u.val.val).C.T
abbrev Label := ZMod (q i) × ∀ u : Active P n i, Factor P A n i u

def step (u : Active P n i) : Fin (q i) → Sample P A n i u → Factor P A n i u :=
  ((A u.val.val).C.data (slot u.property.1)).step

def moves := Channels.simultaneous (step P A n i)

def side : Label P A n i → Label P A n i → Prop :=
  Channels.edges (Channels.combine (Channels.mixed (moves P A n i)))

theorem ratio : Thin (side P A n i) (η i) := by
  apply Channels.low_ratio (NeZero.pos _) (lower i)
  exact Channels.common (β:=fun _ => 1/(q i:ℝ)) (s:=step P A n i)
    (fun u => ((A u.val.val).C.data (slot u.property.1)).fair) (fun _ => le_rfl)

theorem unequal {a b : Label P A n i} (he : side P A n i a b) : a.1.val ≠ b.1.val := by
  obtain ⟨⟨d,j⟩,rfl⟩ := he
  change a.1.val ≠ (a.1+d.val).val
  intro h
  have hy : a.1 = a.1+d.val := by simpa using congrArg (fun k : ℕ => (k : ZMod (q i))) h
  exact d.property (add_left_cancel (hy.symm.trans (add_zero _).symm))

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteCount -/

/-! The cardinal bound for the simultaneous finite list. Later high vertices have already been selected; every active mask is in a strictly earlier batch. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

theorem many {I : Type} [DecidableEq I] [Fintype I] (F : I → Type)
    [∀ i, Fintype (F i)] {u t : ℕ} (hu : 0 < u) (hi : Fintype.card I ≤ t)
    (h : ∀ i, Fintype.card (F i) ≤ u) : Fintype.card (∀ i, F i) ≤ u^t := by
  rw [Fintype.card_pi]
  apply (prod_le_pow_card _ _ u (fun i _ => h i)).trans
  rw [card_univ]
  exact Nat.pow_le_pow_right hu hi

theorem Frame.mask_bound {t : ℕ} (A : Frame t) (j : Slot t) :
    Fintype.card (A.C.Y j) ≤ A.budget := by
  have h := Fintype.card_le_of_injective
    (fun z : A.C.Y j => ((0:A.C.X), (Pi.single j z : A.C.MasksAt))) (by
      intro x y he
      simpa using congrFun (congrArg Prod.snd he) j)
  apply h.trans
  exact (Nat.card_eq_fintype_card (α:=A.C.X × A.C.MasksAt)).symm.le.trans (le_max_right _ _)

variable {S : Set Profile} (P : Plan S) (A : Fleet) {n m t u : ℕ}

abbrev Highs (A : Fleet) (m n : ℕ) (i : Fin m) := (A (start n+i.val)).C.X
abbrev Lows (P : Plan S) (A : Fleet) (m n : ℕ) (i : Fin m) := Label P A n i.val

theorem labels (hm : m ≤ n) (ht : start n ≤ t) (hu : 2 ≤ u)
    (hh : ∀ s, s < start n → (A s).budget ≤ u) :
    Fintype.card (Tuple (Lows P A m n)) ≤ (u*u^t)^t := by
  have hn := reach n
  apply many (Lows P A m n) (by positivity) (by rw [Fintype.card_fin]; omega)
  intro j
  change Fintype.card (ZMod (q j.val) × ∀ w, Factor P A n j.val w) ≤ _
  rw [Fintype.card_prod,ZMod.card]
  apply Nat.mul_le_mul
  · exact (le_max_left _ _).trans (hh j.val (by omega))
  apply many (Factor P A n j.val) (by omega)
  · exact (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin]; exact ht)
  intro w
  exact ((A w.val.val).mask_bound _).trans (hh _ w.val.isLt)

theorem later (hm : m ≤ n) (j : Fin m) (hu : 2 ≤ u)
    (hh : ∀ s, rev s < rev (start n+j.val) → (A s).budget ≤ u) :
    Fintype.card (Later (Highs A m n) j) ≤ u^(start n+j.val) := by
  apply many (fun k : {k : Fin m // j < k} => Highs A m n k.val) (by omega)
  · exact (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin]; have := reach n; omega)
  intro k
  exact (A _).high_bound.trans (hh _ (earlier k.property (by omega)))

theorem enough (h : Ready A) (hm : m ≤ n) (j : Fin m) :
    High (A (start n+j.val)).C.G
      (2^(m^3 * Fintype.card (Tuple (Lows P A m n)) *
        Fintype.card (Later (Highs A m n) j))) := by
  obtain ⟨u,hu,hh,_,hk⟩ := h (start n+j.val)
  apply (A _).C.graph.any
  rw [Fintype.card_fin]
  apply le_trans _ hk
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul _ (later A hm j hu hh)
  apply Nat.mul_le_mul (Nat.pow_le_pow_left (by have := reach n; omega) _)
  apply labels P A hm (by omega) hu
  intro s hs
  apply hh
  rw [at_rev (show j.val ≤ n by omega)]
  exact (prior hs).trans_le (Nat.le_add_right _ _)

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteProduct -/

/-! One structural digit will route the high coordinate and an arbitrary tuple of masks at all earlier ranks. No low radix is required to be prime. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

abbrev Prior (A : Fleet) (l : ℕ) := ∀ t : Fin l, (A t.val).C.MasksAt
abbrev Packet (A : Fleet) (l : ℕ) := (A l).C.X × Prior A l

variable {A : Fleet}

theorem Ready.cyclic (h : Ready A) (l : ℕ) : IsAddCyclic (Packet A l) := by
  have dis (s t : ℕ) (he : s ≠ t) :
      (Nat.card (A s).C.X).Coprime (Nat.card (A t).C.MasksAt) ∧
      (Nat.card (A s).C.MasksAt).Coprime (Nat.card (A t).C.MasksAt) := by
    have hc := h.disjoint he
    rw [Frame.mass,Frame.mass,Nat.card_prod,Nat.card_prod,Nat.coprime_mul_iff_right,
      Nat.coprime_mul_iff_left (m:=_) (n:=_) (k:=Nat.card (A t).C.MasksAt)] at hc
    exact hc.2
  refine AddGroup.isAddCyclic_prod_iff.mpr ⟨(A l).C.high_cycle,
    Dials.cyclic_pi (Y:=fun t : Fin l => (A t.val).C.MasksAt)
      (fun t => (A t.val).C.mask_cycle)
      (fun i j hij => (dis _ _ (Fin.val_ne_of_ne hij)).2),?_⟩
  unfold Prior
  rw [Nat.card_pi]
  apply Nat.Coprime.prod_right
  intro t _
  exact (dis _ _ t.isLt.ne').1

structure Dial (G : Type) [AddCommGroup G] [Fintype G] where
  base : G
  num : G → Fin (Nat.card G)
  hit : ∀ x, (num x).val • base = x

theorem dial {G : Type} [AddCommGroup G] [Fintype G] (h : IsAddCyclic G) :
    Nonempty (Dial G) := by
  obtain ⟨g,hg⟩ := IsAddCyclic.exists_generator (α:=G)
  choose n hn hx using fun x => Dials.natural g x (hg x)
  exact ⟨⟨g,fun x => ⟨n x,hn x⟩,hx⟩⟩

def Ready.dial (h : Ready A) (l : ℕ) := Classical.choice (Routing.dial (h.cyclic l))

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteRegister -/

/-! Reading the structural digit after dropping seven low bits. Translation by a code difference realizes a prescribed change independent of the initial state. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

namespace Dial
variable {G : Type} [AddCommGroup G] [Fintype G] (d : Dial G)

def read (z : ℤ) : G := (z/128) • d.base
def code (x : G) : ℤ := 128 * (d.num x).val
def width (G : Type) := 128 * (Nat.card G * 1000)

theorem bijective : Function.Bijective d.num := by
  have h : Function.Injective d.num := by
    intro x y he
    rw [← d.hit x,he,d.hit y]
  exact (Fintype.bijective_iff_injective_and_card d.num).mpr
    ⟨h,by rw [Fintype.card_fin,Nat.card_eq_fintype_card]⟩

theorem decode (x : G) : d.read (d.code x) = x := by
  rw [read,code,Int.mul_ediv_cancel_left _ (by decide : (128:ℤ) ≠ 0),natCast_zsmul,d.hit]

theorem move (a : ℤ) (x y : G) :
    d.read (a + (d.code y - d.code x)) = d.read a + (y-x) := by
  rw [read,code,code,← mul_sub,Int.add_mul_ediv_left _ _ (by decide : (128:ℤ) ≠ 0),add_smul,
    sub_smul,natCast_zsmul,natCast_zsmul,d.hit,d.hit,read]

theorem large : 2000 ≤ (width G : ℤ) := by
  have h := Nat.card_pos (α:=G)
  unfold width
  omega

theorem size {x y : G} (h : x ≠ y) :
    128 ≤ |d.code y-d.code x| ∧ 100*(|d.code y-d.code x|+1) < (width G:ℤ) := by
  have hn := Fin.val_ne_of_ne (d.bijective.injective.ne h)
  have := (d.num x).isLt
  have := (d.num y).isLt
  unfold code width
  rw [abs_eq_max_neg]
  omega

theorem code_shift (x : G) (r j : ℕ) (hr : r < 128) :
    d.read ((r:ℤ)+128*((d.num x).val+(Nat.card G:ℤ)*j)) = x := by
  have hh : (r:ℤ)/128 = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [read,Int.add_mul_ediv_left _ _ (by decide : (128:ℤ) ≠ 0),hh,zero_add,
    add_smul,mul_comm (Nat.card G : ℤ),mul_smul,natCast_zsmul,natCast_zsmul,
    natCast_zsmul,d.hit,Nat.card_eq_fintype_card,card_nsmul_eq_zero,smul_zero,add_zero]

end Dial

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteMask -/

/-! Fill all nonparticipating mask addresses with zero. The agreeing ranks in the current batch need no entries. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

variable {S : Set Profile} (P : Plan S) (A : Fleet) {n i : ℕ}

abbrev enabled (n i t : ℕ) := t < start n ∧ i ≤ t ∧ P.atRank t (ask i) ≠ P.p n (ask i)

instance (n i t : ℕ) : Decidable (enabled P n i t) := by unfold enabled; infer_instance

theorem enabled_iff {t : ℕ} (hi : i ≤ n) :
    enabled P n i t ↔
    i ≤ t ∧ t < start n+i ∧ P.atRank t (ask i) ≠ P.p n (ask i) := by
  constructor
  · exact fun h => ⟨h.2.1,by have := h.1; omega,h.2.2⟩
  rintro ⟨h₁,h₂,h₃⟩
  refine ⟨?_,h₁,h₃⟩
  by_contra! hf
  have he : P.atRank t = P.p n :=
    (congrArg P.atRank (Nat.add_sub_of_le hf)).symm.trans (P.same (by omega))
  exact h₃ (congrFun he _)

def here {t : ℕ} (h : enabled P n i t) : Active P n i := ⟨⟨t,h.1⟩,h.2⟩

def extend (v : Label P A n i) (t : ℕ) : (A t).C.MasksAt :=
  if h : enabled P n i t then Pi.single (slot h.2.1) (v.2 (here P h)) else 0

def packet (x : (A (start n+i)).C.X) (v : Label P A n i) : Packet A (start n+i) :=
  (x,fun t => extend P A v t.val)

theorem extend_zero {t : ℕ} (h : ¬enabled P n i t) (v : Label P A n i) :
    extend P A v t = 0 := dite_eq_right h

theorem inserted {t : ℕ} (h : enabled P n i t) (v : Label P A n i) :
    extend P A v t (slot h.2.1) = v.2 (here P h) := by
  rw [extend,dite_eq_left h]
  exact Pi.single_eq_same (slot h.2.1) _

theorem other {t : ℕ} {j : Slot t} (h : j.val ≠ i) (v : Label P A n i) :
    extend P A v t j = 0 := by
  rw [extend]
  split
  · exact Pi.single_eq_of_ne (show j ≠ slot ‹enabled P n i t›.2.1 from
      fun e => h (congrArg Fin.val e)) _
  rfl

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteLow -/

/-! The low component is independent of the diagram size. It changes by one modulo five for either type. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

def broad (i : ℕ) := 1000*q i
def spacing (i : ℕ) (a : Bool) : ℕ := 100 * (if a then broad i else 1)
def base (i : ℕ) (a : Bool) (b : ZMod (q i)) : ℤ :=
  (spacing i a:ℤ)*b.val
def shift (i : ℕ) (a : Bool) (b c : ZMod (q i)) : ℤ :=
  1 + (base i a c - base i a b)

def V (i : ℕ) := 100000 * (broad i * q i)

theorem margin (i : ℕ) : 10 ≤ (broad i:ℤ) ∧ 1000*(broad i:ℤ) ≤ V i := by
  have h := lower i
  have h' := Nat.le_mul_of_pos_right (broad i) (by omega : 0 < q i)
  unfold V
  constructor
  · unfold broad; omega
  omega

theorem v_large (i : ℕ) : q i ≤ V i := by
  have h := (margin i).2
  unfold broad at h
  omega

theorem v_pos (i : ℕ) : 0 < V i := (NeZero.pos _).trans_le (v_large i)

theorem phase (i : ℕ) (a : Bool) (b c : ZMod (q i)) :
    (shift i a b c : ZMod 5) = 1 := by
  have h : (100 : ZMod 5) = 0 := by decide
  simp [shift,base,spacing,h]

theorem distance {i : ℕ} (a : Bool) {b c : ZMod (q i)} (h : b.val ≠ c.val) :
    (spacing i a:ℤ)-1 ≤ |shift i a b c| ∧
    |shift i a b c| ≤ (spacing i a:ℤ)*q i + 1 := by
  have hq := b.val_lt
  have hr := c.val_lt
  have hh : (1:ℤ) ≤ |(c.val:ℤ)-b.val| := by rw [abs_eq_max_neg]; omega
  have hd : |(c.val:ℤ)-b.val| ≤ q i := by rw [abs_eq_max_neg]; omega
  have hs : (0:ℤ) ≤ spacing i a := by positivity
  have hu : (spacing i a:ℤ) ≤ |base i a c-base i a b| ∧
      |base i a c-base i a b| ≤ (spacing i a:ℤ)*q i := by
    rw [base,base,← mul_sub,abs_mul,abs_of_nonneg hs]
    exact ⟨le_mul_of_one_le_right hs hh,mul_le_mul_of_nonneg_left hd hs⟩
  unfold shift
  simp only [abs_eq_max_neg] at hu ⊢
  omega

theorem safe {i : ℕ} (a : Bool) {b c : ZMod (q i)} (h : b.val ≠ c.val) :
    100*(|shift i a b c|+1) < (V i : ℤ) ∧
    (if a then 20*(broad i:ℤ)+1 < |shift i a b c|
      else 20*1+1 < |shift i a b c| ∧ |shift i a b c|+1 ≤ broad i) := by
  have hd := distance a h
  have hm := margin i
  have hb : (broad i:ℤ) = 1000*(q i:ℤ) := by simp [broad]
  have hx := lower i
  have hv : (V i:ℤ) = 100000 * ((broad i:ℤ) * q i) := by simp [V]
  have hw : (0:ℤ) < (broad i:ℤ) * q i := by
    have : 0 < broad i := by omega
    have : 0 < q i := by omega
    positivity
  cases a <;> simp only [spacing,Bool.false_eq_true,↓reduceIte,Nat.cast_mul,Nat.cast_ofNat,
    mul_one,mul_assoc] at hd ⊢ <;> omega

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteHop -/

/-! An integer record from each pair of arcs. D is the place value immediately before the low digit at the rank. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

variable {S : Set Profile} {P : Plan S} {A : Fleet}

def Q (A : Fleet) (t : ℕ) := Dial.width (Packet A t)

structure Hop (P : Plan S) (A : Fleet) where
  n : ℕ
  i : ℕ
  lt : i < n
  x : (A (start n+i)).C.X
  y : (A (start n+i)).C.X
  v : Label P A n i
  w : Label P A n i
  edge : (A (start n+i)).C.G x y
  link : side P A n i v w

namespace Hop
variable (r : Hop P A)

abbrev l := start r.n + r.i
abbrev a := P.p r.n (ask r.i)

theorem before : r.i < r.l := by
  have := r.lt
  have := reach r.n
  unfold l; omega

def low := shift r.i r.a r.v.1 r.w.1
def src : Packet A r.l := packet P A r.x r.v
def dst : Packet A r.l := packet P A r.y r.w
def high (h : Ready A) := (h.dial r.l).code r.dst - (h.dial r.l).code r.src

theorem valid_low : 100*(|r.low|+1) < (V r.i:ℤ) ∧
    (if r.a then 20*(broad r.i:ℤ)+1 < |r.low|
      else 20*1+1 < |r.low| ∧ |r.low|+1 ≤ broad r.i) :=
  safe r.a (unequal P A r.n r.i r.link)

theorem valid_high (h : Ready A) : 128 ≤ |r.high h| ∧
    100*(|r.high h|+1) < (Q A r.l:ℤ) := by
  apply (h.dial r.l).size
  intro he
  have hxy : r.x = r.y := congrArg Prod.fst he
  exact (A r.l).C.loopless _ (hxy ▸ r.edge)

def record (h : Ready A) (D : ℕ → ℕ) : Record :=
  ⟨(D r.i:ℤ) * r.low + D r.l * ((V r.l:ℤ) * r.high h),r.i,r.l,r.a,r.before⟩

end Hop

def archive (P : Plan S) (h : Ready A) (D : ℕ → ℕ) : Archive :=
  ⟨ask,Set.range (fun r : Hop P A => r.record h D)⟩

theorem repeated (h : Ready A) (D : ℕ → ℕ) : (archive P h D).Repeats := repeats

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteDiagram -/

/-! Exact simultaneous realization for all finite diagrams, including the arbitrary prescribed profile and every update in its labelled graph. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Function
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) (D : ℕ → ℕ)
    {m n : ℕ}

def term (n i : ℕ) (x : (A (start n+i)).C.X) (v : Label P A n i) : ℤ :=
  D i * base i (P.p n (ask i)) v.1 +
    D (start n+i) * ((V (start n+i):ℤ) * (h.dial (start n+i)).code (packet P A x v))

def table (x : Tuple (Highs A m n)) (v : Tuple (Lows P A m n)) : ℤ :=
  ∑ i : Fin m, term P h D n i.val (x i) (v i)

theorem one_term (x : Tuple (Highs A m n)) (v : Tuple (Lows P A m n)) (j : Fin m)
    (y : Highs A m n j) (w : Lows P A m n j) :
    table P h D (update x j y) (update v j w) - table P h D x v =
    term P h D n j.val y w - term P h D n j.val (x j) (v j) := by
  unfold table
  rw [← sum_sub_distrib,sum_eq_single j]
  · rw [update_self,update_self]
  · intro i _ hi
    rw [update_of_ne hi,update_of_ne hi,sub_self]
  simp

theorem lag (r : Hop P A) :
    (r.record h D).d = D r.i +
      (term P h D r.n r.i r.y r.w - term P h D r.n r.i r.x r.v) := by
  simp only [Hop.record,Hop.low,shift,Hop.high,Hop.l,Hop.a,Hop.src,Hop.dst,term]
  ring

theorem available (p : Profile) (hp : p ∈ S) : Available (archive P h D) D η p := by
  intro m _
  obtain ⟨n,hn,hp'⟩ := P.visits m p hp
  refine ⟨{ A := Highs A m n
            B := Lows P A m n
            high := fun i => (A (start n+i.val)).C.G
            aux := fun i => side P A n i.val
            label := table P h D
            size := enough P A h hn
            thin := fun i => ratio P A n i.val
            realize := ?_ }⟩
  intro x v i y w e a
  let r : Hop P A := ⟨n,i.val,i.isLt.trans_le hn,x i,y,v i,w,e,a⟩
  refine ⟨r.record h D,⟨r,rfl⟩,rfl,hp' _ i.isLt,?_⟩
  rw [one_term]
  exact lag P h D r

end Katznelson.Routing
end
end

/-! ## Katznelson.GrayGrid -/

/-! Finite rectangular enumeration. At a rollover the lower digit returns from its last occurrence to its first. -/
section
noncomputable section
namespace Katznelson.Gray
open Finset Carry

variable {m n : ℕ}

def pair (a : Fin (m*n)) : Fin m × Fin n := finProdFinEquiv.symm a

theorem value (a : Fin (m*n)) : a.val = (pair a).2.val+n*(pair a).1.val := by
  have h := finProdFinEquiv_apply_val (pair a)
  rw [pair,Equiv.apply_symm_apply] at h
  exact h

theorem corners {a b : Fin (m*n)} (ha : a.val+1 = m*n) (hb : b.val = 0) :
    (pair a).1.val+1 = m ∧ (pair a).2.val+1 = n ∧
    (pair b).1.val = 0 ∧ (pair b).2.val = 0 := by
  have h := (pair a).1.isLt
  have h' := (pair a).2.isLt
  have h₁ := Nat.mul_le_mul_left n (show (pair a).1.val+1 ≤ m from h)
  have h₂ := value a
  have h₃ := value b
  have h₄ : (pair b).1.val ≤ n*(pair b).1.val := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.mul_add,mul_one,mul_comm n m] at h₁
  have h₅ : (pair a).1.val+1 = m := by
    by_contra hn
    have h₆ := Nat.mul_le_mul_left n (show (pair a).1.val+2 ≤ m by omega)
    rw [Nat.mul_add,mul_comm n m] at h₆
    omega
  omega

theorem next {a b : Fin (m*n)} (h : a.val+1 = b.val) :
    ((pair a).1 = (pair b).1 ∧ (pair a).2.val+1 = (pair b).2.val) ∨
    ((pair a).1.val+1 = (pair b).1.val ∧ (pair a).2.val+1 = n ∧ (pair b).2.val = 0) := by
  have h₁ := value a
  have h₂ := value b
  have h₃ := (pair a).2.isLt
  have h₄ := (pair b).2.isLt
  rcases lt_trichotomy (pair a).1.val (pair b).1.val with h₅|h₅|h₅
  · right
    have h₆ := Nat.mul_le_mul_left n (show (pair a).1.val+1 ≤ (pair b).1.val from h₅)
    rw [Nat.mul_add,mul_one] at h₆
    by_cases he : (pair a).1.val+1 = (pair b).1.val
    · omega
    have h₇ := Nat.mul_le_mul_left n (show (pair a).1.val+2 ≤ (pair b).1.val by omega)
    rw [Nat.mul_add] at h₇
    omega
  · exact Or.inl ⟨Fin.ext h₅,by rw [h₅] at h₁; omega⟩
  have h₆ := Nat.mul_le_mul_left n (show (pair b).1.val+1 ≤ (pair a).1.val from h₅)
  rw [Nat.mul_add,mul_one] at h₆
  omega

end Katznelson.Gray
end
end

/-! ## Katznelson.GrayLine -/

/-! A reflected one-coordinate walk and a uniform enumeration with an explicit independent residue. -/
section
noncomputable section
namespace Katznelson.Gray
open Finset Carry

def bend (a : Fin 22) : ZMod 11 × Bool :=
  if a.val < 11 then (a.val,false) else (((21-a.val:ℕ):ZMod 11),true)

theorem bend_injective : Function.Injective bend := by
  intro a b h
  have hv (u : Fin 22) :
      ((bend u).1.val = u.val ∧ (bend u).2 = false) ∨
      ((bend u).1.val = 21-u.val ∧ (bend u).2 = true) := by
    unfold bend
    split
    · exact .inl ⟨ZMod.val_natCast_of_lt (by omega),rfl⟩
    exact .inr ⟨ZMod.val_natCast_of_lt (by omega),rfl⟩
  have ha := hv a
  rw [h] at ha
  have hb := hv b
  exact Fin.ext (by rcases ha with ⟨_,ha⟩|⟨_,ha⟩ <;>
    rcases hb with ⟨_,hb⟩|⟨_,hb⟩ <;> first | omega | simp_all)

def fold : Fin 22 ≃ ZMod 11 × Bool :=
  Equiv.ofBijective bend ((Fintype.bijective_iff_injective_and_card bend).mpr
    ⟨bend_injective,by simp [ZMod.card]⟩)

theorem fold_ends {a b : Fin 22} (ha : a.val+1=22) (hb : b.val=0) :
    (fold a).1 = (fold b).1 := by
  have h₁ : a = 21 := Fin.ext (by change a.val=21; omega)
  have h₂ : b = 0 := Fin.ext hb
  rw [h₁,h₂]
  rfl

structure Order (I : Type) where
  n : ℕ
  pos : 0 < n
  R : Type
  [fin : Fintype R]
  [ne : Nonempty R]
  read : Fin n ≃ (I → ZMod 11) × R
  wrap : ∀ a b, a.val+1 = n → b.val = 0 → (read a).1 = (read b).1
  step : ∀ a b, a.val+1 = b.val → ∀ i j,
      (read a).1 i ≠ (read b).1 i → (read a).1 j ≠ (read b).1 j → i = j

attribute [instance] Order.fin Order.ne

end Katznelson.Gray
end
end

/-! ## Katznelson.GrayMore -/

/-! Inductive step of the reflected enumeration. The old coordinates match exactly whenever the new coordinate advances. -/
section
noncomputable section
namespace Katznelson.Gray
open Finset Carry

namespace Order
variable {I : Type} (d : Order I)

def add : Fin (22*d.n) ≃ (Option I → ZMod 11) × (Bool × d.R) :=
  finProdFinEquiv.symm.trans (((fold.prodCongr d.read).trans
    (Equiv.prodProdProdComm _ _ _ _)).trans
      ((Equiv.piOptionEquivProd (β:=fun _ => ZMod 11)).symm.prodCongr (Equiv.refl _)))

def more : Order (Option I) where
  n := 22*d.n
  pos := Nat.mul_pos (by decide) d.pos
  R := Bool × d.R
  read := d.add
  wrap := by
    intro a b ha hb
    obtain ⟨h₁,h₂,h₃,h₄⟩ := corners ha hb
    funext j
    cases j with
    | none => exact fold_ends h₁ h₃
    | some i => exact congrFun (d.wrap _ _ h₂ h₄) i
  step := by
    intro a b h i j hi hj
    rcases Gray.next h with ⟨he,hs⟩|⟨_,ha,hb⟩
    · have h₀ : (d.add a).1 none = (d.add b).1 none :=
        congrArg (fun z => (fold z).1) he
      cases i with
      | none => contradiction
      | some i =>
        cases j with
        | none => contradiction
        | some j => exact congrArg some (d.step _ _ hs i j hi hj)
    have h₁ (k : I) : (d.add a).1 (some k) = (d.add b).1 (some k) :=
      congrFun (d.wrap _ _ ha hb) k
    cases i <;> cases j <;> first | rfl | exact (hi (h₁ _)).elim | exact (hj (h₁ _)).elim

end Order

end Katznelson.Gray
end
end

/-! ## Katznelson.GrayAll -/

/-! Uniform carry-tag order with one possible coordinate change per step, for any finite index set. -/
section
noncomputable section
namespace Katznelson.Gray
open Finset Carry

def Order.transport {I J : Type} (d : Order I) (e : I ≃ J) : Order J where
  n := d.n
  pos := d.pos
  R := d.R
  read := d.read.trans ((e.arrowCongr (Equiv.refl _)).prodCongr (Equiv.refl _))
  wrap := by
    intro a b ha hb
    exact congrArg (e.arrowCongr (Equiv.refl _)) (d.wrap a b ha hb)
  step := by
    intro a b h i j hi hj
    exact e.symm.injective (d.step a b h _ _ hi hj)

def emptyOrder : Order PEmpty where
  n := 1
  pos := by decide
  R := Unit
  read := { toFun := fun _ => (0,())
            invFun := fun _ => 0
            left_inv := fun _ => Subsingleton.elim _ _
            right_inv := by
              intro u
              exact Prod.ext (funext fun i => i.elim) (Subsingleton.elim _ _) }
  wrap := fun _ _ _ _ => funext fun i => i.elim
  step := by intro _ _ _ i; exact i.elim

theorem construct (I : Type) [Fintype I] : Nonempty (Order I) := by
  exact Fintype.induction_empty_option (P:=fun T _ => Nonempty (Order T))
    (fun _ _ _ e h => ⟨h.some.transport e⟩) ⟨emptyOrder⟩
    (fun _ _ h => ⟨h.some.more⟩) I

def key := Classical.choice (construct (Zone × Slot))

def address : Fin key.n ≃ Tags × key.R :=
  key.read.trans ((Equiv.curry Zone Slot (ZMod 11)).prodCongr (Equiv.refl _))

theorem ends (a b : Fin key.n) (ha : a.val+1=key.n) (hb : b.val=0) :
    (address a).1 = (address b).1 :=
  congrArg (Equiv.curry Zone Slot (ZMod 11)) (key.wrap _ _ ha hb)

theorem jump (a b : Fin key.n) (h : a.val+1 = b.val) (z : Zone) :
    (ink ((address b).1 z - (address a).1 z)).card ≤ 1 := by
  rw [card_le_one]
  intro i hi j hj
  simp only [mem_ink, Pi.sub_apply, sub_ne_zero] at hi hj
  exact congrArg Prod.snd (key.step a b h (z,i) (z,j) hi.symm hj.symm)

end Katznelson.Gray
end
end

/-! ## Katznelson.GrayDigit -/

/-! The whole randomizing digit: exact Cartesian product of arbitrary independent noise and all tags, with constant multiplicity. Padding keeps even a tiny table above the carry-test threshold. -/
section
noncomputable section
namespace Katznelson.Gray
open Finset Carry

variable (X : Type) [Fintype X]

def radix := Fintype.card (X × Fin 101) * key.n

def grid : Fin (radix X) ≃ (X × Fin 101) × Tags × key.R :=
  finProdFinEquiv.symm.trans ((Fintype.equivFin (X × Fin 101)).symm.prodCongr address)

variable [Nonempty X]

theorem big : 100 < (radix X : ℤ) := by
  have h := key.pos
  have h₁ := Fintype.card_pos (α:=X)
  have h₂ := Nat.le_mul_of_pos_right (Fintype.card (X × Fin 101)) h
  rw [Fintype.card_prod,Fintype.card_fin] at h₂
  unfold radix
  rw [Fintype.card_prod,Fintype.card_fin]
  omega

def digit (i : ℤ) : Fin (radix X) :=
  if h : i.toNat < radix X then ⟨i.toNat,h⟩ else ⟨0,by have := big X; omega⟩

theorem repr {i : ℤ} (ha : 0 ≤ i) (hb : i < radix X) :
    ((digit X i).val:ℤ) = i := by
  rw [digit,dite_eq_left (by omega : i.toNat < radix X)]
  exact Int.toNat_of_nonneg ha

theorem inverse (j : Fin (radix X)) : digit X j.val = j :=
  Fin.ext (by exact_mod_cast repr X (i:=j.val) (by omega) (by omega))

def data (i : ℤ) : X := (grid X (digit X i)).1.1
def mark (i : ℤ) : Tags := (grid X (digit X i)).2.1

theorem quiet : Quiet (radix X) (mark X) := by
  have h := big X
  apply quiet_extra
  · have h₀ := repr X (i:=0) le_rfl (by omega)
    have h₁ := repr X (i:=(radix X:ℤ)-1) (by omega) (by omega)
    obtain ⟨_,ha,_,hb⟩ := corners (m:=Fintype.card (X × Fin 101)) (n:=key.n)
      (a:=digit X ((radix X:ℤ)-1)) (b:=digit X 0) (show _ = radix X by omega) (by omega)
    exact ends _ _ ha hb
  intro i hi hi' z
  have ha := repr X hi (by omega)
  have hb := repr X (i:=i+1) (by omega) hi'
  rcases Gray.next (m:=Fintype.card (X × Fin 101)) (n:=key.n)
      (a:=digit X i) (b:=digit X (i+1)) (by omega) with ⟨_,hs⟩|⟨_,he,hf⟩
  · exact jump _ _ hs z
  have hg : mark X i = mark X (i+1) := ends _ _ he hf
  simp [hg,ink]

end Katznelson.Gray
end
end

/-! ## Katznelson.CarryJoin -/

/-! Grouped digits. Follow records exact increments even inside a prefix, where higher digits may also be moving. -/
section
noncomputable section
namespace Katznelson.Carry
open Finset

def extent : List Place → ℤ
  | [] => 1
  | d::l => d.q * extent l

def Follow : List Place → ℤ → ℤ → Prop
  | [],_,_ => True
  | d::l,a,b => b%d.q = a%d.q+d.c ∧ Follow l (a/d.q) (b/d.q)

variable (l s : List Place)

theorem direct_for {a b : ℤ} (e : b = a+displacement l) (h : Direct l a) : Follow l a b := by
  induction l generalizing a b with
  | nil => trivial
  | cons d l ih =>
    rw [e,Follow]
    rw [Direct] at h
    exact ⟨h.1,ih h.2.1 h.2.2⟩

theorem span_add : extent (l++s) = extent l * extent s := by
  induction l with
  | nil => simp [extent]
  | cons d l ih => rw [List.cons_append,extent,ih,extent,mul_assoc]

theorem shift_add : displacement (l++s) = displacement l + extent l * displacement s := by
  induction l with
  | nil => simp [extent,displacement]
  | cons d l ih =>
    rw [List.cons_append,displacement,ih,displacement,extent]
    ring

theorem price_add (a : ℤ) : total (l++s) a = total l a + total s (a/extent l) := by
  induction l generalizing a with
  | nil => simp [extent,total]
  | cons d l ih =>
    rw [List.cons_append,total,ih,total,extent,Int.ediv_ediv_of_nonneg d.pos.le,add_assoc]

theorem follow_add {a b : ℤ} (h : Follow (l++s) a b) :
    Follow l a b ∧ Follow s (a/extent l) (b/extent l) := by
  induction l generalizing a b with
  | nil => simpa [Follow,extent] using h
  | cons d l ih =>
    rw [List.cons_append,Follow] at h
    obtain ⟨hu,hv⟩ := ih h.2
    rw [Follow,extent]
    rw [Int.ediv_ediv_of_nonneg d.pos.le,Int.ediv_ediv_of_nonneg d.pos.le] at hv
    exact ⟨⟨h.1,hu⟩,hv⟩

def concat (A : ℕ → List Place) : ℕ → List Place
  | 0 => []
  | n+1 => concat A n ++ A n

theorem follow_rank {A : ℕ → List Place} {a b : ℤ} {n : ℕ} (h : Follow (concat A n) a b)
    {t : ℕ} (ht : t < n) :
    Follow (A t) (a/extent (concat A t)) (b/extent (concat A t)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [concat] at h
    obtain ⟨h₁,h₂⟩ := follow_add _ _ h
    by_cases he : t = n
    · subst t; exact h₂
    exact ih h₁ (by omega)

end Katznelson.Carry
end
end

/-! ## Katznelson.RouteRadix -/

/-! Place values and the three unsigned digits per rank, independent of the chosen records. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

variable {A : Fleet}

/-- The free slot in each rank; all moving slots are already fixed. -/
structure Deck where
  F : ℕ → ℕ
  long : ∀ i, 100 < (F i:ℤ)
  mark : ℕ → ℤ → Carry.Tags
  slow : ∀ i, Carry.Quiet (F i) (mark i)

structure Digits where
  w : ℕ → ℤ
  x : ℕ → ℤ
  d : ℕ → ℤ

theorem q_large (A : Fleet) (i : ℕ) : 2000 ≤ (Q A i:ℤ) :=
  Dial.large (G:=Packet A i)

theorem q_pos (A : Fleet) (i : ℕ) : 0 < Q A i := by have := q_large A i; omega

namespace Deck
variable (E : Deck) (A : Fleet)

theorem positive (i : ℕ) : 0 < E.F i := by have := E.long i; omega

def D : ℕ → ℕ
  | 0 => 1
  | t+1 => D t * (V t * (Q A t * E.F t))

def splitAt (t : ℕ) := E.D A t * V t
def endAt (t : ℕ) := E.splitAt A t * Q A t

theorem next (t : ℕ) : E.D A (t+1) = E.endAt A t * E.F t := by
  rw [D,endAt,splitAt]; ring

theorem pos (t : ℕ) : 0 < E.D A t := by
  induction t with
  | zero => exact Nat.zero_lt_one
  | succ t ih =>
    rw [D]
    exact Nat.mul_pos ih (Nat.mul_pos (v_pos t) (Nat.mul_pos (q_pos A t) (E.positive t)))

def digits (a : ℤ) : Digits :=
  ⟨fun t => Limit.raw (E.D A t) (V t) a,
    fun t => Limit.raw (E.splitAt A t) (Q A t) a,
    fun t => Limit.raw (E.endAt A t) (E.F t) a⟩

theorem split (a : ℤ) (t : ℕ) :
    a / (E.D A t:ℤ) / V t = a / (E.splitAt A t:ℤ) ∧
    a / (E.splitAt A t:ℤ) / Q A t = a / (E.endAt A t:ℤ) := by
  simp only [splitAt,endAt,Nat.cast_mul]
  exact ⟨Int.ediv_ediv_of_nonneg (by positivity),Int.ediv_ediv_of_nonneg (by positivity)⟩

end Deck

variable {S : Set Profile} (P : Plan S) (A : Fleet) (E : Deck)

def ink (z : Digits) (t : ℕ) : Carry.Tags :=
  Carry.lowTag (V t) 1 (broad t) (z.w t) +
    (Carry.highTag (Q A t) (P.answer t) (z.x t) + E.mark t (z.d t))

def stamps (n : ℕ) (z : Digits) : Carry.Tags := ∑ t ∈ range n, ink P A E z t

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteLine -/

/-! A line of signed commands. The ticket, radices and marks at a place are fixed; only the increment and the two optional keys vary. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Carry
variable {S : Set Profile} {P : Plan S} {A : Fleet}

structure Rail (P : Plan S) (A : Fleet) (t : ℕ) where
  w : Place
  x : Place
  wq : w.q = V t
  xq : x.q = Q A t
  wf : w.f = lowTag (V t) 1 (broad t)
  xf : x.f = highTag (Q A t) (P.answer t)

abbrev Lineup (P : Plan S) (A : Fleet) := ∀ t, Rail P A t

namespace Rail
variable {t : ℕ} (r : Rail P A t) (E : Deck)

def chunk := [r.w,r.x,idle _ _ (E.long t) (E.slow t)]
def keys := r.w.key.toList ++ r.x.key.toList
def delta := r.w.c + (V t:ℤ) * r.x.c

theorem rad : extent (r.chunk E) = (V t:ℤ) * (Q A t * (E.F t:ℤ)) := by
  simp only [chunk,idle,extent,r.wq,r.xq,mul_one]

theorem amount : displacement (r.chunk E) = r.delta := by
  simp only [chunk,idle,displacement,r.wq,mul_zero,add_zero,delta]

theorem note : (r.chunk E).filterMap Place.key = r.keys := by
  simp [chunk,idle,keys,List.filterMap_cons]
  cases r.w.key <;> cases r.x.key <;> simp

theorem charge (a : ℤ) : Carry.total (r.chunk E) (a/(E.D A t:ℤ)) =
    Routing.ink P A E (E.digits A a) t := by
  simp only [chunk,Carry.total,idle,r.wq,r.xq,r.wf,r.xf,(E.split A a t).1,
    (E.split A a t).2,add_zero]
  rfl

theorem trace {a b : ℤ}
    (h : Follow (r.chunk E) (a/(E.D A t:ℤ)) (b/(E.D A t:ℤ))) :
    (E.digits A b).w t = (E.digits A a).w t + r.w.c ∧
    (E.digits A b).x t = (E.digits A a).x t + r.x.c ∧
    (E.digits A b).d t = (E.digits A a).d t := by
  simp only [chunk,Follow,idle,r.wq,r.xq,(E.split A a t).1,(E.split A b t).1,
    (E.split A a t).2,(E.split A b t).2,add_zero,and_true] at h
  exact h

end Rail

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteTape -/

/-! Adding the digits back together: the place values, the displacement and the tags satisfy exact finite sum identities. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Carry
variable {S : Set Profile} {P : Plan S} {A : Fleet}

namespace Lineup
variable (u : Lineup P A) (E : Deck)

def tape := concat (fun t => (u t).chunk E)

theorem length (n : ℕ) : extent (u.tape E n) = E.D A n := by
  induction n with
  | zero => simp [tape,concat,extent,Deck.D]
  | succ n ih =>
    change extent (u.tape E n ++ (u n).chunk E) = _
    rw [span_add,ih,Rail.rad,Deck.D]
    push_cast
    rfl

theorem distance (n : ℕ) : displacement (u.tape E n) =
    ∑ t ∈ range n, (E.D A t:ℤ) * (u t).delta := by
  induction n with
  | zero => simp [tape,concat,displacement]
  | succ n ih =>
    change displacement (u.tape E n ++ (u n).chunk E) = _
    rw [shift_add,ih,u.length,Rail.amount,sum_range_succ]

theorem labels (n : ℕ) (a : ℤ) :
    Carry.total (u.tape E n) a = stamps P A E n (E.digits A a) := by
  induction n with
  | zero => simp [tape,concat,Carry.total,stamps]
  | succ n ih =>
    change Carry.total (u.tape E n ++ (u n).chunk E) a = _
    rw [price_add,ih,u.length,Rail.charge,stamps,stamps,sum_range_succ]

theorem count (n : ℕ) (z : Zone) :
    ((u.tape E n).filterMap Place.key).count z =
      ∑ t ∈ range n, (u t).keys.count z := by
  induction n with
  | zero => simp [tape,concat]
  | succ n ih =>
    change ((u.tape E n ++ (u n).chunk E).filterMap Place.key).count z = _
    rw [List.filterMap_append,List.count_append,ih,Rail.note,sum_range_succ]

theorem exact_digits {n : ℕ} {a b : ℤ} (he : b = a + displacement (u.tape E n))
    (h : Direct (u.tape E n) a) (t : ℕ) (ht : t < n) :
    (E.digits A b).w t = (E.digits A a).w t + (u t).w.c ∧
    (E.digits A b).x t = (E.digits A a).x t + (u t).x.c ∧
    (E.digits A b).d t = (E.digits A a).d t := by
  have v := follow_rank (A:=fun t => (u t).chunk E) (direct_for _ he h) ht
  apply (u t).trace
  rw [← u.length E t]
  exact v

end Lineup

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteKeys -/

/-! Attach the two signed coefficients to their designated places, leaving every other digit idle. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Carry
variable {S : Set Profile} {P : Plan S} {A : Fleet}

namespace Hop
variable (r : Hop P A) (h : Ready A)

theorem answer : P.answer r.l = r.a := P.bit r.lt.le

def signed (b : Bool) (c : ℤ) := if b then -c else c

theorem abs_signed (b : Bool) (c : ℤ) : |signed b c| = |c| := by
  cases b <;> simp [signed]

def left (b : Bool) : Place :=
  Carry.low (V r.i) 1 (broad r.i) (signed b r.low) r.a
    (by decide) (by simpa using (margin r.i).1) (margin r.i).2
    (by rw [abs_signed]; exact r.valid_low.1)
    (by rw [abs_signed]; exact r.valid_low.2)

def right (b : Bool) : Place :=
  Carry.high (Q A r.l) (signed b (r.high h)) r.a
    (by rw [abs_signed]; exact (r.valid_high h).1)
    (by rw [abs_signed]; exact (r.valid_high h).2)

def asleep (t : ℕ) : Place :=
  idle (V t) _ (by have := margin t; omega)
    (quiet_low (by decide : (0:ℤ) < 1) (by have := margin t; omega) (margin t).2)

def hidden (P : Plan S) (A : Fleet) (t : ℕ) : Place :=
  idle (Q A t) _ (by have := q_large A t; omega)
    (quiet_high (q_large A t) (P.answer t))

def line (b : Bool) : Lineup P A := fun t =>
  { w := if t = r.i then r.left b else asleep t
    x := if t = r.l then r.right h b else hidden P A t
    wq := by split <;> first | subst t; rfl | rfl
    xq := by split <;> first | subst t; rfl | rfl
    wf := by split <;> first | subst t; rfl | rfl
    xf := by split; · subst t; rw [r.answer]; rfl
             rfl }

end Hop

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteSigned -/

/-! Exact count of each of the two designated keys, and the resulting integer sum, for a single move in either direction. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Carry
variable {S : Set Profile} {P : Plan S} {A : Fleet}

namespace Hop
variable (r : Hop P A) (h : Ready A)

variable (b : Bool)

theorem wc (t : ℕ) : (r.line h b t).w.c = if t = r.i then signed b r.low else 0 := by
  by_cases he : t = r.i <;> simp [line,he,left,asleep,Carry.low,idle]

theorem xc (t : ℕ) : (r.line h b t).x.c = if t = r.l then signed b (r.high h) else 0 := by
  by_cases he : t = r.l <;> simp [line,he,right,hidden,Carry.high,idle]

theorem occurrence (t : ℕ) (z : Zone) :
    (r.line h b t).keys.count z =
    (if t = r.i then [(false,r.a)].count z else 0) +
      (if t = r.l then [(true,r.a)].count z else 0) := by
  rw [Rail.keys,List.count_append]
  congr 1
  · by_cases he : t = r.i <;> simp [line,he,left,asleep,Carry.low,idle]
  by_cases he : t = r.l <;> simp [line,he,right,hidden,Carry.high,idle]

theorem tally (E : Deck) {n : ℕ} (hr : r.l < n) (z : Zone) :
    (((r.line h b).tape E n).filterMap Place.key).count z =
      [(false,r.a),(true,r.a)].count z := by
  have hi := r.before.trans hr
  rw [Lineup.count]
  simp only [r.occurrence h b,sum_add_distrib,sum_ite_eq',mem_range,hr,hi,↓reduceIte]
  exact (List.count_append (l₁:=[(false,r.a)]) (l₂:=[(true,r.a)]) (a:=z)).symm

theorem integral (E : Deck) {n : ℕ} (hr : r.l < n) :
    displacement ((r.line h b).tape E n) = signed b (r.record h (E.D A)).d := by
  have hi := r.before.trans hr
  rw [Lineup.distance]
  simp only [Rail.delta,wc,xc,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',
    mem_range,hr,hi,↓reduceIte,record]
  cases b <;> simp [signed,add_comm]

end Hop

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteDouble -/

/-! Overlay a forward record and a later reversed record on disjoint intervals. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Carry
variable {S : Set Profile} {P : Plan S} {A : Fleet}

namespace Hop
variable (r : Hop P A) (h : Ready A)

variable (s : Hop P A)

def both : Lineup P A :=
  fun t => if t ≤ r.l then r.line h false t else s.line h true t

theorem both_w (e : r.l < s.i) (t : ℕ) : (r.both h s t).w.c =
    (if t = r.i then r.low else 0) - (if t = s.i then s.low else 0) := by
  have := r.before
  rw [both]
  split
  · rw [wc,ite_eq_right (show t ≠ s.i by omega),sub_zero]
    rfl
  rw [wc,ite_eq_right (show t ≠ r.i by omega)]
  split <;> simp [signed]

theorem both_x (e : r.l < s.i) (t : ℕ) : (r.both h s t).x.c =
    (if t = r.l then r.high h else 0) - (if t = s.l then s.high h else 0) := by
  have := s.before
  rw [both]
  split
  · rw [xc,ite_eq_right (show t ≠ s.l by omega),sub_zero]
    rfl
  rw [xc,ite_eq_right (show t ≠ r.l by omega)]
  split <;> simp [signed]

theorem double_keys (e : r.l < s.i) (t : ℕ) (z : Zone) :
    (r.both h s t).keys.count z =
      (r.line h false t).keys.count z + (s.line h true t).keys.count z := by
  have hr := r.before
  have hs := s.before
  rw [both]
  split
  · rw [s.occurrence,ite_eq_right (show t ≠ s.i by omega),
      ite_eq_right (show t ≠ s.l by omega),zero_add,add_zero]
  rw [r.occurrence,ite_eq_right (show t ≠ r.i by omega),
    ite_eq_right (show t ≠ r.l by omega),zero_add,zero_add]

theorem ordered (e : r.l < s.i) (hne : r.a ≠ s.a) (E : Deck) {n : ℕ} (hs : s.l < n) :
    Keys (((r.both h s).tape E n).filterMap Place.key) := by
  have hr := (e.trans s.before).trans hs
  right
  apply List.Perm.trans (l₂:=[(false,r.a),(true,r.a)] ++ [(false,s.a),(true,s.a)])
  · apply List.perm_iff_count.mpr
    intro z
    rw [Lineup.count,List.count_append,← r.tally h false E hr,← s.tally h true E hs,
      Lineup.count,Lineup.count,← sum_add_distrib]
    exact sum_congr rfl (fun t _ => r.double_keys h s e t z)
  generalize r.a = a at hne ⊢
  generalize s.a = b at hne ⊢
  cases a <;> cases b <;> first | contradiction | exact List.Perm.refl _ |
    exact List.perm_append_comm

theorem difference (e : r.l < s.i) (E : Deck) {n : ℕ} (hs : s.l < n) :
    displacement ((r.both h s).tape E n) =
      (r.record h (E.D A)).d - (s.record h (E.D A)).d := by
  have hr := (e.trans s.before).trans hs
  have a := r.integral h false E hr
  have b := s.integral h true E hs
  rw [sub_eq_add_neg,← show displacement ((r.line h false).tape E n) =
    (r.record h (E.D A)).d from a,← show displacement ((s.line h true).tape E n) =
      -(s.record h (E.D A)).d from b,Lineup.distance,Lineup.distance,
      Lineup.distance,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  rw [Rail.delta,Rail.delta,Rail.delta,both_w _ _ _ e,both_x _ _ _ e,wc,xc,wc,xc]
  have signmove (p : Prop) [Decidable p] (z : ℤ) :
      (if p then -z else 0) = -(if p then z else 0) := by split <;> simp
  simp only [signed,Bool.false_eq_true,↓reduceIte,signmove]
  ring

end Hop

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteView -/

/-! A finite picture separates high columns, masks and low values. Dummy channels are shut gates. All non-geometric inputs come from the stationary randomizing digits. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette

variable {S : Set Profile} (P : Plan S) (A : Fleet)
abbrev Tops := ∀ t, (A t).C.X
abbrev Masks := ∀ t, (A t).C.MasksAt

def door (t : ℕ) (x : (A t).C.X) (y : (A t).C.MasksAt)
    (a : Bool) (i j : ℕ) : Gate :=
  if hi : i ≤ t then
    if hj : j < q i then
      if P.atRank t (ask i) = a then (shut,1)
      else port ((A t).C.board x y (slot hi)) ⟨j,hj⟩
    else (shut,1)
  else (shut,1)

def scene (w : ℕ → ℤ) (x : Tops A) (y : Masks A) : View where
  gate a i j u := door P A (i+u) (x (i+u)) (y (i+u)) a i j
  P t := (A t).C.P (x t) (y t)
  bad t := (A t).C.bad (x t) (y t)
  w := w

structure Noise (t : ℕ) where
  earlier : Prior A t
  code : Reading.Code
  c : Bool → Spin
  g : Bool → Spin
  h : Bool → ℕ → ℕ → Spin

structure Layout where
  deck : Deck
  noise : ∀ t, ℤ → Noise A t

variable {A}

namespace Layout
variable (F : Layout A) (n : ℕ) (z : Digits)

def atDigit (t : ℕ) := F.noise t (if t < n then z.d t else 0)

def cut : Cut where
  n := n
  B := q
  k := ask
  ρ := P.answer
  p := P.atRank
  fallback := P.p 0
  h a i j u := (F.atDigit n z (i+u)).h a i j
  g a i := (F.atDigit n z i).g a
  c a i := (F.atDigit n z i).c a
  z i := (F.atDigit n z i).code

theorem cut_eq {z z' : Digits} (hd : ∀ t < n, z'.d t = z.d t) :
    F.cut P n z' = F.cut P n z := by
  have he : F.atDigit n z' = F.atDigit n z := by
    funext t
    by_cases h : t < n
    · simp [atDigit,h,hd t h]
    simp [atDigit,h]
  unfold cut
  rw [he]

end Layout

end Katznelson.Routing
end
end

/-! ## Katznelson.RoutePicture -/

/-! Finite names with an explicit backward sum for each mask. Only higher structural digits and higher randomizing digits can affect a given mask. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette
variable {S : Set Profile} (P : Plan S) {A : Fleet}

namespace Layout
variable (F : Layout A) (h : Ready A) (n : ℕ) (z : Digits)

def spill (s : ℕ) (v : Prior A s) : Masks A :=
  fun t => if ht : t < s then v ⟨t,ht⟩ else 0

def current (h : Ready A) (z : Digits) (t : ℕ) := (h.dial t).read (z.x t)

def tops (h : Ready A) (z : Digits) : Tops A :=
  fun t => (current h z t).1

def pour (s : ℕ) : Masks A :=
  spill s (current h z s).2 + spill s (F.noise s (z.d s)).earlier

def masks : Masks A := ∑ s ∈ range n, F.pour h z s

def view := scene P A z.w (tops h z) (F.masks h n z)

def canvas : Canvas where
  cut a := F.cut P n (F.deck.digits A a)
  view a := F.view P h n (F.deck.digits A a)
  carry a := stamps P A F.deck n (F.deck.digits A a)

def digits (a : ℤ) (t : ℕ) : Fin (V t) :=
  ⟨((F.deck.digits A a).w t).toNat,by
    have hv := v_pos t
    exact (show ((a / (F.deck.D A t:ℤ)) % V t).toNat < V t by
      have := Int.emod_lt_of_pos (a / (F.deck.D A t:ℤ)) (show 0 < (V t:ℤ) by omega)
      omega)⟩

def print : Limit.Print V where
  pic := F.canvas P h n
  low := F.digits
  rep a i := Int.toNat_of_nonneg (Int.emod_nonneg _ (by have := v_pos i; omega))

end Layout

namespace Hop
variable {P} (r : Hop P A)

def delta : Masks A :=
  Layout.spill r.l r.dst.2 - Layout.spill r.l r.src.2

theorem delta_eq (t : ℕ) :
    r.delta t = extend P A r.w t - extend P A r.v t := by
  by_cases ht : t < r.l
  · simp only [delta,Pi.sub_apply,Layout.spill,dite_eq_left ht]
    rfl
  have hn : ¬enabled P r.n r.i t := fun h => ht (h.1.trans_le (Nat.le_add_right ..))
  simp only [delta,Pi.sub_apply,Layout.spill,dite_eq_right ht,extend_zero _ _ hn]

end Hop

namespace Layout

end Layout

end Katznelson.Routing
end
end

/-! ## Katznelson.RoutePush -/

/-! Effect of an endpoint move on an arbitrary initial address, not only on the label of the generating vertex. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Carry
variable {S : Set Profile} {P : Plan S} {A : Fleet}

namespace Hop
variable (r : Hop P A) (h : Ready A)

open Layout
variable {z z' : Digits}

theorem current_eq (hx : z'.x r.l = z.x r.l + r.high h) :
    current h z' r.l = current h z r.l + (r.dst-r.src) := by
  rw [current,hx,current,high,Dial.move]

theorem horizontal (hx : z'.x r.l = z.x r.l + r.high h) :
    (A r.l).C.G (tops h z r.l) (tops h z' r.l) := by
  have he : tops h z' r.l = tops h z r.l + (r.y-r.x) :=
    congrArg Prod.fst (r.current_eq h hx)
  have hg := (A r.l).C.cayley _ _ (tops h z r.l-r.x) r.edge
  rw [sub_add_cancel,show tops h z r.l-r.x+r.y = tops h z r.l + (r.y-r.x) by abel] at hg
  rwa [he]

theorem discharge (E : Layout A) (hx : z'.x r.l = z.x r.l + r.high h)
    (hd : z'.d r.l = z.d r.l) :
    E.pour h z' r.l - E.pour h z r.l = r.delta := by
  rw [pour,pour,r.current_eq h hx,hd,add_sub_add_right_eq_sub]
  funext t
  by_cases ht : t < r.l
  · simp only [delta,Pi.sub_apply,spill,dite_eq_left ht,Prod.snd_add,
      Prod.snd_sub,Pi.add_apply,add_sub_cancel_left]
  simp [delta,spill,ht]

theorem release (E : Layout A) {n : ℕ} (hr : r.l < n)
    (hx : ∀ t < n, z'.x t = z.x t + if t = r.l then r.high h else 0)
    (hd : ∀ t < n, z'.d t = z.d t) :
    E.masks h n z' - E.masks h n z = r.delta := by
  rw [Layout.masks, Layout.masks,← sum_sub_distrib,sum_eq_single_of_mem r.l (mem_range.mpr hr)]
  · exact r.discharge h E (by simpa using hx r.l hr) (hd _ hr)
  intro t ht hn
  have ht' := mem_range.mp ht
  rw [pour,pour,current,current,hx _ ht',ite_eq_right hn,add_zero,hd _ ht',sub_self]

variable (s : Hop P A)
theorem release_two (E : Layout A) {n : ℕ} (e : r.l < s.l) (hs : s.l < n)
    (hx : ∀ t < n, z'.x t = z.x t +
      ((if t = r.l then r.high h else 0) - (if t = s.l then s.high h else 0)))
    (hd : ∀ t < n, z'.d t = z.d t) :
    E.masks h n z' - E.masks h n z = r.delta - s.delta := by
  have hr := e.trans hs
  let u : Digits := ⟨z.w,fun t => z.x t + if t = r.l then r.high h else 0,z.d⟩
  have hu : E.masks h n u - E.masks h n z = r.delta :=
    r.release h E hr (fun _ _ => rfl) (fun _ _ => rfl)
  have hv : E.masks h n u - E.masks h n z' = s.delta := by
    refine s.release h E hs ?_ (fun t ht => (hd t ht).symm)
    intro t ht
    dsimp only [u]
    rw [hx _ ht,add_assoc,sub_add_cancel]
  rw [← hu,← hv]
  abel

end Hop

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteSlide -/

/-! One and the same band works at every mask on the segment. The finite graph determines the steps, not the initial address. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

variable {S : Set Profile} {P : Plan S} {A : Fleet}

abbrev SlideAt (A : Fleet) {i t : ℕ} (hi : i ≤ t) (b : Fin (q i))
    (x : (A t).C.X) (y z : (A t).C.MasksAt) :=
  Lift (B:=bands t) (slot hi) b (Palette.modulus (t-i+1)) (A t).C.η
    ((A t).C.board x y) ((A t).C.board x z)

namespace Hop
variable (r : Hop P A)
abbrev active (t : ℕ) := enabled P r.n r.i t

theorem out {t : ℕ} (ht : ¬r.active t) : r.delta t = 0 := by
  rw [delta_eq,extend_zero _ _ ht,extend_zero _ _ ht,sub_self]

theorem turn : ∃ b : Fin (q r.i), ∀ t, ∀ ht : r.active t, ∀ x y z, z-y = r.delta t →
    SlideAt A ht.2.1 b x y z := by
  obtain ⟨⟨_,b,j⟩,he⟩ := r.link
  refine ⟨b,fun t ht x y z h => ?_⟩
  let u := here P ht
  have hv : r.w.2 u = r.v.2 u + step P A r.n r.i u b (j u) :=
    congrFun (congrArg Prod.snd he) u
  rw [r.delta_eq] at h
  apply (A t).C.vertical (v:=j u)
  · have hu := congrFun h (slot ht.2.1)
    rw [Pi.sub_apply,Pi.sub_apply,inserted P A ht,inserted P A ht] at hu
    exact sub_eq_iff_eq_add'.mp (hu.trans (sub_eq_iff_eq_add'.mpr hv))
  intro k hk
  have hn : k.val ≠ r.i := fun e => hk (Fin.ext e)
  have hu := congrFun h k
  rw [Pi.sub_apply,Pi.sub_apply,other P A hn,other P A hn,sub_self] at hu
  exact sub_eq_zero.mp hu

end Hop

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteTilt -/

/-! Oriented mask motions: gates outside the moving channel are fixed, including the dummy gate for the opposite answer. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette
variable {S : Set Profile} {P : Plan S} {A : Fleet}

def Tilt (A : Fleet) {i t : ℕ} (hi : i ≤ t) (b : Fin (q i)) (e : ℤ)
    (x : (A t).C.X) (y z : (A t).C.MasksAt) : Prop :=
  (e = 1 ∧ SlideAt A hi b x y z) ∨ (e = -1 ∧ SlideAt A hi b x z y)

namespace Tilt
variable {i t : ℕ} {hi : i ≤ t} {b : Fin (q i)} {e : ℤ} {x : (A t).C.X}
    {y z : (A t).C.MasksAt} (d : Tilt A hi b e x y z)
include d

theorem stable {a : Bool} {u : ℕ} (hu : u ≠ i ∨ P.atRank t (ask i) = a) (j : ℕ) :
    door P A t x z a u j = door P A t x y a u j := by
  by_cases he : u = i
  · subst u
    simp [door,hu.resolve_left (not_not.mpr rfl)]
  have hs (v : u ≤ t) : slot v ≠ slot hi := fun h => he (congrArg Fin.val h)
  unfold door
  split
  · next h =>
    rcases d with ⟨_,h'⟩ | ⟨_,h'⟩ <;> rw [h'.still _ (hs h)]
  rfl

theorem lateral {a : Bool} (ha : P.atRank t (ask i) ≠ a) {j : ℕ}
    (hj : j < q i) (he : j ≠ b.val) :
    Close (Palette.tolerance i j (t-i))
      (door P A t x z a i j) (door P A t x y a i j) := by
  have hn : (⟨j,hj⟩ : Fin (q i)) ≠ b := fun e => he (congrArg Fin.val e)
  have hp := ((A t).C.pos.trans_le (A t).C.le).le
  have hδ := (A t).C.precision.trans ((fine t).2.2 i hi j hj)
  simp only [door,dite_eq_left hi,dite_eq_left hj,ite_eq_right ha]
  rcases d with ⟨_,h⟩|⟨_,h⟩
  · exact h.action.lateral hp hδ _ hn
  exact close_sym (h.action.lateral hp hδ _ hn)

theorem moving {a : Bool} (ha : P.atRank t (ask i) ≠ a) :
    Close (Palette.tolerance i b.val (t-i))
      (door P A t x z a i b.val) (rotated (t-i) e (door P A t x y a i b.val)) := by
  have hp := ((A t).C.pos.trans_le (A t).C.le).le
  have hδ := (le_max_right _ _).trans_lt
    ((A t).C.precision.trans ((fine t).2.2 i hi b.val b.isLt))
  simp only [door,dite_eq_left hi,dite_eq_left b.isLt,ite_eq_right ha]
  rcases d with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact h.action.turn hp hδ
  exact return_turn (h.action.turn hp hδ)

theorem safe {a : Bool} (ha : P.atRank t (ask i) ≠ a)
    (hf : (door P A t x y a i b.val).1 ≠ full) :
    (A t).C.P x z = (A t).C.P x y ∧
    (A t).C.bad x z = false ∧ (A t).C.bad x y = false := by
  simp only [door,dite_eq_left hi,dite_eq_left b.isLt,ite_eq_right ha] at hf
  rcases d with ⟨_,h⟩|⟨_,h⟩
  · exact h.guarded _ (.inl hf)
  obtain ⟨e,h₁,h₂⟩ := h.guarded (A t).C.E (.inr hf)
  exact ⟨e.symm,h₂,h₁⟩

end Tilt

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteBend -/

/-! One vertical phase segment and its effect on the other answer. The case of an empty product is allowed. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette Layout
variable {S : Set Profile} {P : Plan S} {A : Fleet}

structure Bend (r : Hop P A) (x : Tops A) (y z : Masks A)
    (b : Fin (q r.i)) (e : ℤ) : Prop where
  sign : e = 1 ∨ e = -1
  slide : ∀ t, ∀ ht : r.active t, Tilt A ht.2.1 b e (x t) (y t) (z t)
  rest : ∀ t, ¬r.active t → ∀ i j,
    door P A t (x t) (z t) r.a i j = door P A t (x t) (y t) r.a i j

variable {r : Hop P A} {x : Tops A} {y z : Masks A}

theorem bend (hd : z-y = r.delta) (x : Tops A) :
    ∃ b, Bend r x y z b 1 := by
  obtain ⟨b,hb⟩ := r.turn
  refine ⟨b,Or.inl rfl,fun t ht => .inl ⟨rfl,hb _ ht _ _ _ (congrFun hd t)⟩,?_⟩
  intro t ht i j
  have hs : z t = y t := sub_eq_zero.mp ((congrFun hd t).trans (r.out ht))
  rw [hs]

theorem braced {t : ℕ} {a : Bool} (ha : a ≠ r.a)
    (ht : r.active t) {b : Fin (q r.i)} {e : ℤ}
    (hs : Tilt A ht.2.1 b e (x t) (y t) (z t)) (i j : ℕ) :
    door P A t (x t) (z t) a i j = door P A t (x t) (y t) a i j := by
  have h₁ : P.atRank t (ask r.i) ≠ r.a := ht.2.2
  apply hs.stable _ j
  right
  revert h₁ ha
  cases a <;> cases r.a <;> cases P.atRank t (ask r.i) <;> simp

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteBumper -/

/-! Absolute-rank forms of the segment estimates. This includes the inactive ranks interspersed among actual mask steps. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette Layout
variable {S : Set Profile} {P : Plan S} {A : Fleet}

namespace Bend
variable {r : Hop P A} {x : Tops A} {y z : Masks A} {b : Fin (q r.i)} {e : ℤ}
    (H : Bend r x y z b e)
include H

theorem outside (i : ℕ) (hi : i ≠ r.i) (t j : ℕ) :
    door P A t (x t) (z t) r.a i j = door P A t (x t) (y t) r.a i j := by
  by_cases ht : r.active t
  · exact (H.slide t ht).stable (.inl hi) j
  exact H.rest t ht i j

theorem aside (j : ℕ) (hj : j < q r.i) (he : j ≠ b.val) (t : ℕ) (hi : r.i ≤ t) :
    Close (Palette.tolerance r.i j (t-r.i))
     (door P A t (x t) (z t) r.a r.i j) (door P A t (x t) (y t) r.a r.i j) := by
  by_cases ht : r.active t
  · exact (H.slide t ht).lateral ht.2.2 hj he
  rw [H.rest t ht]
  exact Or.inl (by rw [dist_self]; exact (fine t).1.trans ((fine t).2.2 _ hi _ hj))

theorem forward (t : ℕ) (hi : r.i ≤ t) (hl : t < r.l) :
    Close (Palette.tolerance r.i b.val (t-r.i))
     (door P A t (x t) (z t) r.a r.i b.val)
     (rotated (t-r.i) e (door P A t (x t) (y t) r.a r.i b.val)) := by
  by_cases he : P.atRank t (ask r.i) = r.a
  · right
    simp [door,hi,b.isLt,he,rotated]
  exact (H.slide t ((enabled_iff P r.lt.le).mpr ⟨hi,hl,he⟩)).moving he

theorem segment (F : Layout A) (h : Ready A) (D : ℕ → ℕ) (n : ℕ)
    (u : Digits) (w w' : ℕ → ℤ) :
    Segment (F.cut P n u) (r.record h D) (scene P A w x y) (scene P A w' x z) b.val e := by
  refine ⟨b.isLt,H.sign,?_,?_,?_,?_⟩
  · intro i _ hi j hj d _
    change Close (Palette.tolerance i j d)
      (door P A (i+d) _ _ r.a i j) (door P A (i+d) _ _ r.a i j)
    rw [H.outside i hi]
    exact Or.inl (by rw [dist_self]; exact (allowance d _ (charged i j d)).choose_spec.1)
  · intro j hj he d _
    have hd := H.aside j hj he (r.i+d) (by omega)
    rw [Nat.add_sub_cancel_left] at hd
    exact hd
  · intro d hd
    have hv := H.forward (r.i+d) (by omega) hd
    rw [Nat.add_sub_cancel_left] at hv
    exact hv
  intro t ht hf
  have h' := (enabled_iff P r.lt.le).mpr ht
  have he : r.i+(t-r.i) = t := Nat.add_sub_of_le h'.2.1
  change (door P A (r.i+(t-r.i)) (x (r.i+(t-r.i))) (y (r.i+(t-r.i))) r.a r.i b.val).1 ≠ full at hf
  rw [he] at hf
  exact (H.slide t h').safe h'.2.2 hf

end Bend

end Katznelson.Routing
end
end

/-! ## Katznelson.RoutePair -/

/-! For a difference of records the two directed pushes have disjoint support and opposite answers. Each is invisible to the other segment. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

variable {S : Set Profile} {P : Plan S} {A : Fleet}
    {r s : Hop P A} {y z : Masks A}

theorem two_bends (hr : r.l < s.i) (ha : r.a ≠ s.a) (hd : z-y = r.delta-s.delta)
    (x : Tops A) : (∃ b, Bend r x y z b 1) ∧ (∃ c, Bend s x y z c (-1)) := by
  obtain ⟨b,hb⟩ := r.turn
  obtain ⟨c,hc⟩ := s.turn
  have sep (t : ℕ) (ht : r.active t) (hu : s.active t) : False := by
    have hl : t < r.l := ((enabled_iff P r.lt.le).mp ht).2.1
    exact (hr.trans_le hu.2.1).not_ge hl.le
  have left (t : ℕ) (ht : r.active t) :
      Tilt A ht.2.1 b 1 (x t) (y t) (z t) := by
    refine .inl ⟨rfl,hb _ ht _ _ _ ?_⟩
    have hv := congrFun hd t
    simpa only [Pi.sub_apply,s.out (sep t ht),sub_zero] using hv
  have right (t : ℕ) (ht : s.active t) :
      Tilt A ht.2.1 c (-1) (x t) (y t) (z t) := by
    refine .inr ⟨rfl,hc _ ht _ _ _ ?_⟩
    have hv := congrFun hd t
    rw [Pi.sub_apply,Pi.sub_apply,r.out (fun hh => sep t hh ht),zero_sub] at hv
    rw [← neg_sub (z t) (y t),hv,neg_neg]
  have rest (t : ℕ) (ht : ¬r.active t) (hu : ¬s.active t) : z t = y t := by
    have hv := congrFun hd t
    rw [Pi.sub_apply,Pi.sub_apply,r.out ht,s.out hu,sub_zero] at hv
    exact sub_eq_zero.mp hv
  refine ⟨⟨b,Or.inl rfl,left,?_⟩,⟨c,Or.inr rfl,right,?_⟩⟩
  · intro t ht i j
    by_cases hu : s.active t
    · exact braced ha hu (right t hu) i j
    rw [rest t ht hu]
  intro t ht i j
  by_cases hu : r.active t
  · exact braced ha.symm hu (left t hu) i j
  rw [rest t hu ht]

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteCross -/

/-! The horizontal part of a record. Both orientations satisfy the same gate estimate and the same sign test. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette Layout
variable {S : Set Profile} {P : Plan S} {A : Fleet}

abbrev Edge (A : Fleet) (x y : Tops A) (t : ℕ) :=
  (A t).C.G (x t) (y t) ∨ (A t).C.G (y t) (x t)

variable {x y : Tops A} {t : ℕ}

theorem reverse (u : Masks A) (he : Edge A x y t)
    (hg : (A t).C.bad (x t) (u t) ≠ true ∨ (A t).C.bad (y t) (u t) ≠ true) :
    dist ((A t).C.P (y t) (u t)) (-(A t).C.P (x t) (u t)) < 1 := by
  apply lt_trans _ ((fine t).2.1.trans (by norm_num : (1:ℝ)/4 < 1))
  exact he.elim (fun h => (A t).C.high h _ hg) (fun h => (A t).C.high_rev h _ hg)

theorem pass (P : Plan S) (u : Masks A) (he : Edge A x y t ∨ y t = x t)
    (a : Bool) (i j : ℕ) (hi : i ≤ t) (hj : j < q i) :
    Close (Palette.tolerance i j (t-i))
      (door P A t (y t) (u t) a i j) (door P A t (x t) (u t) a i j) := by
  left
  apply lt_trans _ ((fine t).2.2 i hi j hj)
  simp only [door,dite_eq_left hi,dite_eq_left hj]
  split
  · rw [dist_self]; exact (fine t).1
  rcases he with (h|h)|h
  · exact (A t).C.horizontal h _ _ _
  · rw [dist_comm]; exact (A t).C.horizontal h _ _ _
  rw [h,dist_self]
  exact (fine t).1

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteCompare -/

/-! From simultaneous packet motions to the intermediate view: first change high coordinates, then the active masks. Nothing is assumed of the resulting colors. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette Layout
variable {S : Set Profile} {P : Plan S} {A : Fleet}

variable (P : Plan S) (F : Layout A) (h : Ready A) (D : ℕ → ℕ)
    (n : ℕ) (E : Set Record) (a b : Digits)

theorem compare
    (hc : ∀ v ∈ E, ∃ r : Hop P A, v = r.record h D ∧ r.l < n ∧
      Edge A (tops h a) (tops h b) r.l ∧
      ∃ j e, Bend r (tops h b) (F.masks h n a) (F.masks h n b) j e)
    (hd : ∀ r ∈ E, ∀ s ∈ E, s.bit = r.bit → s.last = r.last)
    (hx : ∀ t < n, (∀ v ∈ E, v.last ≠ t) → tops h b t = tops h a t)
    (hy : ∀ t < n, (∀ v ∈ E, ¬masked (F.cut P n a) v t) →
      F.masks h n b t = F.masks h n a t) :
    ∃ u, Comparison (F.cut P n a) E (F.view P h n a) u (F.view P h n b) := by
  let x := tops h a
  let y := tops h b
  let m := F.masks h n a
  have every (t : ℕ) (ht : t < n) : Edge A x y t ∨ y t = x t := by
    by_cases hv : ∃ v ∈ E, v.last = t
    · obtain ⟨v,hv,rfl⟩ := hv
      obtain ⟨r,rfl,_,he,_⟩ := hc v hv
      exact Or.inl he
    exact .inr (hx t ht (by simpa using hv))
  refine ⟨scene P A a.w y m,?_,?_,?_,hd,?_,?_,?_,?_,?_⟩
  · intro v hv
    obtain ⟨r,rfl,hr,_⟩ := hc _ hv
    exact hr
  · intro v hv
    obtain ⟨r,rfl,_⟩ := hc _ hv
    exact r.answer
  · intro v hv
    obtain ⟨r,rfl,_⟩ := hc _ hv
    exact congrFun (P.same r.lt.le) (ask r.i)
  · intro c i hi j hj d hd'
    change d < n-i at hd'
    change i < n at hi
    have he := pass P m (every (i+d) (by omega)) c i j (by omega) hj
    rw [Nat.add_sub_cancel_left] at he
    exact he
  · intro v hv ht
    obtain ⟨r,rfl,_,he,_⟩ := hc _ hv
    exact reverse m he ht
  · intro t ht hv
    change (A t).C.P (tops h b t) (m t) = (A t).C.P (tops h a t) (m t) ∧
      (A t).C.bad (tops h b t) (m t) = (A t).C.bad (tops h a t) (m t)
    rw [hx t ht hv]; exact ⟨rfl,rfl⟩
  · intro v hv
    obtain ⟨r,rfl,_,_,j,e,hb⟩ := hc _ hv
    exact ⟨_,_,hb.segment F h D n a a.w b.w⟩
  intro t ht hv
  change (A t).C.P (y t) (F.masks h n b t) = (A t).C.P (y t) (F.masks h n a t) ∧
    (A t).C.bad (y t) (F.masks h n b t) = (A t).C.bad (y t) (F.masks h n a t)
  rw [hy t ht hv]; exact ⟨rfl,rfl⟩

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteSingle -/

/-! The exact comparison and the residue table for a single directed record. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette Layout
variable {S : Set Profile} {P : Plan S} {A : Fleet}

variable (F : Layout A) (h : Ready A) (D : ℕ → ℕ) {n : ℕ} {a b : Digits}

theorem solo (r : Hop P A) (hr : r.l < n)
    (hx : ∀ t < n, b.x t = a.x t + if t = r.l then r.high h else 0)
    (hd : ∀ t < n, b.d t = a.d t) :
    ∃ u, Comparison (F.cut P n a) {r.record h D} (F.view P h n a) u (F.view P h n b) := by
  have he := r.release h F hr hx hd
  apply compare P F h D
  · rintro v hv
    obtain rfl := Set.mem_singleton_iff.mp hv
    obtain ⟨j,hj⟩ := bend he (tops h b)
    exact ⟨r,rfl,hr,.inl (r.horizontal h (by simpa using hx _ hr)),j,1,hj⟩
  · simp
  · intro t ht hs
    have hne : t ≠ r.l := (hs _ (Set.mem_singleton _)).symm
    unfold tops current
    rw [hx _ ht,ite_eq_right hne,add_zero]
  intro t _ hs
  have hn : ¬r.active t :=
    fun hu => hs _ (Set.mem_singleton _) ((enabled_iff P r.lt.le).mp hu)
  exact sub_eq_zero.mp ((congrFun he t).trans (r.out hn))

theorem balance (r : Hop P A) (t : ℕ) :
    ((if t = r.i then r.low else 0 : ℤ) : ZMod 5) = spike r.i t := by
  by_cases ht : t = r.i
  · rw [ite_eq_left ht,spike,ite_eq_left ht]
    exact phase _ _ _ _
  simp [ht,spike]

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteDuet -/

/-! The exact comparison for the signed difference of two compatible records. The endpoints have opposite bits. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette Layout
variable {S : Set Profile} {P : Plan S} {A : Fleet}

variable (F : Layout A) (h : Ready A) (D : ℕ → ℕ) {n : ℕ} {a b : Digits}

theorem duet (r s : Hop P A) (e : r.l < s.i) (ha : r.a ≠ s.a) (hs : s.l < n)
    (hx : ∀ t < n, b.x t = a.x t +
      ((if t = r.l then r.high h else 0) - (if t = s.l then s.high h else 0)))
    (hd : ∀ t < n, b.d t = a.d t) :
    ∃ u, Comparison (F.cut P n a) {r.record h D,s.record h D}
      (F.view P h n a) u (F.view P h n b) := by
  have hl := e.trans s.before
  have hr := hl.trans hs
  have he := r.release_two h s F hl hs hx hd
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := two_bends e ha he (tops h b)
  apply compare P F h D
  · intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl|hv
    · exact ⟨r,rfl,hr,.inl (r.horizontal h (by simpa [hl.ne] using hx _ hr)),i,1,hi⟩
    obtain rfl := Set.mem_singleton_iff.mp hv
    have hb : a.x s.l = b.x s.l + s.high h := by
      rw [hx s.l hs,ite_eq_right hl.ne',ite_eq_left rfl,zero_sub]
      abel
    exact ⟨s,rfl,hs,.inr (s.horizontal h hb),j,-1,hj⟩
  · intro v hv w hw
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv hw
    rcases hv with rfl|rfl <;> rcases hw with rfl|rfl
    · exact fun _ => rfl
    · exact fun h => (ha h.symm).elim
    · exact fun h => (ha h).elim
    exact fun _ => rfl
  · intro t ht hp
    have hn : t ≠ r.l := (hp (r.record h D) (by simp)).symm
    have hm : t ≠ s.l := (hp (s.record h D) (by simp)).symm
    unfold tops current
    rw [hx _ ht,ite_eq_right hn,ite_eq_right hm,sub_zero,add_zero]
  intro t _ hp
  have hn : ¬r.active t :=
    fun hu => hp (r.record h D) (by simp) ((enabled_iff P r.lt.le).mp hu)
  have hm : ¬s.active t :=
    fun hu => hp (s.record h D) (by simp) ((enabled_iff P s.lt.le).mp hu)
  exact sub_eq_zero.mp ((congrFun he t).trans (by
    rw [Pi.sub_apply,r.out hn,s.out hm,sub_zero]))

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteAddress -/

/-! The abstract address test is now discharged for every single record, at every integer, once the cutoff passes its endpoint. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette Layout
variable {S : Set Profile} {P : Plan S} {A : Fleet}

open Carry

variable (F : Layout A) (h : Ready A) {n : ℕ}

theorem addressed (u : Lineup P A) (R : Set Record) (f : ℕ → ZMod 5) (a s : ℤ)
    (hk : Keys ((u.tape F.deck n).filterMap Place.key))
    (he : displacement (u.tape F.deck n) = s)
    (hy : ∀ x y : Digits, (∀ t < n, y.x t = x.x t + (u t).x.c) →
      (∀ t < n, y.d t = x.d t) →
      ∃ v, Comparison (F.cut P n x) R (F.view P h n x) v (F.view P h n y))
    (hw : ∀ t, ((u t).w.c : ZMod 5) = f t) :
    (F.canvas P h n).Addressed a (a+s) R f := by
  have ha : a+s = a + displacement (u.tape F.deck n) := by rw [he]
  refine ⟨_,hk,ha,(u.labels F.deck n _).symm,(u.labels F.deck n _).symm,fun hd => ?_⟩
  have ht := u.exact_digits F.deck ha hd
  have hm := fun t ht' => (ht t ht').2.2
  refine ⟨F.cut_eq P n hm,hy _ _ (fun t ht' => (ht t ht').2.1) hm,?_⟩
  intro t ht'
  change ((F.deck.digits A (a+s)).w t : ZMod 5) - ((F.deck.digits A a).w t : ZMod 5) = f t
  rw [(ht t ht').1,Int.cast_add,add_sub_cancel_left,hw]

theorem address (r : Hop P A) (hr : r.l < n) (a : ℤ) :
    (F.canvas P h n).Addressed a (a+(r.record h (F.deck.D A)).d)
      {r.record h (F.deck.D A)} (spike r.i) := by
  apply addressed F h (r.line h false)
  · exact .inl ⟨r.a,List.perm_iff_count.mpr (r.tally h false F.deck hr)⟩
  · exact r.integral h false F.deck hr
  · intro x y hx hd
    refine solo F h _ r hr (fun t ht => ?_) hd
    rw [hx _ ht,Hop.xc]
    rfl
  intro t
  rw [Hop.wc]
  exact balance r t

theorem paired (r s : Hop P A) (e : r.l < s.i) (ha : r.a ≠ s.a) (hs : s.l < n) (a : ℤ) :
    (F.canvas P h n).Addressed a
      (a+((r.record h (F.deck.D A)).d - (s.record h (F.deck.D A)).d))
      {r.record h (F.deck.D A),s.record h (F.deck.D A)} (fun t => spike r.i t - spike s.i t) := by
  apply addressed F h (r.both h s)
  · exact r.ordered h s e ha F.deck hs
  · exact r.difference h s e F.deck hs
  · intro x y hx hd
    refine duet F h _ r s e ha hs (fun t ht => ?_) hd
    rw [hx _ ht,Hop.both_x _ _ _ e]
  intro t
  rw [Hop.both_w _ _ _ e,Int.cast_sub,balance,balance]

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteColor -/

/-! The integer names, not just abstract local addresses. Limit.encoded can now be applied directly; all graph data come from the same schedule. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette Layout
variable {S : Set Profile} {P : Plan S} {A : Fleet}

open Filter
variable (P : Plan S) (F : Layout A) (h : Ready A)

/-- Lemma 11.1. The statements hold simultaneously at every cutoff,
with no uniform lower bound on the starting integer. -/
theorem color_lemma (n : ℕ) :
    let D := archive P h (F.deck.D A)
    let C := F.canvas P h n
    (∀ r ∈ D.records, r.last < n → ∀ a : ℤ,
      C.J a = C.J (a+r.d) → C.Z (a+r.d) - C.Z a = Reading.unit r.bit) ∧
    (∀ r s, D.Compatible r s → s.last < n → ∀ a : ℤ,
      C.color (a+((r.d-s.d).natAbs:ℤ)) ≠ C.color a) := by
  constructor
  · rintro _ ⟨r,rfl⟩ hr a
    exact fun hJ => Canvas.single _ _ (address F h r hr a) hJ.symm
  rintro _ _ ⟨⟨r,rfl⟩,⟨s,rfl⟩,e,_,ha⟩ hs a
  exact Canvas.proper _ _ ha (paired F h r s e ha hs) a

theorem encodes :
    Limit.Encodes (F.print P h) (archive P h (F.deck.D A)) := by
  constructor
  · rintro _ ⟨r,rfl⟩
    filter_upwards [eventually_gt_atTop r.l] with n hn
    exact address F h r hn
  rintro _ _ ⟨⟨r,rfl⟩,⟨s,rfl⟩,e,_,ha⟩
  filter_upwards [eventually_gt_atTop s.l] with n hn
  exact paired F h r s e ha hn

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteUniform -/

/-! The high-address law is exactly uniform under one period of the structural digit. Each packet occurs equally often, independent of the masks at that rank. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

namespace Dial
variable {G : Type} [AddCommGroup G] [Fintype G] (d : Dial G)

def product : ((Fin 1000 × G) × Fin 128) ≃ Fin (1000*Nat.card G*128) :=
  ((((Equiv.refl _).prodCongr (Equiv.ofBijective d.num d.bijective)).trans
    finProdFinEquiv).prodCongr (Equiv.refl _)).trans finProdFinEquiv

theorem read_product (j : Fin 1000) (x : G) (r : Fin 128) :
    d.read (d.product ((j,x),r)).val = x := by
  change d.read (finProdFinEquiv (finProdFinEquiv (j,d.num x),r)).val = _
  rw [finProdFinEquiv_apply_val]
  dsimp only
  rw [finProdFinEquiv_apply_val]
  push_cast
  exact d.code_shift _ _ _ r.isLt

theorem sum (f : G → ℝ) :
    ∑ i ∈ range (width G), f (d.read i) = 1000*128 * ∑ x, f x := by
  rw [show width G = 1000*Nat.card G*128 by unfold width; ring]
  rw [← Fin.sum_univ_eq_sum_range (fun i => f (d.read i))]
  rw [← d.product.sum_comp (fun k => f (d.read k.val)), Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,d.read_product,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_sum]
  push_cast
  ring

end Dial

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteDiv -/

/-! Facts about the low, structural and randomizing place values. All divisions are Euclidean, including at negative sites. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Limit
variable {S : Set Profile} {P : Plan S} {A : Fleet}
namespace Deck
variable (E : Deck) (A : Fleet)

theorem divisors (t : ℕ) : E.D A t ∣ E.splitAt A t ∧
    E.splitAt A t ∣ E.endAt A t ∧ E.endAt A t ∣ E.D A (t+1) :=
  ⟨dvd_mul_right ..,dvd_mul_right ..,by rw [E.next]; exact dvd_mul_right ..⟩

theorem divides {i t : ℕ} (hi : i ≤ t) : E.D A i ∣ E.D A t := by
  induction t, hi using Nat.le_induction with
  | base => exact dvd_refl _
  | succ t _ ih => rw [D]; exact dvd_mul_of_dvd_left ih _

theorem higher {d e : ℕ} {a b : ℤ} (hd : d ∣ e) (hx : a/(d:ℤ) = b/(d:ℤ)) :
    a/(e:ℤ) = b/(e:ℤ) := by
  obtain ⟨k,rfl⟩ := hd
  rw [Nat.cast_mul,← Int.ediv_ediv_of_nonneg (Nat.cast_nonneg d),hx,Int.ediv_ediv_of_nonneg
    (Nat.cast_nonneg d)]

theorem periodic {d v l : ℕ} (hd : 0 < d) (h : d*v ∣ l) (x : ℤ) :
    raw d v (x+l) = raw d v x := by
  obtain ⟨k,rfl⟩ := h
  rw [raw,raw,Nat.cast_mul,Nat.cast_mul,mul_assoc,Int.add_mul_ediv_left _ _ (by omega),
    Int.add_mul_emod_self_left]

end Deck

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteLag -/

/-! The single step at a low place does not reach the structural digit whenever that low digit is below its last value. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Limit
variable {S : Set Profile} {P : Plan S} {A : Fleet}
namespace Deck
variable (E : Deck) (A : Fleet)

theorem raise (i : ℕ) (a : ℤ) (hv : (E.digits A a).w i + 1 < V i) :
    (E.digits A (a+E.D A i)).w i = (E.digits A a).w i + 1 ∧
    (a+E.D A i)/(E.splitAt A i:ℤ) = a/(E.splitAt A i:ℤ) := by
  have hd := E.pos A i
  have hq : (a+E.D A i)/(E.D A i:ℤ) = a/(E.D A i:ℤ)+1 := by
    simpa using Int.add_mul_ediv_left a 1 (show (E.D A i:ℤ) ≠ 0 by omega)
  let y := a/(E.D A i:ℤ)
  have hh : 0 ≤ y%V i := Int.emod_nonneg _ (by have := v_pos i; omega)
  change y%V i + 1 < V i at hv
  constructor
  · change (a+E.D A i)/(E.D A i:ℤ)%V i = _
    rw [hq,Int.add_emod,Int.emod_eq_of_lt (a:=1) (b:=V i) (by decide) (by omega),
      Int.emod_eq_of_lt (by omega) hv]
    rfl
  rw [← (E.split A _ i).1,← (E.split A a i).1,hq,add_comm (a/(E.D A i:ℤ)) 1]
  exact no_carry (v_pos i) 1 y (by unfold badEnd; omega)

end Deck

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteScan -/

/-! A scan moves exactly one low digit, leaving the entire structural and randomizing streams fixed. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Limit
variable {S : Set Profile} {P : Plan S} {A : Fleet}
namespace Deck
variable (E : Deck) (A : Fleet)

theorem lower_frozen {i t : ℕ} (ht : t < i) (a : ℤ) :
    (E.digits A (a+E.D A i)).w t = (E.digits A a).w t ∧
    (E.digits A (a+E.D A i)).x t = (E.digits A a).x t ∧
    (E.digits A (a+E.D A i)).d t = (E.digits A a).d t := by
  obtain ⟨_,hb,hc⟩ := E.divisors A t
  have hd := hc.trans (E.divides A ht)
  have h₁ : 0 < E.splitAt A t := Nat.mul_pos (E.pos A t) (v_pos t)
  have h₂ : 0 < E.endAt A t := Nat.mul_pos h₁ (q_pos A t)
  refine ⟨Deck.periodic (E.pos A t) (hb.trans hd) a,Deck.periodic h₁ hd a,Deck.periodic h₂ ?_ a⟩
  rw [← E.next]
  exact E.divides A ht

theorem scanned (i : ℕ) (a : ℤ) (hv : (E.digits A a).w i + 1 < V i) :
    let u := E.digits A (a+E.D A i)
    let v := E.digits A a
    u.x = v.x ∧ u.d = v.d ∧ ∀ t, u.w t = v.w t + if t = i then 1 else 0 := by
  obtain ⟨ha,hb⟩ := E.raise A i a hv
  have hw {t : ℕ} (ht : i < t) : E.splitAt A i ∣ E.D A t :=
    ((E.divisors A i).2.1.trans (E.divisors A i).2.2).trans (E.divides A ht)
  have hx {t : ℕ} (ht : i ≤ t) : E.splitAt A i ∣ E.splitAt A t := by
    rcases ht.eq_or_lt with rfl|h
    · exact dvd_refl _
    exact (hw h).trans (E.divisors A t).1
  dsimp only
  refine ⟨funext fun t => ?_,funext fun t => ?_,fun t => ?_⟩
  · rcases lt_or_ge t i with ht|ht
    · exact (E.lower_frozen A ht a).2.1
    exact congrArg (fun z : ℤ => z%(Q A t : ℤ)) (higher (hx ht) hb)
  · rcases lt_or_ge t i with ht|ht
    · exact (E.lower_frozen A ht a).2.2
    exact congrArg (fun z : ℤ => z%(E.F t : ℤ)) (higher ((hx ht).trans (E.divisors A t).2.1) hb)
  rcases lt_trichotomy t i with ht|rfl|ht
  · simpa [ht.ne] using (E.lower_frozen A ht a).1
  · simpa using ha
  rw [ite_eq_right ht.ne',add_zero]
  exact congrArg (fun z : ℤ => z%(V t : ℤ)) (higher (hw ht) hb)

end Deck

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteRate -/

/-! The block lengths grow at least geometrically and the one-step exception ratios tend to zero. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Limit
variable {S : Set Profile} {P : Plan S} {A : Fleet}
namespace Deck
variable (E : Deck) (A : Fleet)

open Filter Topology

theorem growth (i : ℕ) : 2^i ≤ E.D A i := by
  induction i with
  | zero => simp [D]
  | succ i ih =>
    rw [pow_succ,D]
    apply Nat.mul_le_mul ih
    exact ((lower i).trans (v_large i)).trans
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos (q_pos A i) (E.positive i)))

theorem weight {i n : ℕ} (h : 2^i ≤ n) : (n:ℝ≥0∞)⁻¹ ≤ testWeight i := by
  rw [testWeight,← ENNReal.inv_pow]
  exact ENNReal.inv_le_inv.mpr (by exact_mod_cast h)

theorem series : ∑' i, (E.D A i:ℝ≥0∞)⁻¹ ≠ ∞ := by
  refine ne_of_lt ((ENNReal.tsum_le_tsum (fun i => weight (E.growth A i))).trans_lt ?_)
  unfold testWeight
  rw [ENNReal.tsum_geometric_two]
  norm_num

theorem rare : Tendsto (fun i => (1:ℝ≥0∞)/V i) atTop (𝓝 0) := by
  have ht : Tendsto testWeight atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
      rw [ENNReal.inv_lt_one]; norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · exact fun _ => bot_le
  intro i
  change 1/(V i:ℝ≥0∞) ≤ testWeight i
  rw [ENNReal.div_eq_inv_mul, mul_one]
  exact weight ((Nat.pow_le_pow_right (by decide : (0:ℕ)<2)
    (show i ≤ i+5 by omega)).trans (v_large i))

end Deck

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteWash -/

/-! Uniform read-lag condition for the actual addresses. Outside the cuts the comparison is exact, and the changing digit increases by one. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette
variable {S : Set Profile} (P : Plan S) {A : Fleet}

namespace Layout
variable (F : Layout A) (h : Ready A) (n : ℕ) (z : Digits)

theorem equal_marks {u v : Digits} (i : ℕ) (hx : u.x = v.x) (hd : u.d = v.d)
    (hw : ∀ t, u.w t = v.w t + if t = i then 1 else 0)
    (he : Carry.lowTag (V i) 1 (broad i) (v.w i+1) = Carry.lowTag (V i) 1 (broad i) (v.w i)) :
    stamps P A F.deck n u = stamps P A F.deck n v := by
  refine sum_congr rfl fun t _ => ?_
  rw [ink,ink,hx,hd,hw]
  by_cases ht : t = i
  · subst t; rw [ite_eq_left rfl,he]
  rw [ite_eq_right ht,add_zero]

theorem no_shift {u v : Digits} (hx : u.x = v.x) (hd : u.d = v.d) :
    tops h u = tops h v ∧ F.masks h n u = F.masks h n v := by
  constructor
  · funext t; rw [tops,tops,current,current,hx]
  simp only [current,masks,pour,hx,hd]

theorem clean (a : ℤ) {i : ℕ} (hi : i < n)
    (hv : (F.deck.digits A a).w i + 1 < V i)
    (he : Carry.lowTag (V i) 1 (broad i) ((F.deck.digits A a).w i + 1) =
      Carry.lowTag (V i) 1 (broad i) ((F.deck.digits A a).w i)) :
    Limit.Clean (F.canvas P h n) a (a+F.deck.D A i) i 1 := by
  obtain ⟨hx,hd,hw⟩ := F.deck.scanned A i a hv
  obtain ⟨h₁,h₂⟩ := F.no_shift h n hx hd
  refine ⟨hi,F.cut_eq P n (fun t _ => congrFun hd t),?_,?_,?_,
    F.equal_marks P n i hx hd hw he,fun t _ => hw t⟩ <;>
    simp only [canvas,view,scene,h₁,h₂]

open Filter

def scan : Limit.Scans (F.print P h) (archive P h (F.deck.D A)) (F.deck.D A) where
  M := fun _ => 1
  lo := fun _ => 1
  hi := fun i => broad i
  rare := by simpa using Deck.rare
  one _ := by simp
  free := by
    intro i
    filter_upwards [eventually_gt_atTop i] with k hk
    intro a
    dsimp only
    intro hv he
    exact ⟨rfl,F.clean P h k a hk hv he⟩

end Layout

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteUpper -/

/-! All digits at and above rank i are constant on each aligned block of length D i. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Limit
variable {S : Set Profile} {P : Plan S} {A : Fleet}
namespace Deck
variable (E : Deck) (A : Fleet)

variable {i t : ℕ} {a b : ℤ}

theorem same {d e v : ℕ} (he : a/(d:ℤ) = b/(d:ℤ)) (hd : d ∣ e) :
    raw e v a = raw e v b := congrArg (fun x : ℤ => x%v) (higher hd he)

theorem upper (he : a/(E.D A i:ℤ) = b/(E.D A i:ℤ)) (ht : i ≤ t) :
    (E.digits A a).w t = (E.digits A b).w t ∧
    (E.digits A a).x t = (E.digits A b).x t ∧
    (E.digits A a).d t = (E.digits A b).d t := by
  obtain ⟨hu,hv,_⟩ := E.divisors A t
  have hd := E.divides A ht
  exact ⟨same he hd,same he (hd.trans hu),same he ((hd.trans hu).trans hv)⟩

end Deck

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteTail -/

/-! A mask depends only on higher structural and randomizing digits. The trigger status is determined by the structural digit and that mask. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette
variable {S : Set Profile} (P : Plan S) {A : Fleet}

namespace Layout
variable (F : Layout A) (h : Ready A) (n : ℕ) (z : Digits)

variable {a b : ℤ} {u v : Digits} {i : ℕ}

theorem same_mask (hm : ∀ t, i < t → t < n → u.x t = v.x t ∧ u.d t = v.d t) :
    F.masks h n u i = F.masks h n v i := by
  rw [masks,masks,Finset.sum_apply,Finset.sum_apply]
  apply sum_congr rfl
  intro t ht
  by_cases he : i < t
  · obtain ⟨hx,hd⟩ := hm t he (mem_range.mp ht)
    rw [pour,pour,current,current,hx,hd]
  simp [pour,spill,he]

theorem block_mask (he : a/(F.deck.endAt A i:ℤ) = b/(F.deck.endAt A i:ℤ)) :
    F.masks h n (F.deck.digits A a) i = F.masks h n (F.deck.digits A b) i := by
  apply F.same_mask
  intro t ht _
  exact (F.deck.upper A (Deck.higher (F.deck.divisors A i).2.2 he) ht).2

theorem fixed_high (he : a/(F.deck.D A i:ℤ) = b/(F.deck.D A i:ℤ)) {t : ℕ} (ht : i ≤ t) :
    (F.view P h n (F.deck.digits A a)).bad t = (F.view P h n (F.deck.digits A b)).bad t := by
  have hx := (F.deck.upper A he ht).2.1
  have hy := F.block_mask h n (Deck.higher (((F.deck.divides A ht).trans
    (F.deck.divisors A t).1).trans (F.deck.divisors A t).2.1) he)
  simp only [view,scene,tops,current,hx,hy]

open Filter Limit
theorem constant (i : ℕ) :
    ConstantBlock (display (F.print P h)) (F.deck.D A i) i := by
  filter_upwards with m
  intro x y he
  rw [selected,selected]
  have hh : hits ((F.canvas P h m).cut x) ((F.canvas P h m).view x) i =
      hits ((F.canvas P h m).cut y) ((F.canvas P h m).view y) i := by
    ext t
    rw [in_hits,in_hits]
    change (t < m ∧ i ≤ t ∧ (F.view P h m (F.deck.digits A x)).bad t = true) ↔
        (t < m ∧ i ≤ t ∧ (F.view P h m (F.deck.digits A y)).bad t = true)
    by_cases ht : i ≤ t
    · rw [F.fixed_high P h m he ht]
    simp [ht]
  change choice ((F.canvas P h m).cut x) ((F.canvas P h m).view x) i =
    choice ((F.canvas P h m).cut y) ((F.canvas P h m).view y) i
  unfold choice
  simp only [hh]
  rfl

end Layout

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteRare -/

/-! Uniform conditional estimate on the high address for every fixed mask vector. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

variable {A : Fleet} (h : Ready A)

def lit (i : ℕ) (x : (A i).C.X) (y : (A i).C.MasksAt) : ℝ :=
  if (A i).C.bad x y then 1 else 0

theorem sparse_high (i : ℕ) (y : (A i).C.MasksAt) :
    ∑ x, lit i x y ≤ dust i * Fintype.card (A i).C.X := by
  unfold lit
  rw [sum_boole]
  apply le_of_lt
  apply (A i).rare y
  intro x hx
  have hb : Bad ((A i).C.board x y) := (light_iff _).mp (mem_filter.mp hx).2
  let j := slot (le_refl i)
  let k : Fin (bands i j) := ⟨0,NeZero.pos (q i)⟩
  exact ⟨⟨j,k⟩,(hb j k).trans (by norm_num)⟩

theorem sparse_digit (i : ℕ) (y : (A i).C.MasksAt) :
    ∑ v ∈ range (Q A i), lit i ((h.dial i).read v).1 y ≤ dust i * Q A i := by
  let f (p : Packet A i) := lit i p.1 y
  apply le_trans ((h.dial i).sum f).le
  have hf : ∑ p, f p = ∑ x : (A i).C.X, (Fintype.card (Prior A i):ℝ) * lit i x y := by
    rw [Fintype.sum_prod_type]
    simp [f]
  rw [hf,← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sparse_high i y)
    (Nat.cast_nonneg _)) (by positivity)) ?_
  rw [Q,Dial.width,Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  push_cast
  exact le_of_eq (by ring)

theorem rate (i : ℕ) : 2*dust i ≤ (testWeight i).toReal := by
  rw [dust,testWeight,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat,inv_pow,
    pow_add]
  field_simp
  norm_num

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteInterval -/

/-! Any interval of length d, at any integer, lies inside two consecutive aligned d-blocks. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Limit

theorem aligned {d : ℕ} (hd : 0 < d) (a : ℤ) :
    ∃ b : ℤ, ∃ j : ℕ, j < d ∧ a = j + d*b := by
  have h₁ := Int.emod_nonneg a (show (d:ℤ) ≠ 0 by omega)
  have h₂ := Int.emod_lt_of_pos a (show 0 < (d:ℤ) by omega)
  exact ⟨a/d,(a%d).toNat,by omega,by rw [Int.toNat_of_nonneg h₁,Int.emod_add_mul_ediv]⟩

theorem partition {d k : ℕ} (hk : k ≤ d) (f : ℤ → ℝ) (a : ℤ) :
    block (d+d) f a = block k f a + block d f (k+a) + block (d-k) f ((↑(k+d):ℤ)+a) := by
  rw [show d+d = k+d+(d-k) by omega,block_add,block_add]

theorem two_tiles {d : ℕ} {r : ℝ} {f : ℤ → ℝ} (hd : 0 < d) (hp : ∀ x, 0 ≤ f x)
    (h : ∀ b : ℤ, block d f (d*b) ≤ r) (a : ℤ) : block d f a ≤ r+r := by
  obtain ⟨b,k,hk,rfl⟩ := aligned hd a
  have hn (n : ℕ) (z : ℤ) : 0 ≤ block n f z := sum_nonneg (fun _ _ => hp _)
  have he : block (d+d) f (d*b) ≤ r+r := by
    rw [block_add,show (d:ℤ)+d*b = d*(1+b) by ring]
    exact add_le_add (h b) (h (1+b))
  rw [partition hk.le] at he
  exact (le_add_of_nonneg_left (hn k _)).trans ((le_add_of_nonneg_right (hn (d-k) _)).trans he)

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteFrequency -/

/-! On an aligned block, the mask at i is fixed and only the structural digit is averaged. The estimate holds uniformly over later ranks and over both signs of the block index. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette
variable {S : Set Profile} (P : Plan S) {A : Fleet}

namespace Layout
variable (F : Layout A) (h : Ready A) (n : ℕ) (z : Digits)

open Limit

def alarm (i : ℕ) (u : ℤ) : ℝ :=
  if (F.view P h n (F.deck.digits A u)).bad i then 1 else 0

theorem aligned_high (i : ℕ) (b : ℤ) :
    block (F.deck.endAt A i) (alarm P F h n i) (F.deck.endAt A i * b) ≤
      dust i * F.deck.endAt A i := by
  let d := F.deck.splitAt A i
  let l := F.deck.endAt A i
  have hd : 0 < d := Nat.mul_pos (F.deck.pos A i) (v_pos i)
  have hl : 0 < l := Nat.mul_pos hd (q_pos A i)
  let u := (l:ℤ)*b
  let y := F.masks h n (F.deck.digits A u) i
  let f : ℤ → ℝ := fun k => lit i ((h.dial i).read k).1 y
  have eq : block l (alarm P F h n i) u = block l (fun a => f (raw d (Q A i) a)) u := by
    apply sum_congr rfl
    intro j hj
    have hw : ((j:ℤ)+u)/(l:ℤ) = u/(l:ℤ) := by
      have := mem_range.mp hj
      unfold u
      rw [Int.add_mul_ediv_left _ _ (by omega),Int.ediv_eq_zero_of_lt (by omega)
        (by omega),zero_add,Int.mul_ediv_cancel_left _ (by omega)]
    have hg := F.block_mask h n (i:=i) hw
    simp only [alarm,view,scene,hg]
    rfl
  rw [eq,show l = Q A i*d from Nat.mul_comm d _,digit_sum hd u f,← mul_sum]
  have he := mul_le_mul_of_nonneg_left (sparse_digit h i y) (Nat.cast_nonneg d : 0 ≤ (d:ℝ))
  refine he.trans ?_
  change _ ≤ dust i * ((l:ℕ):ℝ)
  rw [show l = d*Q A i from rfl,Nat.cast_mul]
  exact le_of_eq (by ring)

end Layout

end Katznelson.Routing
end
end

/-! ## Katznelson.RouteCounts -/

/-! Uniform digits, summable trigger rarity, profile support, and block constancy for every choice of randomizing lists. Uniqueness will require a specific choice. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette
variable {S : Set Profile} (P : Plan S) {A : Fleet}

namespace Layout
variable (F : Layout A) (h : Ready A) (n : ℕ) (z : Digits)

open Limit Filter

def counts : Counts (F.print P h) S where
  D := F.deck.D A
  large := F.deck.pos A
  rad := v_pos
  growth := F.deck.series A
  low := fun _ => Eventually.of_forall fun _ _ => rfl
  inside := fun _ _ => ⟨P.inside 0,fun _ => P.inside _⟩
  tiles := F.constant P h
  r := testWeight
  finite := by unfold testWeight; rw [ENNReal.tsum_geometric_two]; norm_num
  sparse := by
    intro i
    have hd : 0 < F.deck.endAt A i :=
      Nat.mul_pos (Nat.mul_pos (F.deck.pos A i) (v_pos i)) (q_pos A i)
    refine ⟨_,hd,Eventually.of_forall (fun m a => ?_)⟩
    have hp (t : ℤ) : 0 ≤ alarm P F h m i t := by unfold alarm; split <;> norm_num
    refine (two_tiles hd hp (F.aligned_high P h m i) a).trans ?_
    rw [← add_mul,← two_mul]
    exact mul_le_mul_of_nonneg_right (rate i) (by positivity)

end Layout

end Katznelson.Routing
end
end

/-! ## Katznelson.CutReading -/

/-! Reading the profile uses no uniqueness assumption and no conditional independence of the digits. -/
section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

variable {V : ℕ → ℕ} {P : ℕ → Print V} {S : Set Profile}
  {D : Archive} {L : ℕ → ℕ}

theorem Counts.jumps (H : Counts P S) (i : ℕ) :
    Frequency (move V) (display P) {x | answer i x ≠ answer (i+1) x} (H.r i) := by
  obtain ⟨m,hm,h⟩ := H.sparse i
  refine ⟨m,hm,?_⟩
  filter_upwards [h] with n hn
  intro a
  apply le_trans _ (hn a)
  apply Finset.sum_le_sum
  intro j _
  rw [← (move V).add]
  dsimp only
  by_cases hbad : ((P n).pic.view ((j:ℤ)+a)).bad i = true
  · rw [ite_eq_left hbad]
    unfold indicator
    split <;> norm_num
  rw [ite_eq_right hbad,indicator_of_notMem]
  simp only [mem_ofPred_eq,selected,not_ne_iff]
  exact choice_next (Bool.eq_false_iff.mpr hbad)

theorem Counts.read_limit [MeasurableSpace (Stream V)] [BorelSpace (Stream V)]
    (H : Counts P S) (W : Scans P D L) (C : Model (display P))
    {μ : ProbabilityMeasure C.space} (hi : C.act.InvariantLaw μ)
    {p : Profile} (ha : assigned C p μ) :
    Tendsto (fun i => (graphLaw C.act μ (L i) : Measure (C.space × C.space))
      (C.eye.test (p (D.question i)))) atTop (𝓝 1) := by
  have : MetrizableSpace (Stream V) := metric_stream
  apply (W.schedule.reader C).read_limit
  · intro i z
    apply Core.visits hi ((isOpen_discrete {z}).preimage (digit_cont i))
    apply uniform (H.large i) (H.rad i)
    filter_upwards [H.low i] with n hn
    intro a
    rw [digit_print,hn]
  have hv (i : ℕ) :
      (μ : Measure C.space) {x | answer i x.val ≠ answer (i+1) x.val} ≤ H.r i :=
    Core.visits hi (isOpen_ne_fun (answer_cont i) (answer_cont (i+1))) (H.jumps i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_sum_nat_add H.r H.finite) (fun _ => zero_le)
    (fun i => (Reading.Settles.bound ha i).trans (Reading.control hv i))

end Katznelson.Limit
end
end

/-! ## Katznelson.RouteRead -/

/-! All the unconditional diagram, finite-color, trigger and reading results, together with the sole remaining finite averaging hypothesis. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette
variable {S : Set Profile} (P : Plan S) {A : Fleet}

namespace Layout
variable (F : Layout A) (h : Ready A) (n : ℕ) (z : Digits)

open Limit Filter Topology MeasureTheory
open scoped Tower.Chain

/-- Lemma 13.1, with the actual reader and one common lag per question. -/
theorem read_limit [MeasurableSpace (Stream V)] [BorelSpace (Stream V)]
    (C : Model (display (F.print P h)))
    {μ : ProbabilityMeasure C.space} (hi : C.act.InvariantLaw μ)
    {p : Profile} (hp : assigned C p μ) :
    Tendsto (fun i => (graphLaw C.act μ (F.deck.D A i) : Measure (C.space × C.space))
      (C.eye.test (p (ask i)))) atTop (𝓝 1) :=
  (F.counts P h).read_limit (F.scan P h) C hi hp

theorem necessary : 0 ∉ (archive P h (F.deck.D A)).forbidden ∧
    Necessary (archive P h (F.deck.D A)).forbidden S := by
  have h₀ := no_zero (encoded (encodes P F h))
  refine ⟨h₀,?_⟩
  intro X τ c m a b ne T hm hn
  exact force_cardinal hm hn h₀ (repeated h _) Routing.total (available P h _)

theorem conclude (hS : IsClosed S)
    (hp : ∀ f, Continuous f → Nonempty (Moment (display (F.print P h)) f)) :
    Prescribes (archive P h (F.deck.D A)).forbidden S :=
  finite_inputs hS (repeated h _) Routing.total (available P h _) (encodes P F h)
    (F.scan P h) (F.counts P h) hp

end Layout

end Katznelson.Routing
end
end

/-! ## Katznelson.MatchHaar -/

/-! Left and right rotations preserve the same Haar probability; they are isometries for the ambient quaternion norm. -/
section
noncomputable section
namespace Katznelson.Pairing
open Finset MeasureTheory Spacer
open scoped ENNReal Quaternion

theorem right (s : Spin) : MeasurePreserving (fun x => x*s) law law := by
  let μ := law.map (fun x => x*s)
  have hm : Measurable (fun x : Spin => x*s) := measurable_id.mul measurable_const
  have : IsProbabilityMeasure μ := ⟨by simp [μ,Measure.map_apply hm]⟩
  have : Measure.IsHaarMeasure law := by unfold law; infer_instance
  have he := Measure.isMulLeftInvariant_eq_smul μ law
  have h₁ := congrArg (fun ν : Measure Spin => ν Set.univ) he
  simp [Measure.smul_apply] at h₁
  exact ⟨hm,he.trans (by rw [h₁.symm,one_smul])⟩

def twist (u v t : Spin) := u*t*v

theorem preserve (u v : Spin) : MeasurePreserving (twist u v) law law :=
  (right v).comp (measurePreserving_mul_left law u)

theorem iso (u v x y : Spin) : dist (twist u v x) (twist u v y) = dist x y := by
  rw [twist,twist,FiniteRotation.spin_right,FiniteRotation.spin_left]

end Katznelson.Pairing
end
end

/-! ## Katznelson.MatchTilt -/

/-! Normalized real lines through a pure quaternion. Two distinct parameters cannot put the same point on the transverse part of a wall. -/
section
noncomputable section
namespace Katznelson.Pairing
open Finset MeasureTheory Spacer
open scoped ENNReal Quaternion

variable (u : ℍ) (φ : ℍ →ₗ[ℝ] ℝ)

theorem tilt_ne (hu : u.re = 0) (n : ℕ) : 1 + (n:ℝ) • u ≠ (0:ℍ) := by
  intro h
  have a := congrArg (fun p : ℍ => p.re) h
  simp [hu] at a

def tilt (hu : u.re = 0) (n : ℕ) : Spin :=
  ⟨‖1 + (n:ℝ) • u‖⁻¹ • (1 + (n:ℝ) • u),by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (tilt_ne u hu n))⟩

def edge (u : ℍ) (φ : ℍ →ₗ[ℝ] ℝ) :=
  {x : Spin | φ x.val = 0 ∧ φ (u*x.val) ≠ 0}

theorem edge_meas : MeasurableSet (edge u φ) := by
  have h := φ.continuous_of_finiteDimensional
  exact (isClosed_eq (h.comp continuous_subtype_val) continuous_const).measurableSet.inter
    (isClosed_eq (h.comp (continuous_const.mul continuous_subtype_val)) continuous_const).measurableSet.compl

theorem edge_step (hu : u.re = 0) (hs : u*u = -1) (n : ℕ) (x : Spin)
    (hx : tilt u hu n * x ∈ edge u φ) : φ x.val + n * φ (u*x.val) = 0 ∧ φ (u*x.val) ≠ 0 := by
  let c := ‖1 + (n:ℝ) • u‖⁻¹
  have hc : c ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (tilt_ne u hu n))
  change φ ((c • (1 + (n:ℝ) • u))*x.val) = 0 ∧
    φ (u*((c • (1 + (n:ℝ) • u))*x.val)) ≠ 0 at hx
  rw [smul_mul_assoc,add_mul,one_mul,smul_mul_assoc,map_smul,map_add,map_smul,
    smul_eq_mul,smul_eq_mul,mul_eq_zero] at hx
  have he := hx.1.resolve_left hc
  refine ⟨he,fun h => hx.2 ?_⟩
  rw [h,mul_zero,add_zero] at he
  rw [mul_smul_comm,mul_add,mul_smul_comm,← mul_assoc u u,hs,neg_one_mul,
    map_smul,map_add,map_smul,map_neg,h,he]
  simp


theorem edge_null (hu : u.re = 0) (hs : u*u = -1) : law (edge u φ) = 0 := by
  by_contra he
  have hp : 0 < law.real (edge u φ) := ENNReal.toReal_pos he (by finiteness)
  obtain ⟨N,hN⟩ := exists_nat_gt (1/law.real (edge u φ))
  let E := fun n => (fun x => tilt u hu n * x) ⁻¹' edge u φ
  have hd : (↑(range N) : Set ℕ).PairwiseDisjoint E := by
    rw [Set.pairwiseDisjoint_iff]
    rintro m _ n _ ⟨x,hx,hy⟩
    obtain ⟨hm,hnz⟩ := edge_step u φ hu hs m x hx
    obtain ⟨hn,_⟩ := edge_step u φ hu hs n x hy
    exact_mod_cast mul_right_cancel₀ hnz (add_left_cancel (hm.trans hn.symm))
  have hm (n : ℕ) : MeasurableSet (E n) :=
    (edge_meas u φ).preimage (measurePreserving_mul_left law _).measurable
  have hμ (n : ℕ) : law.real (E n) = law.real (edge u φ) :=
    congrArg ENNReal.toReal ((measurePreserving_mul_left law (tilt u hu n)).measure_preimage
      (edge_meas u φ).nullMeasurableSet)
  have hb : law.real (⋃ n ∈ range N, E n) ≤ 1 := by simp
  rw [measureReal_biUnion_finset hd (fun n _ => hm n)] at hb
  simp only [hμ,sum_const,card_range,nsmul_eq_mul] at hb
  exact (not_lt.mpr hb) ((div_lt_iff₀ hp).mp hN)

end Katznelson.Pairing
end
end

/-! ## Katznelson.MatchWall -/

/-! Haar gives no mass to any nontrivial real linear equation on the unit quaternions. -/
section
noncomputable section
namespace Katznelson.Pairing
open Finset MeasureTheory Spacer
open scoped ENNReal Quaternion

def east : ℍ := ⟨0,1,0,0⟩
def north : ℍ := ⟨0,0,0,1⟩

theorem basis (y : ℍ) :
    y.re • (1:ℍ) + y.imI • east + y.imJ • J + y.imK • north = y := by
  ext <;> simp [east,J,north]

theorem spans (φ : ℍ →ₗ[ℝ] ℝ) {x : Spin} (hx : φ x.val = 0)
    (ha : φ (east*x.val) = 0) (hb : φ (J*x.val) = 0) (hc : φ (north*x.val) = 0)
    (y : ℍ) : φ y = 0 := by
  have h : x.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  let z := y * x.val⁻¹
  have hz : z*x.val = y := by simp [z,h]
  rw [← hz,← basis z,add_mul,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,
    smul_mul_assoc,smul_mul_assoc,one_mul]
  simp only [map_add,map_smul,hx,ha,hb,hc,smul_zero,add_zero]

theorem flat_null (φ : ℍ →ₗ[ℝ] ℝ) (h : ∃ y, φ y ≠ 0) :
    law {x : Spin | φ x.val = 0} = 0 := by
  obtain ⟨y,hy⟩ := h
  have he : law (edge east φ) = 0 := edge_null _ _ rfl (by ext <;> norm_num [east])
  have hj : law (edge J φ) = 0 := edge_null _ _ rfl (by ext <;> norm_num [J])
  have hn : law (edge north φ) = 0 := edge_null _ _ rfl (by ext <;> norm_num [north])
  refine measure_mono_null ?_ (measure_union_null he (measure_union_null hj hn))
  intro x hx
  by_cases ha : φ (east*x.val) = 0
  · by_cases hb : φ (J*x.val) = 0
    · exact Or.inr (Or.inr ⟨hx,fun hc => hy (spans φ hx ha hb hc y)⟩)
    exact Or.inr (Or.inl ⟨hx,hb⟩)
  exact Or.inl ⟨hx,ha⟩

end Katznelson.Pairing
end
end

/-! ## Katznelson.MatchSign -/

/-! Signed coordinate forms are separated by a single quaternion. Their differences vanish on Haar null sets. -/
section
noncomputable section
namespace Katznelson.Pairing
open Finset MeasureTheory Spacer
open scoped ENNReal Quaternion

open Palette

def direction (a : Label) : ℍ →ₗ[ℝ] ℝ where
  toFun q := signed q a
  map_add' x y := by
    rcases a with ⟨⟨i,j⟩,s⟩
    cases i <;> cases j <;> cases s <;> simp [signed,coord,neg_add_rev,add_comm]
  map_smul' t x := by
    rcases a with ⟨⟨i,j⟩,s⟩
    cases i <;> cases j <;> cases s <;> simp [signed,coord]

theorem sign_sep : Function.Injective (signed ⟨1,2,3,4⟩) := by
  rintro ⟨⟨i,j⟩,s⟩ ⟨⟨u,v⟩,t⟩
  cases i <;> cases j <;> cases s <;> cases u <;> cases v <;> cases t <;>
    norm_num [signed,coord]

theorem tie_null {a b : Label} (hne : a ≠ b) :
    law {x : Spin | signed x.val a = signed x.val b} = 0 := by
  refine measure_mono_null ?_ (flat_null (direction a - direction b) ⟨⟨1,2,3,4⟩,
    sub_ne_zero.mpr (fun he => hne (sign_sep he))⟩)
  exact fun _ he => sub_eq_zero.mpr he

theorem sign_bound (a : Label) (p q : Spin) :
    signed p.val a - signed q.val a ≤ dist p q := by
  change direction a p.val - direction a q.val ≤ dist p.val q.val
  rw [← map_sub,dist_eq_norm]
  exact narrow _ _

end Katznelson.Pairing
end
end

/-! ## Katznelson.MatchTube -/

/-! Uniformly small neighborhoods of all decision walls. No continuity is required of the chosen tie-breaking rule. -/
section
noncomputable section
namespace Katznelson.Pairing
open Finset MeasureTheory Spacer
open scoped ENNReal Quaternion

open Palette Filter Topology

abbrev Duel := {p : Label × Label // p.1 ≠ p.2}

def gap (x : Spin) (d : Duel) :=
  |signed x.val d.val.1 - signed x.val d.val.2|

def tube (r : ℝ) := ⋃ d : Duel, {x : Spin | gap x d ≤ r}

theorem tube_meas (r : ℝ) : MeasurableSet (tube r) := by
  apply MeasurableSet.iUnion
  intro d
  have hc (a : Label) : Continuous (fun x : Spin => signed x.val a) :=
    (direction a).continuous_of_finiteDimensional.comp continuous_subtype_val
  exact (isClosed_le ((hc _).sub (hc _)).abs continuous_const).measurableSet

theorem tube_zero : law (tube 0) = 0 := by
  apply measure_iUnion_null
  intro d
  apply measure_mono_null _ (tie_null d.property)
  exact fun x hx => sub_eq_zero.mp (abs_nonpos_iff.mp hx)

theorem small (ε : ℝ) (hε : 0 < ε) : ∃ r : ℝ, 0 < r ∧ law.real (tube r) < ε := by
  let a (n : ℕ) := 1/((n:ℝ)+1)
  have ht : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd : Antitone (fun n => tube (a n)) := by
    intro m n h x hx
    obtain ⟨d,hd⟩ := Set.mem_iUnion.mp hx
    have hk : a n ≤ a m := by unfold a; gcongr
    exact Set.mem_iUnion.mpr ⟨d,le_trans hd hk⟩
  have hz : law (⋂ n, tube (a n)) = 0 := by
    apply measure_mono_null _ tube_zero
    intro x hx
    by_contra h
    have hb (d : Duel) : 0 < gap x d := lt_of_not_ge fun he =>
      h (Set.mem_iUnion.mpr ⟨d,he⟩)
    obtain ⟨n,hn⟩ := (eventually_all.mpr (fun d => ht.eventually (gt_mem_nhds (hb d)))).exists
    obtain ⟨d,hd⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx n)
    exact (not_lt.mpr hd) (hn d)
  have hh := tendsto_measure_iInter_atTop (μ:=law)
    (fun n => (tube_meas (a n)).nullMeasurableSet) hd ⟨0,by finiteness⟩
  rw [hz] at hh
  obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  exact ⟨a n,by unfold a; positivity, (ENNReal.toReal_lt_of_lt_ofReal hn)⟩

end Katznelson.Pairing
end
end

/-! ## Katznelson.MatchCover -/

/-! A coupling bound on arbitrary neighborhoods of rotated samples. Only the original ball probabilities enter the proof. -/
section
noncomputable section
namespace Katznelson.Pairing
open Finset MeasureTheory Spacer
open scoped ENNReal Quaternion

variable {m : ℕ} {f : Fin m → Spin} {δ α : ℝ}

theorem volume (hf : Coupled law f δ α) (u v : Spin)
    (I : Finset (Fin m)) {s : Set Spin} (hs : MeasurableSet s)
    (h : ∀ i ∈ I, ∀ x : Spin, dist (twist u v (f i)) x < δ → x ∈ s) :
    I.card/(m:ℝ) ≤ law.real s + α := by
  obtain ⟨K,hK,hc,hμ,he⟩ := hf
  let T := (twist u v) ⁻¹' s
  let bad (i : Fin m) := {x | δ ≤ dist (f i) x}
  have ha (i : Fin m) (hi : i ∈ I) :
      1/(m:ℝ) ≤ (K i).real T + (K i).real (bad i) := by
    rw [← hc i]
    refine (measureReal_mono ?_).trans (measureReal_union_le T (bad i))
    intro x _
    by_cases hx : δ ≤ dist (f i) x
    · exact Or.inr hx
    exact Or.inl (h i hi _ (by rw [iso];exact not_le.mp hx))
  have hb := sum_le_sum ha
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at hb
  have hu : ∑ i, (K i).real T = law.real s := by
    have ht : law T = law s := (preserve u v).measure_preimage hs.nullMeasurableSet
    unfold Measure.real
    rw [← ht,← hμ,Measure.finsetSum_apply,ENNReal.toReal_sum (by intros; finiteness)]
  apply hb.trans
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_).trans ?_
  · intros; positivity
  rw [sum_add_distrib,hu]
  exact add_le_add le_rfl he.le

end Katznelson.Pairing
end
end

/-! ## Katznelson.MatchHall -/

/-! Defect version of the finite marriage condition: add k auxiliary targets to every neighbourhood. -/
section
noncomputable section
namespace Katznelson.Pairing
open Finset MeasureTheory Spacer
open scoped ENNReal Quaternion

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

theorem padded (f : I → Finset I) (h : ∀ s : Finset I, s.card ≤ (s.biUnion f).card + k) :
    ∃ g : I → I ⊕ Fin k, Function.Injective g ∧
      ∀ x y, g x = Sum.inl y → y ∈ f x := by
  let t (x : I) := (f x).disjSum (univ : Finset (Fin k))
  have hc (s : Finset I) : s.card ≤ (s.biUnion t).card := by
    rcases s.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp
    have hs : (s.biUnion f).disjSum (univ : Finset (Fin k)) ⊆ s.biUnion t := by
      rintro (y|i) hy
      · obtain ⟨z,hz,h⟩ := mem_biUnion.mp (inl_mem_disjSum.mp hy)
        exact mem_biUnion.mpr ⟨z,hz,inl_mem_disjSum.mpr h⟩
      exact mem_biUnion.mpr ⟨x,hx,inr_mem_disjSum.mpr (mem_univ _)⟩
    apply le_trans _ (card_le_card hs)
    simpa using h s
  obtain ⟨g,hg,he⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hc
  refine ⟨g,hg,fun x y hx => ?_⟩
  have hv := he x
  rw [hx] at hv
  exact inl_mem_disjSum.mp hv

theorem fill (f : I → Finset I) (h : ∀ s : Finset I, s.card ≤ (s.biUnion f).card + k) :
    ∃ σ : Equiv.Perm I, ∀ C : Finset I, (∀ i ∈ C, σ i ∉ f i) → C.card ≤ k := by
  obtain ⟨g,hg,hm⟩ := padded f h
  let J := {i : I // ∃ y, g i = Sum.inl y}
  let w : J → I := fun j => j.property.choose
  have he (j : J) : g j = Sum.inl (w j) := j.property.choose_spec
  have hi : Function.Injective w := fun j l e =>
    Subtype.ext (hg ((he j).trans (by rw [e,he l])))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun j : J => j.val) w
    Subtype.val_injective hi
  refine ⟨σ,fun C hc => ?_⟩
  have aux (i : C) : ∃ a, g i.val = Sum.inr a := by
    cases h' : g i.val with
    | inr a => exact ⟨_,rfl⟩
    | inl b =>
      let j : J := ⟨i.val,b,h'⟩
      exact (hc i.val i.property (hm _ _ ((he j).trans (congrArg Sum.inl (hσ j).symm)))).elim
  choose v hv using aux
  have hinj : Function.Injective v := fun i j e =>
    Subtype.ext (hg ((hv i).trans (by rw [e,hv j])))
  simpa using Fintype.card_le_of_injective _ hinj

end Katznelson.Pairing
end
end

/-! ## Katznelson.MatchNear -/

/-! Hall deficit from the disjoint neighborhoods of a subset and of the non-neighbors of that subset. The two coupling errors are paid exactly once. -/
section
noncomputable section
namespace Katznelson.Pairing
open Finset MeasureTheory Spacer
open scoped ENNReal Quaternion

variable {m : ℕ} {f : Fin m → Spin} {δ α : ℝ}

def neighbours (δ : ℝ) (f g : Fin m → Spin) (i : Fin m) :=
  univ.filter (fun j => dist (f i) (g j) < 2*δ)

def cloud (δ : ℝ) (f : Fin m → Spin) (s : Finset (Fin m)) :=
  ⋃ i ∈ s, Metric.ball (f i) δ

theorem cloud_measurable (s : Finset (Fin m)) :
    MeasurableSet (cloud δ f s) :=
  (isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => Metric.isOpen_ball))).measurableSet

theorem covers (s : Finset (Fin m)) (i : Fin m) (hi : i ∈ s) (x : Spin)
    (h : dist (f i) x < δ) : x ∈ cloud δ f s :=
  Set.mem_iUnion₂.mpr ⟨i,hi,Metric.mem_ball.mpr (by rwa [dist_comm])⟩

theorem separated (f g : Fin m → Spin) (s : Finset (Fin m)) :
    Disjoint (cloud δ f s) (cloud δ g (s.biUnion (neighbours δ f g))ᶜ) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,ha⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨j,hj,hb⟩ := Set.mem_iUnion₂.mp hy
  apply (mem_compl.mp hj)
  refine mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  rw [two_mul]
  exact (dist_triangle _ x _).trans_lt (add_lt_add
    (by rw [dist_comm]; exact Metric.mem_ball.mp ha) (Metric.mem_ball.mp hb))

theorem deficit (hm : 0 < m) (hf : Coupled law f δ α) (u v u' v' : Spin)
    (s : Finset (Fin m)) :
    s.card ≤ (s.biUnion (neighbours δ (twist u v ∘ f) (twist u' v' ∘ f))).card +
      ⌊2*α*m⌋₊ := by
  let t := s.biUnion (neighbours δ (twist u v ∘ f) (twist u' v' ∘ f))
  let L := cloud δ (twist u v ∘ f) s
  let R := cloud δ (twist u' v' ∘ f) tᶜ
  have hc : law.real L + law.real R ≤ 1 := by
    rw [← measureReal_union (show Disjoint L R from separated _ _ _) (cloud_measurable _)]
    simp
  have hl := volume hf u v s (show MeasurableSet L from cloud_measurable _) (covers _)
  have hr := volume hf u' v' tᶜ (show MeasurableSet R from cloud_measurable _) (covers _)
  rw [div_le_iff₀ (by positivity : (0:ℝ) < m)] at hl hr
  have he : ((tᶜ.card:ℝ)) + t.card = m := by
    exact_mod_cast (card_compl_add_card t).trans (Fintype.card_fin m)
  change s.card ≤ t.card + _
  rcases le_total s.card t.card with h|h
  · omega
  rw [add_comm,← Nat.sub_le_iff_le_add]
  apply Nat.le_floor
  rw [Nat.cast_sub h]
  linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg m)]


theorem pair (hm : 0 < m) (hf : Coupled law f δ α) (ha : 0 ≤ α) (u v u' v' : Spin) :
    ∃ σ : Equiv.Perm (Fin m), ∀ C : Finset (Fin m),
      (∀ i ∈ C, 2*δ ≤ dist (twist u v (f i)) (twist u' v' (f (σ i)))) →
        (C.card:ℝ) ≤ 2*α*m := by
  obtain ⟨σ,hσ⟩ := fill _ (deficit hm hf u v u' v')
  refine ⟨σ,fun C hC => le_trans ?_ (Nat.floor_le (by positivity : 0 ≤ 2*α*m))⟩
  norm_cast
  apply hσ
  exact fun i hi he => not_lt.mpr (hC i hi) (mem_filter.mp he).2

end Katznelson.Pairing
end
end

/-! ## Katznelson.MatchStable -/

/-! Any way of choosing largest signed coordinates is locally stable away from a small exceptional fraction of each translated sample list. -/
section
noncomputable section
namespace Katznelson.Pairing
open Finset MeasureTheory Spacer
open scoped ENNReal Quaternion

open Palette

def Safe (r : ℝ) (x : Spin) := ∀ y, dist x y < r → label x = label y

theorem danger {r : ℝ} {x : Spin} (h : ¬Safe r x) (z : Spin) (hz : dist x z < r) :
    z ∈ tube (4*r) := by
  unfold Safe at h
  push Not at h
  obtain ⟨y,hy,he⟩ := h
  have a : signed x.val (label y) ≤ signed x.val (label x) := (widest x).choose_spec _
  have b : signed y.val (label x) ≤ signed y.val (label y) := (widest y).choose_spec _
  have h1 := sign_bound (label x) z y
  have h2 := sign_bound (label y) y z
  have h3 := sign_bound (label x) x z
  have h4 := sign_bound (label y) z x
  refine Set.mem_iUnion.mpr ⟨⟨(label x,label y),he⟩,?_⟩
  change |signed z.val (label x) - signed z.val (label y)| ≤ 4*r
  rw [dist_comm z y] at h1
  rw [dist_comm z x] at h4
  have h5 := dist_triangle y x z
  rw [dist_comm y x] at h5
  rw [abs_le]
  constructor <;> linarith

theorem unstable {m : ℕ} {f : Fin m → Spin} {δ α r : ℝ}
    (hm : 0 < m) (hf : Coupled law f δ α) (hr : δ ≤ r) (hs : law.real (tube (4*r)) < α)
    (u v : Spin) (C : Finset (Fin m))
    (hC : ∀ i ∈ C, ¬Safe r (twist u v (f i))) : (C.card:ℝ) ≤ 2*α*m := by
  have h := volume hf u v C (tube_meas (4*r))
    (fun i hi z hz => danger (hC i hi) z (hz.trans_le hr))
  rw [div_le_iff₀ (by positivity : (0:ℝ) < m)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

end Katznelson.Pairing
end
end

/-! ## Katznelson.ListMean -/

/-! Elementary averages, with no implicit sampling or integration on an infinite product. -/
section
noncomputable section
namespace Katznelson.Lists
open Finset

variable {X Y : Type} [Fintype X] [Fintype Y] {f g : X → ℝ} {r a : ℝ}

def E (f : X → ℝ) := (∑ i, f i) / Fintype.card X

theorem congr (h : ∀ i, f i = g i) : E f = E g := by rw [funext h]

theorem E_const [Nonempty X] (r : ℝ) : E (fun _ : X => r) = r := by
  simp only [E,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem E_move (e : X ≃ Y) (g : Y → ℝ) : E (fun i => g (e i)) = E g := by
  rw [E,E,Equiv.sum_comp e g,Fintype.card_congr e]

theorem E_prod (f : X × Y → ℝ) :
    E f = E (fun i => E (fun j => f (i,j))) := by
  unfold E
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← sum_div]
  ring

theorem E_swap (f : X → Y → ℝ) :
    E (fun i => E (f i)) = E (fun j => E (fun i => f i j)) := by
  unfold E
  rw [← sum_div,← sum_div,sum_comm]
  ring

theorem E_add (f g : X → ℝ) : E (fun i => f i + g i) = E f + E g := by
  simp only [E,sum_add_distrib,add_div]

theorem E_sub (f g : X → ℝ) : E (fun i => f i - g i) = E f - E g := by
  simp only [E,sum_sub_distrib,sub_div]

theorem E_mul (a : ℝ) (f : X → ℝ) : E (fun i => a * f i) = a * E f := by
  simp only [E,← mul_sum,mul_div_assoc]

theorem E_sum (g : Y → X → ℝ) : E (fun i => ∑ j, g j i) = ∑ j, E (g j) := by
  unfold E
  rw [sum_comm,sum_div]

theorem E_mono (h : ∀ i, f i ≤ g i) : E f ≤ E g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)

theorem E_abs (f : X → ℝ) : |E f| ≤ E (fun i => |f i|) := by
  rw [E,E,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

theorem E_bound [Nonempty X] (h : ∀ i, |f i| ≤ r) : |E f| ≤ r :=
  (E_abs f).trans ((E_mono h).trans_eq (E_const _))

end Katznelson.Lists
end
end

/-! ## Katznelson.ListMesh -/

/-! The error budget pays once for each matched slot and once for each tested label at every time in the observation window. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

abbrev Wing (t : ℕ) := (i : Fin t) × Fin (q i.val)
abbrev Axle := Bool × Bool
abbrev Slot (t : ℕ) := Axle ⊕ (Bool × Wing t)

def window (t : ℕ) := Icc (-(t:ℤ)) t
def rate (t : ℕ) : ℝ := 1/((t:ℝ)+1)

def costAt (t : ℕ) (α : ℝ) : ℝ :=
  Fintype.card (Slot t) * (2*α) + Fintype.card Axle * (2*α)

theorem choose_error (t : ℕ) :
    ∃ α : ℝ, 0 < α ∧ (window t).card * costAt t α ≤ rate t := by
  let M : ℝ := (window t).card * (Fintype.card (Slot t) * (2:ℝ) + Fintype.card Axle * 2)
  have hm : 0 ≤ M := by unfold M; positivity
  have hr : 0 < rate t := by unfold rate; positivity
  refine ⟨rate t/(M+1),by positivity,?_⟩
  have h := mul_le_mul_of_nonneg_right (show M ≤ M+1 by linarith)
    (by positivity : 0 ≤ rate t / (M+1))
  rw [mul_div_cancel₀ _ (by positivity : M+1 ≠ 0)] at h
  unfold costAt
  convert h using 1
  unfold M
  ring

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListOften -/

/-! Failure fractions, a union bound over an arbitrary finite index set and conversion from cardinality. -/
section
noncomputable section
namespace Katznelson.Lists
open Finset

variable {X Y : Type} [Fintype X] [Fintype Y] {p q : X → Prop} {r s : ℝ}

open scoped Classical

def miss (p : Prop) : ℝ := if p then 0 else 1

theorem miss_of {p : Prop} (h : p) : miss p = 0 := ite_eq_left h
theorem miss_not {p : Prop} (h : ¬p) : miss p = 1 := ite_eq_right h
theorem miss_pos (p : Prop) : 0 ≤ miss p := by unfold miss; split <;> norm_num

def Often (r : ℝ) (p : X → Prop) := E (fun i => miss (p i)) ≤ r

theorem Often.mono (h : Often r p) (g : ∀ i, p i → q i) : Often r q := by
  refine le_trans (E_mono ?_) h
  intro i
  by_cases hi : q i
  · rw [miss_of hi]; exact miss_pos _
  rw [miss_not hi,miss_not (mt (g i) hi)]

theorem Often.weaken (h : Often r p) (e : r ≤ s) : Often s p := le_trans h e

theorem Often.both (h : Often r p) (k : Often s q) :
    Often (r+s) (fun i => p i ∧ q i) := by
  unfold Often at *
  refine le_trans (E_mono (g:=fun i => miss (p i) + miss (q i)) ?_) ?_
  · intro i
    by_cases hp : p i <;> by_cases hq : q i <;> simp [miss,hp,hq]
  rw [E_add]
  exact add_le_add h k

theorem simultaneous (f : Y → X → Prop) (h : ∀ j, Often r (f j)) :
    Often (Fintype.card Y * r) (fun i => ∀ j, f j i) := by
  unfold Often at *
  refine le_trans (E_mono (g:=fun i => ∑ j, miss (f j i)) ?_) ?_
  · intro i
    by_cases hi : ∀ j, f j i
    · rw [miss_of hi]
      exact sum_nonneg (fun _ _ => miss_pos _)
    rw [miss_not hi]
    push Not at hi
    obtain ⟨j,hj⟩ := hi
    exact (miss_not hj).symm.le.trans (single_le_sum (f:=fun j => miss (f j i))
      (fun _ _ => miss_pos _) (mem_univ j))
  rw [E_sum (fun j i => miss (f j i))]
  simpa using sum_le_sum (s:=univ) (fun j _ => h j)

theorem by_count [Nonempty X] (h : ∀ s : Finset X, (∀ i ∈ s, ¬p i) →
    (s.card:ℝ) ≤ r * Fintype.card X) : Often r p := by
  rw [Often,E,div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card X)]
  let s := univ.filter (fun i => ¬p i)
  have he (i : X) : miss (p i) = if ¬p i then 1 else 0 := by
    by_cases hi : p i <;> simp [miss,hi]
  simp only [he,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact h s (fun _ hi => (mem_filter.mp hi).2)

end Katznelson.Lists
end
end

/-! ## Katznelson.ListExchange -/

/-! Exchange a fresh independent coordinate and bound the discrepancy of arbitrary bounded observables. -/
section
noncomputable section
namespace Katznelson.Lists
open Finset

variable {X Y : Type} [Fintype X] [Fintype Y] {p : X → Prop} {r : ℝ}

theorem exchange [Nonempty X] [Nonempty Y] (e : X × Y ≃ X × Y)
    (h : ∀ x, Often r (fun y => p (e (x,y)).1)) : Often r p := by
  let f (a : X × Y) := miss (p a.1)
  have he := E_move e f
  rw [E_prod,E_prod f] at he
  have hk : E (fun i => E (fun j => f (i,j))) = E (fun i => miss (p i)) :=
    congr (fun x => E_const (X:=Y) (miss (p x)))
  rw [hk] at he
  rw [Often,← he]
  exact (E_mono (g:=fun _ => r) h).trans_eq (E_const _)

theorem across [Nonempty X] {f g : X → ℝ} {a b : ℝ}
    (h : Often r p) (hf : ∀ x, |f x| ≤ b) (hg : ∀ x, |g x| ≤ b)
    (ha : 0 ≤ a) (k : ∀ x, p x → |f x - g x| ≤ a) :
    |E f - E g| ≤ a + 2*b*r := by
  have hb := (abs_nonneg _).trans (hf (Classical.arbitrary X))
  rw [← E_sub]
  refine (E_abs _).trans ((E_mono (g:=fun i => a + 2*b*miss (p i)) ?_).trans ?_)
  · intro i
    by_cases hi : p i
    · simpa [miss_of hi] using k i hi
    rw [miss_not hi]
    linarith [abs_sub (f i) (g i),hf i,hg i]
  rw [E_add,E_const,E_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))

end Katznelson.Lists
end
end

/-! ## Katznelson.ListTargets -/

/-! Choose the tolerance for all pre-existing walks by a finite minimum and the sample list by the Haar spacer lemma. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

def Targets (t : ℕ) (r δ : ℝ) : Prop :=
  ∀ i < t, ∀ j < q i, ∀ (g : ℕ → Gate) (h : ℕ → Spin) (v v' : Spin),
    dist v v' < 2*δ → dist (walk (t-i) g h v) (walk (t-i) g h v') <
      share (share (r/2) i) j

theorem choose_mesh (t : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ 2*δ ≤ r/2 ∧ Targets t r δ := by
  classical
  have hp (w : Wing t) : 0 < share (share (r/2) w.1) w.2 := by unfold share; positivity
  choose d hd hg using fun w : Wing t => control (t-w.1) _ (hp w)
  let S := insert (r/2) (univ.image d)
  have hn : S.Nonempty := insert_nonempty _ _
  have hm : 0 < S.min' hn := by
    rcases mem_insert.mp (S.min'_mem hn) with he|he
    · rw [he]; positivity
    obtain ⟨w,_,hw⟩ := mem_image.mp he
    rw [← hw]
    exact hd w
  refine ⟨S.min' hn/2,by positivity,?_,?_⟩
  · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact min'_le S _ (mem_insert_self ..)
  intro i hi j hj g f x y h
  let w : Wing t := ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  apply hg w g f
  have he : S.min' hn ≤ d w := min'_le S _ (mem_insert_of_mem (mem_image_of_mem d (mem_univ _)))
  linarith

structure Mesh (t : ℕ) where
  m : ℕ
  f : Fin m → Spin
  pos : 0 < m
  α : ℝ
  δ : ℝ
  r : ℝ
  ha : 0 < α
  hd : 0 < δ
  hr : 0 < r
  budget : (window t).card * costAt t α ≤ rate t
  scale : 2*δ ≤ r/2
  targets : Targets t r δ
  law : Spacer.Coupled Spacer.law f δ α
  safe : Spacer.law.real (Pairing.tube (4*r)) < α

theorem possible (t : ℕ) : Nonempty (Mesh t) := by
  obtain ⟨α,ha,hb⟩ := choose_error t
  obtain ⟨u,hu,hs⟩ := Pairing.small α ha
  obtain ⟨δ,hd,hc,ht⟩ := choose_mesh t (u/4) (by positivity)
  obtain ⟨m,f,hm,hf⟩ := Spacer.spacer hd ha
  exact ⟨⟨m,_,by omega,α,δ,u/4,ha,hd,by positivity,hb,hc,ht,hf.2.2 0,by
    rwa [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]⟩⟩

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListDraw -/

/-! Independent slots are full function spaces. Exchanging a single entry justifies each marginal bound even when test data depend on every other entry. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

variable {t : ℕ}

namespace Mesh

variable (M : Mesh t)

abbrev Draw := Slot t → Fin M.m

instance draw_nonempty : Nonempty M.Draw := ⟨fun _ => ⟨0,M.pos⟩⟩

def pick (x : M.Draw) (a : Slot t) := M.f (x a)

def refresh (s : Slot t) (x : M.Draw × Fin M.m) : M.Draw × Fin M.m :=
  (Function.update x.1 s x.2,x.1 s)

theorem draw_often (s : Slot t) {p : M.Draw → Prop} {r : ℝ}
    (h : ∀ x : M.Draw, Often r (fun i => p (Function.update x s i))) : Often r p := by
  have : Nonempty (Fin M.m) := ⟨⟨0,M.pos⟩⟩
  have hi : Function.Involutive (M.refresh s) := by
    rintro ⟨x,i⟩
    simp [refresh]
  exact exchange hi.toPerm h

def redraw (σ : Slot t → Equiv.Perm (Fin M.m)) : Equiv.Perm M.Draw where
  toFun x s := σ s (x s)
  invFun y s := (σ s).symm (y s)
  left_inv x := funext fun s => (σ s).symm_apply_apply (x s)
  right_inv y := funext fun s => (σ s).apply_symm_apply (y s)

def marks (u v : Slot t → Spin) (x : M.Draw) (s : Slot t) :=
  Pairing.twist (u s) (v s) (M.pick x s)

theorem align (u v u' v' : Slot t → Spin) :
    ∃ σ : Equiv.Perm M.Draw, Often (Fintype.card (Slot t) * (2*M.α)) (fun x =>
      ∀ s, dist (M.marks u v x s) (M.marks u' v' (σ x) s) < 2*M.δ) := by
  choose f hf using fun s => Pairing.pair M.pos M.law M.ha.le (u s) (v s) (u' s) (v' s)
  refine ⟨M.redraw f,simultaneous (fun s x =>
    dist (M.marks u v x s) (M.marks u' v' (M.redraw f x) s) < 2*M.δ) ?_⟩
  intro s
  apply M.draw_often s
  intro x
  have : Nonempty (Fin M.m) := ⟨⟨0,M.pos⟩⟩
  apply by_count
  intro C hC
  rw [Fintype.card_fin]
  apply hf s C
  intro i hi
  simpa [marks,pick,redraw] using hC i hi

end Mesh

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListSafe -/

/-! Combining the simultaneous matching and the conditional stability estimates. Only the first sample needs to avoid the decision walls. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

variable {t : ℕ}

namespace Mesh

variable (M : Mesh t)

def Flexible (g : M.Draw → Axle → Spin) :=
  ∀ s x, ∃ u v, ∀ i, g (Function.update x (Sum.inl s) i) s = Pairing.twist u v (M.f i)

theorem stays {g : M.Draw → Axle → Spin} (h : M.Flexible g) :
    Often (Fintype.card Axle * (2*M.α)) (fun x => ∀ s, Pairing.Safe M.r (g x s)) := by
  apply simultaneous (fun s x => Pairing.Safe M.r (g x s))
  intro s
  apply M.draw_often (Sum.inl s)
  intro x
  obtain ⟨u,v,he⟩ := h s x
  have : Nonempty (Fin M.m) := ⟨⟨0,M.pos⟩⟩
  apply by_count
  intro C hC
  rw [Fintype.card_fin]
  apply Pairing.unstable M.pos M.law (by linarith [M.scale,M.hd]) M.safe u v
  intro i hi
  rw [← he]
  exact hC i hi

def Aligned (u v u' v' : Slot t → Spin) (x y : M.Draw) :=
  ∀ s, dist (M.marks u v x s) (M.marks u' v' y s) < 2*M.δ

theorem all_labels {g g' : M.Draw → Axle → Spin}
    (h : M.Flexible g) {σ : Equiv.Perm M.Draw} {u v u' v' : Slot t → Spin}
    (ha : Often (Fintype.card (Slot t) * (2*M.α)) (fun x => M.Aligned u v u' v' x (σ x)))
    (he : ∀ x y, M.Aligned u v u' v' x y → ∀ s, dist (g x s) (g' y s) < M.r) :
    Often (costAt t M.α) (fun x => ∀ s, label (g x s) = label (g' (σ x) s)) := by
  exact (ha.both (M.stays h)).mono (fun x hx s => hx.2 s _ (he _ _ hx.1 s))

end Mesh

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListMachine -/

/-! Separating the lower deterministic circuit from its incoming randomly matched quaternion values. The terminal multipliers each occur exactly once. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

structure Lower where
  gate : Bool → ℕ → ℕ → ℕ → Gate
  h : Bool → ℕ → ℕ → ℕ → Spin
  c : Bool → ℕ → Spin
  g : Bool → ℕ → Spin

structure Upper (t : ℕ) where
  u : Slot t → Spin
  v : Slot t → Spin

variable {t : ℕ}
namespace Mesh
variable (M : Mesh t) (L : Lower) (U : Upper t) (x : M.Draw)

def feed (a : Bool) (i j : ℕ) : Spin :=
  if hi : i < t then
    if hj : j < q i then
      M.marks U.u U.v x (.inr (a,⟨⟨i,hi⟩,⟨j,hj⟩⟩))
    else 1
  else 1

def early (a : Bool) (i j : ℕ) : Spin :=
  walk (t-i) (L.gate a i j) (L.h a i j) (M.feed U x a i j)

def line (a : Bool) (i : ℕ) : Spin :=
  chain (q i) (M.early L U x a i) * L.g a i

def machine (s : Axle) : Spin :=
  (if s.2 then chain t (L.c s.1) else chain t (M.line L U x s.1)) *
    M.marks U.u U.v x (.inl s)

theorem line_fixed (s : Axle) (b : Fin M.m) (a : Bool) :
    M.line L U (Function.update x (.inl s) b) a = M.line L U x a := by
  have he : M.feed U (Function.update x (.inl s) b) a = M.feed U x a := by
    funext i j
    simp [feed,marks,pick]
  funext i
  unfold line early
  rw [he]

theorem flexible : M.Flexible (M.machine L U) := by
  intro s x
  let a := if s.2 then chain t (L.c s.1) else chain t (M.line L U x s.1)
  refine ⟨a * U.u (.inl s),U.v (.inl s),fun i => ?_⟩
  unfold machine
  rw [M.line_fixed]
  simp [a,marks,pick,Pairing.twist,mul_assoc]

end Mesh

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListDistance -/

/-! One and the same permutation works for every common lower circuit. The exceptional set may vary with that circuit. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

variable {t : ℕ}

namespace Mesh

variable (M : Mesh t)

variable (L : Lower) {U U' : Upper t} {x y : M.Draw}

theorem early_bound (h : M.Aligned U.u U.v U'.u U'.v x y)
    (a : Bool) {i j : ℕ} (hi : i < t) (hj : j < q i) :
    dist (M.early L U x a i j) (M.early L U' y a i j) ≤
      share (share (M.r/2) i) j := by
  apply le_of_lt
  apply M.targets i hi j hj
  simp only [feed,dite_eq_left hi,dite_eq_left hj]
  exact h _

theorem row_bound (h : M.Aligned U.u U.v U'.u U'.v x y)
    (a : Bool) {i : ℕ} (hi : i < t) :
    dist (M.line L U x a i) (M.line L U' y a i) ≤ share (M.r/2) i := by
  rw [line,line,FiniteRotation.spin_right]
  exact (chain_dist _ _ _ (share (share (M.r/2) i)) (fun _ hj =>
    M.early_bound L h a hi hj)).trans (cap (by have := M.hr; unfold share; positivity) _)

theorem out_bound (h : M.Aligned U.u U.v U'.u U'.v x y) (s : Axle) :
    dist (M.machine L U x s) (M.machine L U' y s) < M.r := by
  have hc : dist (chain t (M.line L U x s.1)) (chain t (M.line L U' y s.1)) ≤ M.r/2 :=
    (chain_dist _ _ _ (share (M.r/2)) (fun _ hi => M.row_bound L h _ hi)).trans
      (cap (by have := M.hr; positivity) _)
  unfold machine
  refine (mul_dist _ _ _ _).trans_lt ?_
  have hm := (h (Sum.inl s)).trans_le M.scale
  split
  · rw [dist_self]
    linarith [M.hr]
  linarith

theorem pair_all (U U' : Upper t) :
    ∃ σ : Equiv.Perm M.Draw, ∀ L : Lower, Often (costAt t M.α) (fun x =>
       ∀ s, label (M.machine L U x s) = label (M.machine L U' (σ x) s)) := by
  obtain ⟨σ,hσ⟩ := M.align U.u U.v U'.u U'.v
  refine ⟨σ,fun L => M.all_labels (M.flexible L U) (u:=U.u) (v:=U.v)
    (u':=U'.u) (v':=U'.v) hσ ?_⟩
  exact fun _ _ h => M.out_bound L (U:=U) (U':=U') h

end Mesh

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListChop -/

/-! Splitting at a pivot without commuting any two quaternion factors. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

variable {k n : ℕ}

/-- Omit all factors through the pivot k. -/
def after (k n : ℕ) (f : ℕ → Spin) :=
  chain n (fun i => if k < i then f i else 1)

theorem chain_eq (f g : ℕ → Spin) (h : ∀ i < n, f i = g i) :
    chain n f = chain n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain,chain,ih (fun i hi => h i (by omega)),h n (by omega)]

theorem after_eq (f g : ℕ → Spin) (h : ∀ i, k < i → i < n → f i = g i) :
    after k n f = after k n g := by
  apply chain_eq
  intro i hi
  split
  · rw [h i (by assumption) hi]
  rfl

theorem chop (f : ℕ → Spin) (hk : k < n) :
    chain n f = chain k f * (f k * after k n f) := by
  unfold after
  induction n with
  | zero => omega
  | succ n ih =>
    rw [chain,chain]
    by_cases he : k = n
    · subst n
      have one (m : ℕ) (h : m ≤ k) :
          chain m (fun i => if k < i then f i else 1) = 1 := by
        induction m with
        | zero => rfl
        | succ m hi => rw [chain,hi (by omega),ite_eq_right (show ¬ k < m by omega),one_mul]
      rw [one k le_rfl,ite_eq_right (lt_irrefl _),one_mul,mul_one]
    rw [ih (by omega),ite_eq_left (show k < n by omega)]
    simp only [mul_assoc]

theorem pieces {B : Type} [AddCommMonoid B] (f : ℕ → B) (hk : k < n) :
    ∑ i ∈ range n, f i = (∑ i ∈ range k, f i) + f k + ∑ i ∈ Ico (k+1) n, f i := by
  rw [← sum_range_succ, sum_range_add_sum_Ico _ (by omega : k+1 ≤ n)]

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListSuffix -/

/-! Suffix of the nonlinear backward walk. The rank of a gate is its offset plus the initial row number. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

variable {k n : ℕ} {g g' : ℕ → Gate} {h h' : ℕ → Spin}

def tailWalk (k : ℕ) : ℕ → (ℕ → Gate) → (ℕ → Spin) → Spin → Spin
  | 0,_,_,v => v
  | n+1,g,h,v => if k < n then tailWalk k n g h (transform n (g n) v * h n) else v

theorem walk_eq (hg : ∀ i < n, g i = g' i) (hh : ∀ i < n, h i = h' i) (v : Spin) :
    walk n g h v = walk n g' h' v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [walk,walk,hg n (by omega),hh n (by omega)]
    exact ih (fun i hi => hg i (by omega)) (fun i hi => hh i (by omega)) _

theorem tail_eq (hg : ∀ i, k < i → i < n → g i = g' i)
    (hh : ∀ i, k < i → i < n → h i = h' i) (v : Spin) :
    tailWalk k n g h v = tailWalk k n g' h' v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [tailWalk,tailWalk]
    split
    · rw [hg n (by assumption) (by omega),hh n (by assumption) (by omega)]
      exact ih (fun i hi hj => hg i hi (by omega)) (fun i hi hj => hh i hi (by omega)) _
    rfl

theorem break_walk (hk : k < n) (g : ℕ → Gate) (h : ℕ → Spin) (v : Spin) :
    walk n g h v = walk k g h (transform k (g k) (tailWalk k n g h v) * h k) := by
  induction n generalizing v with
  | zero => omega
  | succ n ih =>
    rw [walk,tailWalk]
    split
    · exact ih (by omega) _
    have he : k = n := by omega
    subst k
    rfl

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListLayout -/

/-! Actual rank tables and randomizing digits. The full index set, including multiplicities, is in bijection with shifts, draws and unused padding. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

def table (t : ℕ) : Mesh t := Classical.choice (possible t)

abbrev Hand (t : ℕ) := (table t).Draw
abbrev Data (A : Fleet) (t : ℕ) := (Prior A t × Reading.Code) × Hand t
abbrev Shift (A : Fleet) (t : ℕ) := Prior A t × Reading.Code × Carry.Tags
abbrev Extra := Fin 101 × Gray.key.R

abbrev deck (A : Fleet) : Deck where
  F t := Gray.radix (Data A t)
  long t := Gray.big (Data A t)
  mark t := Gray.mark (Data A t)
  slow t := Gray.quiet (Data A t)

def unitH {t : ℕ} (x : Hand t) (a : Bool) (i j : ℕ) :=
  if hi : i < t then
    if hj : j < q i then
      (table t).pick x (.inr (a,⟨⟨i,hi⟩,⟨j,hj⟩⟩))
    else 1
  else 1

def noiseAt {A : Fleet} {t : ℕ} (d : Data A t) : Noise A t where
  earlier := d.1.1
  code := d.1.2
  c a := (table t).pick d.2 (.inl (a,true))
  g a := (table t).pick d.2 (.inl (a,false))
  h := unitH d.2

def layout (A : Fleet) : Layout A where
  deck := deck A
  noise t i := noiseAt (Gray.data (Data A t) i)

variable {A : Fleet} {t : ℕ}

def shuffle (A : Fleet) (t : ℕ) :
    Shift A t × Hand t × Extra ≃ (Data A t × Fin 101) × Carry.Tags × Gray.key.R where
  toFun w := ((((w.1.1,w.1.2.1),w.2.1),w.2.2.1),w.1.2.2,w.2.2.2)
  invFun z := ((z.1.1.1.1,z.1.1.1.2,z.2.1),z.1.1.2,z.1.2,z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def pack (A : Fleet) (t : ℕ) :
    Shift A t × Hand t × Extra ≃ Fin ((deck A).F t) :=
  (shuffle A t).trans (Gray.grid (Data A t)).symm

def place (s : Shift A t) (x : Hand t) (e : Extra) : ℤ := (pack A t (s,x,e)).val

theorem unpack (s : Shift A t) (x : Hand t) (e : Extra) :
    (layout A).noise t (place s x e) = noiseAt ((s.1,s.2.1),x) ∧
    (deck A).mark t (place s x e) = s.2.2 := by
  change noiseAt (Gray.data (Data A t) _) = _ ∧ Gray.mark (Data A t) _ = _
  unfold Gray.data Gray.mark place pack
  simp only [Gray.inverse,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact ⟨rfl,rfl⟩

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListRoof -/

/-! Fix the high digits of the block and the ordinary digits of the pivot. The randomizing digit never changes a mask at or above the pivot. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

structure Roof (t : ℕ) where
  n : ℕ
  above : t < n
  z : Digits

variable {t : ℕ}
namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

def mix : Digits where
  w i := if i < t then b.w i else R.z.w i
  x i := if i < t then b.x i else R.z.x i
  d i := if i < t then b.d i else if i = t then d else R.z.d i

theorem low {i : ℕ} (hi : i < t) : (R.mix b d).w i = b.w i ∧
    (R.mix b d).x i = b.x i ∧ (R.mix b d).d i = b.d i := by simp [mix,hi]

theorem high {i : ℕ} (hi : t ≤ i) :
    (R.mix b d).w i = R.z.w i ∧ (R.mix b d).x i = R.z.x i := by
  simp [mix,not_lt.mpr hi]

theorem beyond {i : ℕ} (hi : t < i) : (R.mix b d).d i = R.z.d i := by
  simp [mix,hi.ne',not_lt.mpr hi.le]

theorem pivot : (R.mix b d).d t = d := by simp [mix]

end Roof

open Routing.Layout
variable {A : Fleet} (h : Ready A)

theorem pour_eq {z y : Digits} {i : ℕ} (hx : z.x i = y.x i) (hd : z.d i = y.d i) :
    (layout A).pour h z i = (layout A).pour h y i := by
  simp only [pour,current,hx,hd]

theorem pour_zero (z : Digits) {i j : ℕ} (hij : i ≤ j) :
    (layout A).pour h z i j = 0 := by simp [pour,spill,not_lt.mpr hij]

theorem upper_mask (R : Roof t) (b : Digits) (d : ℤ) {i : ℕ} (hi : t ≤ i) :
    (layout A).masks h R.n (R.mix b d) i = (layout A).masks h R.n R.z i := by
  simp only [masks,Finset.sum_apply]
  apply sum_congr rfl
  intro j _
  rcases le_or_gt j i with hj|hj
  · rw [pour_zero _ _ hj,pour_zero _ _ hj]
  rw [pour_eq h (R.high b d (hi.trans hj.le)).2 (R.beyond b d (hi.trans_lt hj))]

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListOffset -/

/-! Condition on a desired value of the entire incoming lower mask vector. It is obtained by translating one slot by an offset depending only on the roof. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

def shadow (i : Fin t) :=
  (current h R.z t).2 i + ∑ k ∈ Ico (t+1) R.n, (layout A).pour h R.z k i

def maskIn (b : Digits) (s : Prior A t) :=
  (layout A).masks h t b + spill t s

theorem mask_before {s : Prior A t}
    (hs : ((layout A).noise t d).earlier = s - R.shadow h) {i : ℕ} (hi : i < t) :
    (layout A).masks h R.n (R.mix b d) i = maskIn h b s i := by
  have hlo : ∑ k ∈ range t, (layout A).pour h (R.mix b d) k i =
      ∑ k ∈ range t, (layout A).pour h b k i := by
    apply sum_congr rfl
    intro k hk
    obtain ⟨_,a,c⟩ := R.low b d (mem_range.mp hk)
    rw [pour_eq h a c]
  have hup : ∑ k ∈ Ico (t+1) R.n, (layout A).pour h (R.mix b d) k i =
      ∑ k ∈ Ico (t+1) R.n, (layout A).pour h R.z k i := by
    apply sum_congr rfl
    intro k hk
    have ht : t < k := (mem_Ico.mp hk).1
    rw [pour_eq h (R.high b d ht.le).2 (R.beyond b d ht)]
  simp only [masks,Finset.sum_apply,maskIn,Pi.add_apply]
  rw [pieces _ R.above,hlo,hup]
  rw [pour,Pi.add_apply,pivot,hs]
  have ht : current h (R.mix b d) t = current h R.z t := by
    rw [current,current,(R.high b d le_rfl).2]
  simp only [ht,spill,dite_eq_left hi,Pi.sub_apply,shadow]
  abel

end Roof

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListHigh -/

/-! High gate, trigger and multiplier data are independent of every low digit. At the pivot only the ordinary inputs remain fixed. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

def K (A : Fleet) := (layout A).cut P R.n R.z
def H := (layout A).view P h R.n R.z
def part (A : Fleet) := (layout A).cut P R.n (R.mix b d)
def face := (layout A).view P h R.n (R.mix b d)

theorem top_high {i : ℕ} (hi : t ≤ i) : tops h (R.mix b d) i = tops h R.z i := by
  simp only [tops,current,(R.high b d hi).2]

theorem bad_high {i : ℕ} (hi : t ≤ i) : (R.face P h b d).bad i = (R.H P h).bad i := by
  simp only [face,H,view,scene,R.top_high h b d hi,upper_mask h R b d hi]

theorem P_high {i : ℕ} (hi : t ≤ i) : (R.face P h b d).P i = (R.H P h).P i := by
  simp only [face,H,view,scene,R.top_high h b d hi,upper_mask h R b d hi]

theorem gate_high (a : Bool) (i j k : ℕ) (hi : t ≤ i+k) :
    (R.face P h b d).gate a i j k = (R.H P h).gate a i j k := by
  simp only [face,H,view,scene,R.top_high h b d hi,upper_mask h R b d hi]

theorem noise_high {i : ℕ} (hi : t < i) :
    (layout A).atDigit R.n (R.mix b d) i = (layout A).atDigit R.n R.z i := by
  rw [atDigit,atDigit,R.beyond b d hi]

end Roof

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListProfile -/

/-! The profile answer at the pivot and all later answers are fixed throughout the full randomizing list, even in the presence of a trigger at the pivot. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

def response (i : ℕ) := choice (R.K P A) (R.H P h) i

theorem response_high {i : ℕ} (hi : t ≤ i) :
    choice (R.part P b d A) (R.face P h b d) i = R.response P h i := by
  have he : hits (R.part P b d A) (R.face P h b d) i =
      hits (R.K P A) (R.H P h) i := by
    ext j
    rw [in_hits,in_hits]
    by_cases hj : i ≤ j
    · rw [R.bad_high P h b d (hi.trans hj)]
      rfl
    simp [hj]
  unfold response choice
  rw [he]
  rfl

theorem at_pivot :
    (layout A).atDigit R.n (R.mix b d) t = (layout A).noise t d := by
  rw [atDigit,ite_eq_left R.above,R.pivot]

theorem h_after (a : Bool) (i j k : ℕ) (hi : t < i+k) :
    (R.part P b d A).h a i j k = (R.K P A).h a i j k := by
  simp only [part,K,cut,R.noise_high (A:=A) b d hi]

theorem g_after (a : Bool) {i : ℕ} (hi : t < i) :
    (R.part P b d A).g a i = (R.K P A).g a i := by
  simp only [part,K,cut,R.noise_high (A:=A) b d hi]

theorem c_after (a : Bool) {i : ℕ} (hi : t < i) :
    (R.part P b d A).c a i = (R.K P A).c a i := by
  simp only [part,K,cut,R.noise_high (A:=A) b d hi]

end Roof

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListLow -/

/-! Once the incoming mask vector is prescribed, all data needed by the common lower circuit are literally equal, not merely close. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

variable (s : Prior A t)

def lowView := scene P A b.w (tops h b) (maskIn h b s)

def lower : Lower where
  gate := (lowView P h b s).gate
  h := ((layout A).cut P t b).h
  c := cell ((layout A).cut P t b) (lowView P h b s)
  g := ((layout A).cut P t b).g

theorem low_digit {i : ℕ} (hi : i < t) :
    (layout A).atDigit R.n (R.mix b d) i = (layout A).atDigit t b i := by
  rw [atDigit,atDigit,ite_eq_left (hi.trans R.above),ite_eq_left hi,(R.low b d hi).2.2]

theorem top_low {i : ℕ} (hi : i < t) : tops h (R.mix b d) i = tops h b i := by
  simp only [tops,current,(R.low b d hi).2.1]

variable {s} (hs : ((layout A).noise t d).earlier = s - R.shadow h)

include hs in
theorem bad_low {i : ℕ} (hi : i < t) :
    (R.face P h b d).bad i = (lowView P h b s).bad i := by
  simp only [face,view,scene,lowView,R.top_low h b d hi,R.mask_before h b d hs hi]

include hs in
theorem gate_low (a : Bool) (i j k : ℕ) (hi : i+k < t) :
    (R.face P h b d).gate a i j k = (lower P h b s).gate a i j k := by
  simp only [face,view,scene,lower,lowView,R.top_low h b d hi,R.mask_before h b d hs hi]

include hs in
theorem cell_low (a : Bool) {i : ℕ} (hi : i < t) :
    cell (R.part P b d A) (R.face P h b d) a i = (lower P h b s).c a i := by
  simp only [cell,part,cut,face,view,scene,lower,lowView,R.top_low h b d hi,
    R.mask_before h b d hs hi,R.low_digit (A:=A) b d hi]

theorem h_low (a : Bool) (i j k : ℕ) (hi : i+k < t) :
    (R.part P b d A).h a i j k = ((layout A).cut P t b).h a i j k := by
  simp only [part,cut,R.low_digit (A:=A) b d hi]

theorem g_low (a : Bool) {i : ℕ} (hi : i < t) :
    (R.part P b d A).g a i = ((layout A).cut P t b).g a i := by
  simp only [part,cut,R.low_digit (A:=A) b d hi]

end Roof

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListLast -/

/-! At the new row the h input is fixed at 1, so the incoming factors for both terminal slots are determined before any draw. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

theorem W_high (a : Bool) {i : ℕ} (hi : t ≤ i) (j : ℕ) :
    W (R.part P b d A) (R.face P h b d) a i j = W (R.K P A) (R.H P h) a i j := by
  unfold W
  apply walk_eq
  · exact fun k _ => R.gate_high P h b d a i j k (by omega)
  intro k _
  by_cases hm : t < i+k
  · exact R.h_after P b d a i j k hm
  have he : i = t := by omega
  have hz : k = 0 := by omega
  subst i k
  simp only [part,K,cut,layout,atDigit,noiseAt,unitH,dite_eq_right hm]

theorem row_after (a : Bool) (i : ℕ) (hi : t < i) :
    row (R.part P b d A) (R.face P h b d) a i = row (R.K P A) (R.H P h) a i := by
  have hw := funext (R.W_high P h b d a hi.le)
  rw [row,row,hw,R.g_after P b d a hi]
  rfl

theorem cell_after (a : Bool) (i : ℕ) (hi : t < i) :
    cell (R.part P b d A) (R.face P h b d) a i = cell (R.K P A) (R.H P h) a i := by
  rw [cell,cell,R.c_after P b d a hi,R.P_high P h b d hi.le]
  rfl

def crown (a : Bool) (i j : ℕ) :=
  transform (t-i) ((R.H P h).gate a i j (t-i))
    (tailWalk (t-i) (R.n-i) ((R.H P h).gate a i j) ((R.K P A).h a i j) 1)

end Roof

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListUpper -/

/-! The rotations which are paired between two roofs. They refer only to the roofs, even for the nonlinear gate channels. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

def upper : Upper t where
  u
    | .inl s => if s.2 then
        (if (R.K P A).ρ t = s.1 then (R.H P h).P t else 1)
      else chain (q t) (W (R.K P A) (R.H P h) s.1 t)
    | .inr (a,w) => R.crown P h a w.1 w.2
  v
    | .inl s => if s.2 then after t R.n (cell (R.K P A) (R.H P h) s.1)
      else after t R.n (row (R.K P A) (R.H P h) s.1)
    | .inr _ => 1

theorem ahead (a : Bool) (i j : ℕ) :
    tailWalk (t-i) (R.n-i) ((R.face P h b d).gate a i j) ((R.part P b d A).h a i j) 1 =
      tailWalk (t-i) (R.n-i) ((R.H P h).gate a i j) ((R.K P A).h a i j) 1 := by
  apply tail_eq
  · exact fun k hk _ => R.gate_high P h b d a i j k (by omega)
  exact fun k hk _ => R.h_after P b d a i j k (by omega)

end Roof

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListIncoming -/

/-! Identification of every earlier row of the integer coloring with a row of the finite lower circuit. Covers dummy channels as well. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

structure Seated (s : Prior A t) (x : Hand t) : Prop where
  masks : ((layout A).noise t d).earlier = s - R.shadow h
  H : ((layout A).noise t d).h = unitH x
  C : ∀ a, ((layout A).noise t d).c a = (table t).pick x (.inl (a,true))
  G : ∀ a, ((layout A).noise t d).g a = (table t).pick x (.inl (a,false))

variable {s : Prior A t} {x : Hand t} (hs : R.Seated h d s x)

include hs in
theorem incoming (a : Bool) {i j : ℕ} (hi : i < t) (hj : j < q i) :
    R.crown P h a i j * (R.part P b d A).h a i j (t-i) =
    (table t).feed (R.upper P h) x a i j := by
  have e : i+(t-i) = t := by omega
  have he : (R.part P b d A).h a i j (t-i) = unitH x a i j := by
    have hx (k : ℕ) (hk : k = t) :
        ((layout A).atDigit R.n (R.mix b d) k).h a i j = unitH x a i j := by
      subst k
      rw [R.at_pivot,hs.H]
    exact hx _ e
  rw [he,Mesh.feed,dite_eq_left hi,dite_eq_left hj,Mesh.marks,Pairing.twist]
  simp only [unitH,dite_eq_left hi,dite_eq_left hj,upper,mul_one]

include hs in
theorem early_eq (a : Bool) {i j : ℕ} (hi : i < t) (hj : j < q i) :
    W (R.part P b d A) (R.face P h b d) a i j =
      (table t).early (lower P h b s) (R.upper P h) x a i j := by
  have ht := R.above
  have he : t-i < R.n-i := by omega
  unfold W
  change walk (R.n-i) _ _ _ = _
  rw [break_walk he,R.gate_high P h b d a i j (t-i) (by omega),R.ahead P h b d]
  unfold Mesh.early
  rw [← R.incoming P h b d hs a hi hj]
  exact walk_eq (fun k hk => R.gate_low P h b d hs.masks a i j k (by omega))
    (fun k hk => R.h_low P b d a i j k (by omega)) _

include hs in
theorem line_eq (a : Bool) (i : ℕ) (hi : i < t) :
    row (R.part P b d A) (R.face P h b d) a i =
      (table t).line (lower P h b s) (R.upper P h) x a i := by
  rw [row,Mesh.line,R.g_low P b d a hi]
  congr 1
  exact chain_eq _ _ (fun j hj => R.early_eq P h b d hs a hi hj)

end Roof

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListTerminal -/

/-! Both terminal quaternion channels of the integer coloring agree exactly with the circuit before rounding. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

variable {s : Prior A t} {x : Hand t} (hs : R.Seated h d s x)

include hs
theorem color_C (a : Bool) :
    C (R.part P b d A) (R.face P h b d) a =
    (table t).machine (lower P h b s) (R.upper P h) x (a,true) := by
  let f := cell (R.part P b d A) (R.face P h b d) a
  have hp : chain t f = chain t ((lower P h b s).c a) :=
    chain_eq _ _ (fun _ hi => R.cell_low P h b d hs.masks a hi)
  have ht : after t R.n f = after t R.n (cell (R.K P A) (R.H P h) a) :=
    after_eq _ _ (fun i hi _ => R.cell_after P h b d a i hi)
  have hc : f t = (if (R.K P A).ρ t = a then (R.H P h).P t else 1) *
      (table t).pick x (.inl (a,true)) := by
    rw [← hs.C a]
    unfold f cell
    rw [R.P_high P h b d le_rfl]
    simp only [part,cut,R.at_pivot,K]
    rfl
  change chain R.n f = _
  rw [chop f R.above,hp,ht,hc]
  rfl

theorem color_G (a : Bool) :
    G (R.part P b d A) (R.face P h b d) a =
    (table t).machine (lower P h b s) (R.upper P h) x (a,false) := by
  let f := row (R.part P b d A) (R.face P h b d) a
  have hp : chain t f = chain t ((table t).line (lower P h b s) (R.upper P h) x a) :=
    chain_eq _ _ (R.line_eq P h b d hs a)
  have ht : after t R.n f = after t R.n (row (R.K P A) (R.H P h) a) :=
    after_eq _ _ (fun i hi _ => R.row_after P h b d a i hi)
  have hg : f t = chain (q t) (W (R.K P A) (R.H P h) a t) *
      (table t).pick x (.inl (a,false)) := by
    rw [← hs.G a]
    unfold f row
    rw [funext (R.W_high P h b d a le_rfl)]
    simp only [part,cut,R.at_pivot]
  change chain R.n f = _
  rw [chop f R.above,hp,ht,hg]
  rfl

end Roof

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListBias -/

/-! Translation of the three additive slots. The shift depends only on the roof, not on the current low residue or the quaternion samples. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

def step (K : Cut) (H : View) (i : ℕ) : Reading.Code :=
  K.z i + (H.w i : ZMod 5) • value K H i

def zOffset : Reading.Code :=
  (R.z.w t : ZMod 5) • value (R.K P A) (R.H P h) t +
    ∑ i ∈ Ico (t+1) R.n, step (R.K P A) (R.H P h) i

def tagOffset (A : Fleet) : Carry.Tags :=
  Carry.lowTag (V t) 1 (broad t) (R.z.w t) +
    Carry.highTag (Q A t) (P.answer t) (R.z.x t) +
    ∑ i ∈ Ico (t+1) R.n, ink P A (deck A) R.z i

def bias : Shift A t := (R.shadow h,R.zOffset P h,R.tagOffset P A)

def index (s : Shift A t) (x : Hand t) (e : Extra) := place (s - R.bias P h) x e

variable (s : Shift A t) (x : Hand t) (e : Extra)

theorem seated : R.Seated h (R.index P h s x e) s.1 x := by
  have hn := (unpack (s - R.bias P h) x e).1
  unfold index
  constructor <;> rw [hn]
  · rfl
  · rfl
  · intro; rfl
  · intro; rfl

theorem z_at :
    (R.part P b (R.index P h s x e) A).z t = s.2.1 - R.zOffset P h := by
  change ((layout A).atDigit R.n (R.mix b _) t).code = _
  rw [R.at_pivot,index,(unpack _ x e).1]
  rfl

theorem mark_at :
    (deck A).mark t ((R.mix b (R.index P h s x e)).d t) = s.2.2 - R.tagOffset P A := by
  rw [pivot]
  exact (unpack (s - R.bias P h) x e).2

end Roof

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListStamps -/

/-! After translating, the complete carry vector is a common lower contribution plus the prescribed uniform slot. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

theorem ink_below {i : ℕ} (hi : i < t) :
    ink P A (deck A) (R.mix b d) i = ink P A (deck A) b i := by
  obtain ⟨hw,hx,hd⟩ := R.low b d hi
  rw [ink,ink,hw,hx,hd]

theorem ink_above {i : ℕ} (hi : t < i) :
    ink P A (deck A) (R.mix b d) i = ink P A (deck A) R.z i := by
  obtain ⟨hw,hx⟩ := R.high b d hi.le
  rw [ink,ink,hw,hx,R.beyond b d hi]

variable (s : Shift A t) (x : Hand t) (e : Extra)

theorem tag_eq :
    stamps P A (deck A) R.n (R.mix b (R.index P h s x e)) =
    stamps P A (deck A) t b + s.2.2 := by
  let j := R.index P h s x e
  have hl : ∑ i ∈ range t, ink P A (deck A) (R.mix b j) i = stamps P A (deck A) t b :=
    sum_congr rfl fun _ hi => R.ink_below P b j (mem_range.mp hi)
  have hu : ∑ i ∈ Ico (t+1) R.n, ink P A (deck A) (R.mix b j) i =
      ∑ i ∈ Ico (t+1) R.n, ink P A (deck A) R.z i :=
    sum_congr rfl fun _ hi => R.ink_above P b j (mem_Ico.mp hi).1
  obtain ⟨hw,hx⟩ := R.high b j le_rfl
  rw [stamps,pieces _ R.above,hl,hu,ink,hw,hx,R.mark_at P h b s x e,tagOffset]
  abel

end Roof

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListCode -/

/-! The second total involves the profile selected by the first trigger. At and above the pivot this is already a constant of the roof. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

theorem v_high {i : ℕ} (hi : t ≤ i) :
    value (R.part P b d A) (R.face P h b d) i =
      value (R.K P A) (R.H P h) i := by
  rw [value,value,R.response_high P h b d hi]
  rfl

theorem step_above {i : ℕ} (hi : t < i) :
    step (R.part P b d A) (R.face P h b d) i =
      step (R.K P A) (R.H P h) i := by
  have hz : (R.part P b d A).z i = (R.K P A).z i := by
    simp only [part,K,cut,R.noise_high (A:=A) b d hi]
  have hw : (R.face P h b d).w i = (R.H P h).w i := (R.high b d hi.le).1
  rw [step,step,hz,hw,R.v_high P h b d hi.le]

variable (s : Shift A t) (x : Hand t) (e : Extra)

theorem code_eq :
    tag (R.part P b (R.index P h s x e) A) (R.face P h b (R.index P h s x e)) =
    (∑ i ∈ range t, step (R.part P b (R.index P h s x e) A)
      (R.face P h b (R.index P h s x e)) i) + s.2.1 := by
  let j := R.index P h s x e
  let f := step (R.part P b j A) (R.face P h b j)
  have hu : ∑ i ∈ Ico (t+1) R.n, f i =
      ∑ i ∈ Ico (t+1) R.n, step (R.K P A) (R.H P h) i :=
    sum_congr rfl fun _ hi => R.step_above P h b j (mem_Ico.mp hi).1
  have hw : (R.face P h b j).w t = R.z.w t := (R.high b j le_rfl).1
  change ∑ i ∈ range R.n, f i = (∑ i ∈ range t, f i) + _
  rw [pieces f R.above,hu]
  have hf : f t = (s.2.1 - R.zOffset P h) +
      (R.z.w t : ZMod 5) • value (R.K P A) (R.H P h) t := by
    unfold f step
    rw [R.z_at P h b s x e,hw,R.v_high P h b j le_rfl]
  rw [hf,zOffset]
  abel

end Roof

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListBits -/

/-! Only finitely many profile bits are required, since the question asked in any lower row is no later than that row. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

def key (t : ℕ) (p : Profile) : Fin t → Bool := fun i => p i.val

theorem ask_before {i t : ℕ} (hi : i < t) : ask i < t := by
  exact (ask_le i).trans_lt hi

theorem first {K : Cut} {x : View} {i : ℕ} (hi : i < K.n) (h : x.bad i = true) :
    choice K x i = K.p i := by
  have hm : i ∈ hits K x i := in_hits.mpr ⟨hi,le_rfl,h⟩
  have hn : (hits K x i).Nonempty := ⟨_,hm⟩
  have he := le_antisymm (min'_le _ _ hm) (in_hits.mp (min'_mem _ hn)).2.1
  rw [choice,dite_eq_left hn,he]

theorem inherit_bits {K L : Cut} {x y : View} {t : ℕ} (hk : t ≤ K.n) (hl : t ≤ L.n)
    (hp : K.p = L.p) (hb : ∀ i < t, x.bad i = y.bad i)
    (he : key t (choice K x t) = key t (choice L y t)) {i : ℕ} (hi : i ≤ t) :
    key t (choice K x i) = key t (choice L y i) := by
  induction hi using Nat.decreasingInduction with
  | self => exact he
  | of_succ i hi ih =>
    cases h : x.bad i with
    | false => rw [choice_next h,choice_next ((hb i hi).symm.trans h),ih]
    | true => rw [first (hi.trans_le hk) h,first (hi.trans_le hl) ((hb i hi).symm.trans h),hp]

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListHead -/

/-! A common finite profile header guarantees common choices below the cut, including every bit used for the additive code. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

variable (s : Shift A t) (x : Hand t) (e : Extra)

def loaded := R.part P b (R.index P h s x e) A
def seen := R.face P h b (R.index P h s x e)
def result (i : ℕ) := choice (R.loaded P h b s x e) (R.seen P h b s x e) i
def headline := key t (R.response P h t)

variable (Y : Roof t) (y : Hand t) (eh : R.headline P h = Y.headline P h)

include eh in
theorem common {i : ℕ} (hi : i ≤ t) :
    key t (R.result P h b s x e i) = key t (Y.result P h b s y e i) := by
  unfold result
  refine inherit_bits (K:=R.loaded P h b s x e) (L:=Y.loaded P h b s y e) R.above.le Y.above.le rfl ?_ ?_ hi
  · intro j hj
    exact (R.bad_low P h b _ (R.seated P h s x e).masks hj).trans
      (Y.bad_low P h b _ (Y.seated P h s y e).masks hj).symm
  unfold loaded seen
  rw [R.response_high P h b _ le_rfl,Y.response_high P h b _ le_rfl]
  exact eh

include eh in
theorem value_eq {i : ℕ} (hi : i < t) :
    value (R.loaded P h b s x e) (R.seen P h b s x e) i =
    value (Y.loaded P h b s y e) (Y.seen P h b s y e) i := by
  exact congrArg Reading.unit (congrFun (R.common P h b s x e Y y eh hi.le)
    ⟨_,ask_before hi⟩)

end Roof

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListCommon -/

/-! Exact matching of the whole additive code for all low residues. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

variable (s : Shift A t) (x : Hand t) (e : Extra) (Y : Roof t) (y : Hand t)
variable (eh : R.headline P h = Y.headline P h)

include eh in
theorem step_eq {i : ℕ} (hi : i < t) :
    step (R.loaded P h b s x e) (R.seen P h b s x e) i =
    step (Y.loaded P h b s y e) (Y.seen P h b s y e) i := by
  have hz : (R.loaded P h b s x e).z i = (Y.loaded P h b s y e).z i := by
    simp only [loaded,part,cut,R.low_digit (A:=A) b _ hi,Y.low_digit (A:=A) b _ hi]
  have hw : (R.seen P h b s x e).w i = (Y.seen P h b s y e).w i :=
    (R.low b (R.index P h s x e) hi).1.trans (Y.low b (Y.index P h s y e) hi).1.symm
  rw [step,step,hz,hw,R.value_eq P h b s x e Y y eh hi]

include eh in
theorem equal_code :
    tag (R.loaded P h b s x e) (R.seen P h b s x e) =
    tag (Y.loaded P h b s y e) (Y.seen P h b s y e) := by
  unfold loaded seen
  rw [R.code_eq P h b s x e,Y.code_eq P h b s y e]
  exact congrArg (· + s.2.1) (sum_congr rfl fun i hi =>
    R.step_eq P h b s x e Y y eh (mem_range.mp hi))

end Roof

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListClip -/

/-! A single permutation comparing the printed symbols and each prescribed initial segment of profile observations. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Routing.Layout
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}

namespace Roof
variable (R : Roof t) (b : Digits) (d : ℤ)

abbrev Clip (t : ℕ) := Paint × (Fin t → Fin t → Bool)

def clip : Clip t :=
  (((stamps P A (deck A) R.n (R.mix b d),aux (R.part P b d A) (R.face P h b d)),
    tag (R.part P b d A) (R.face P h b d)),
    fun i => key t (choice (R.part P b d A) (R.face P h b d) i.val))

variable (s : Shift A t) (x : Hand t) (e : Extra) (Y : Roof t) (y : Hand t)

theorem clip_eq (eh : R.headline P h = Y.headline P h)
    (hm : ∀ a, label ((table t).machine (lower P h b s.1) (R.upper P h) x a) =
      label ((table t).machine (lower P h b s.1) (Y.upper P h) y a)) :
    R.clip P h b (R.index P h s x e) = Y.clip P h b (Y.index P h s y e) := by
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (R.equal_code P h b s x e Y y eh)) ?_
  · exact (R.tag_eq P h b s x e).trans (Y.tag_eq P h b s y e).symm
  · change aux (R.part P b _ A) (R.face P h b _) = aux (Y.part P b _ A) (Y.face P h b _)
    funext a
    unfold aux
    rw [R.color_G P h b _ (R.seated P h s x e),R.color_C P h b _ (R.seated P h s x e),
      Y.color_G P h b _ (Y.seated P h s y e),Y.color_C P h b _ (Y.seated P h s y e)]
    exact Prod.ext (hm (a,false)) (hm (a,true))
  · exact funext (fun i => R.common P h b s x e Y y eh i.isLt.le)

theorem couple (eh : R.headline P h = Y.headline P h) :
    ∃ σ : Equiv.Perm (Hand t), ∀ s : Shift A t, ∀ e : Extra, ∀ b : Digits,
      Often (costAt t (table t).α) (fun x =>
        R.clip P h b (R.index P h s x e) = Y.clip P h b (Y.index P h s (σ x) e)) := by
  obtain ⟨σ,hσ⟩ := (table t).pair_all (R.upper P h) (Y.upper P h)
  exact ⟨σ,fun s e b => (hσ (lower P h b s.1)).mono
    (fun x hx => R.clip_eq P h b s x e Y _ eh hx)⟩

end Roof

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListSite -/

/-! The complete low digit vector only depends on the position within the aligned block. Upper translations are allowed to be negative. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Limit
variable {A : Fleet} {t : ℕ}

def spanAt (A : Fleet) (t : ℕ) := V t * Q A t

theorem span_pos (A : Fleet) (t : ℕ) : 0 < spanAt A t := Nat.mul_pos (v_pos t) (q_pos _ _)

instance span_ne (A : Fleet) (t : ℕ) : NeZero (spanAt A t) := ⟨ne_of_gt (span_pos _ _)⟩
instance deck_ne (A : Fleet) (t : ℕ) : NeZero ((deck A).D A t) := ⟨ne_of_gt ((deck A).pos _ _)⟩
instance radix_ne (A : Fleet) (t : ℕ) : NeZero ((deck A).F t) := ⟨ne_of_gt ((deck A).positive _)⟩

theorem period {d v p : ℕ} (hd : 0 < d) (h : d*v ∣ p) (x y : ℤ) :
    raw d v (x + (p:ℤ)*y) = raw d v x := by
  obtain ⟨k,rfl⟩ := h
  rw [raw,raw,Nat.cast_mul,Nat.cast_mul,mul_assoc,mul_assoc,
    Int.add_mul_ediv_left _ _ (by omega),Int.add_mul_emod_self_left]

theorem digit_lower {i : ℕ} (hi : i < t) (j y : ℤ) :
    let z := (deck A).digits A (j + ((deck A).D A t:ℤ)*y)
    let b := (deck A).digits A j
    z.w i = b.w i ∧ z.x i = b.x i ∧ z.d i = b.d i := by
  have hh := (deck A).divides A (show i+1 ≤ t from hi)
  rw [Deck.next] at hh
  have ha := (deck A).pos A i
  have hb : 0 < (deck A).splitAt A i := Nat.mul_pos ha (v_pos i)
  have hc : 0 < (deck A).endAt A i := Nat.mul_pos hb (q_pos _ _)
  have hx := dvd_trans (dvd_mul_right _ _) hh
  have hw : (deck A).splitAt A i ∣ (deck A).D A t :=
    dvd_trans ((deck A).divisors A i).2.1 hx
  exact ⟨period ha hw j y,period hb hx j y,period hc hh j y⟩

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListAddress -/

/-! Quotients at the beginning and end of a randomizing digit, including for blocks preceding the origin. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Limit
variable {A : Fleet} {t : ℕ}

def site (a : ℤ) (k : Fin (spanAt A t)) (d j : ℤ) : ℤ :=
  j + ((deck A).D A t:ℤ)*k.val + ((deck A).endAt A t:ℤ)*(d + ((deck A).F t:ℤ)*a)

def Inside (A : Fleet) (t : ℕ) (j : ℤ) :=
  0 ≤ j ∧ j < ((deck A).D A t:ℤ)

def Valid (A : Fleet) (t : ℕ) (d : ℤ) :=
  0 ≤ d ∧ d < ((deck A).F t:ℤ)

theorem end_eq (A : Fleet) (t : ℕ) :
    (deck A).endAt A t = (deck A).D A t * spanAt A t := by
  rw [Deck.endAt,Deck.splitAt,spanAt,mul_assoc]

theorem first_q (a : ℤ) (k : Fin (spanAt A t)) (d : ℤ) {j : ℤ} (hj : Inside A t j) :
    site a k d j / ((deck A).endAt A t:ℤ) = d + ((deck A).F t:ℤ)*a := by
  have hp := (deck A).pos A t
  have hb := span_pos A t
  rw [site,end_eq,Nat.cast_mul,Int.add_mul_ediv_left _ _ (by positivity),
    Int.ediv_eq_zero_of_lt (add_nonneg hj.1 (by positivity)) ?_,zero_add]
  have hk : (k.val:ℤ)+1 ≤ spanAt A t := by omega
  nlinarith [hj.2]

theorem last_q (a : ℤ) (k : Fin (spanAt A t)) {d j : ℤ} (hj : Inside A t j)
    (hd : Valid A t d) : site a k d j / ((deck A).D A (t+1):ℤ) = a := by
  have hp := (deck A).positive t
  rw [Deck.next,Nat.cast_mul,← Int.ediv_ediv_of_nonneg (by positivity),first_q a k d hj,
    Int.add_mul_ediv_left _ _ (by positivity),Int.ediv_eq_zero_of_lt hd.1 hd.2,zero_add]

theorem read_d (a : ℤ) (k : Fin (spanAt A t)) {d j : ℤ} (hj : Inside A t j)
    (hd : Valid A t d) : ((deck A).digits A (site a k d j)).d t = d := by
  change raw _ _ _ = _
  rw [raw,first_q a k d hj,Int.add_mul_emod_self_left,Int.emod_eq_of_lt hd.1 hd.2]

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListOrdinary -/

/-! Reading a single pair of ordinary digits in all the blocks belonging to one roof. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Limit
variable {A : Fleet} {t : ℕ}

theorem ordinary (a : ℤ) (k : Fin (spanAt A t)) (d : ℤ) {j : ℤ} (hj : Inside A t j) :
    let z := (deck A).digits A (site a k d j)
    let b := (deck A).digits A (site a k 0 0)
    z.w t = b.w t ∧ z.x t = b.x t := by
  have hp := (deck A).pos A t
  have hs : 0 < (deck A).splitAt A t := Nat.mul_pos hp (v_pos _)
  have hw : (deck A).D A t * V t ∣ (deck A).endAt A t :=
    ((deck A).divisors A t).2.1
  have hx : (deck A).splitAt A t * Q A t ∣ (deck A).endAt A t := dvd_refl _
  have hk : (j+((deck A).D A t:ℤ)*k.val) / ((deck A).D A t:ℤ) =
      (0+((deck A).D A t:ℤ)*k.val) / ((deck A).D A t:ℤ) := by
    rw [Int.add_mul_ediv_left _ _ (by positivity),Int.ediv_eq_zero_of_lt hj.1 hj.2,
      Int.add_mul_ediv_left _ _ (by positivity),Int.zero_ediv]
  simp only [Deck.digits,site,period hp hw,period hs hx]
  exact ⟨Deck.same hk (dvd_refl _),Deck.same hk ((deck A).divisors A t).1⟩

theorem site_low (a : ℤ) (k : Fin (spanAt A t)) (d j : ℤ) {i : ℕ} (hi : i < t) :
    let z := (deck A).digits A (site a k d j)
    let b := (deck A).digits A j
    z.w i = b.w i ∧ z.x i = b.x i ∧ z.d i = b.d i := by
  simp only [site,end_eq,Nat.cast_mul,mul_assoc,add_assoc,← mul_add]
  exact digit_lower hi _ _

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListAttic -/

/-! All three digit coordinates are exactly those used in the comparison, with no limiting argument and no exceptional digits. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Limit
variable {A : Fleet} {t : ℕ}

def attic {n : ℕ} (hn : t < n) (a : ℤ) (k : Fin (spanAt A t)) : Roof t :=
  ⟨n,hn,(deck A).digits A (site a k 0 0)⟩

theorem inside_zero (A : Fleet) (t : ℕ) : Inside A t 0 :=
  ⟨le_rfl,by have := (deck A).pos A t; omega⟩

theorem valid_zero (A : Fleet) (t : ℕ) : Valid A t 0 :=
  ⟨le_rfl,by have := (deck A).positive t; omega⟩

theorem actual {n : ℕ} (hn : t < n) (a : ℤ) (k : Fin (spanAt A t))
    {d j : ℤ} (hd : Valid A t d) (hj : Inside A t j) :
    (deck A).digits A (site a k d j) = (attic hn a k).mix ((deck A).digits A j) d := by
  have he := (last_q a k hj hd).trans
    (last_q a k (inside_zero A t) (valid_zero A t)).symm
  have hu := fun i (hi : t < i) => (deck A).upper A he (show t+1 ≤ i from hi)
  have hv := ordinary a k d hj
  apply Digits.mk.injEq _ _ _ _ _ _ |>.mpr
  refine ⟨?_,?_,?_⟩
  · funext i
    rcases lt_trichotomy i t with hl|rfl|hh
    · exact (site_low a k d j hl).1.trans ((attic hn a k).low ((deck A).digits A j) d hl).1.symm
    · exact hv.1.trans ((attic hn a k).high ((deck A).digits A j) d le_rfl).1.symm
    exact (hu i hh).1.trans ((attic hn a k).high ((deck A).digits A j) d hh.le).1.symm
  · funext i
    rcases lt_trichotomy i t with hl|rfl|hh
    · exact (site_low a k d j hl).2.1.trans ((attic hn a k).low ((deck A).digits A j) d hl).2.1.symm
    · exact hv.2.trans ((attic hn a k).high ((deck A).digits A j) d le_rfl).2.symm
    exact (hu i hh).2.1.trans ((attic hn a k).high ((deck A).digits A j) d hh.le).2.symm
  · funext i
    rcases lt_trichotomy i t with hl|rfl|hh
    · exact (site_low a k d j hl).2.2.trans ((attic hn a k).low ((deck A).digits A j) d hl).2.2.symm
    · exact (read_d a k hj hd).trans ((attic hn a k).pivot ((deck A).digits A j) d).symm
    exact (hu i hh).2.2.trans ((attic hn a k).beyond ((deck A).digits A j) d hh).symm

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListView -/

/-! Finite cylinder data for continuous tests: color, a square of profile entries, and the first low digits. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists Limit Filter Topology
open scoped Tower.Chain ENNReal

def snapshot (t : ℕ) (x : Letter V) :
    Roof.Clip t × (∀ i : Fin t, Fin (V i.val)) :=
  ((x.1,fun i => key t (x.2.1 i.val)),fun i => x.2.2 i.val)

theorem snap_cont (t : ℕ) : Continuous (snapshot t) := by
  unfold snapshot key
  fun_prop

def Agree (t : ℕ) (x y : Stream V) :=
  ∀ z ∈ window t, snapshot t (x z) = snapshot t (y z)

theorem snap_iff {t : ℕ} {x y : Letter V} :
    snapshot t x = snapshot t y ↔ x.1 = y.1 ∧
      (∀ i < t, ∀ k < t, x.2.1 i k = y.2.1 i k) ∧ ∀ i < t, x.2.2 i = y.2.2 i := by
  simp only [snapshot,key,Prod.mk.injEq,funext_iff,Fin.forall_iff,and_assoc]

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListAgree -/

/-! Closed, nested comparison relations whose intersection is the diagonal, including negative coordinates. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists Limit Filter Topology
open scoped Tower.Chain ENNReal

abbrev streamTop : TopologicalSpace (Limit.Stream V) := by infer_instance
attribute [local instance] streamTop

variable {x y : Stream V} {t u : ℕ}

theorem restrict (h : Agree u x y) (ht : t ≤ u) : Agree t x y := by
  intro z hz
  rw [window,mem_Icc] at hz
  obtain ⟨hp,hb,hd⟩ := snap_iff.mp (h z (mem_Icc.mpr (by omega)))
  exact snap_iff.mpr ⟨hp,fun i hi k hk => hb i (hi.trans_le ht) k (hk.trans_le ht),
    fun i hi => hd i (hi.trans_le ht)⟩

theorem identify (h : ∀ i, Agree i x y) : x = y := by
  funext z
  have all (i : ℕ) := snap_iff.mp (h (i+z.natAbs) z (mem_Icc.mpr (by omega)))
  refine Prod.ext (all 0).1 (Prod.ext ?_ ?_)
  · funext i k
    exact (all (i+k+1)).2.1 i (by omega) k (by omega)
  funext i
  exact (all (i+1)).2.2 i (by omega)

theorem agree_closed (t : ℕ) : IsClosed {p : Stream V × Stream V | Agree t p.1 p.2} := by
  simp only [Agree,Set.ofPred_forall]
  exact isClosed_iInter fun z => isClosed_iInter fun _ =>
    isClosed_eq ((snap_cont t).comp ((continuous_apply z).comp continuous_fst))
      ((snap_cont t).comp ((continuous_apply z).comp continuous_snd))

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListOsc -/

/-! The oscillation on equal observations is attained on a nonempty compact relation. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists Limit Filter Topology
open scoped Tower.Chain ENNReal

attribute [local instance] streamTop

variable (f : Stream V → ℝ)

def score (p : Stream V × Stream V) := |f p.1 - f p.2|
def records (t : ℕ) := {p : Stream V × Stream V | Agree t p.1 p.2}
def variation (t : ℕ) := sSup (score f '' records t)

theorem score_cont (hf : Continuous f) : Continuous (score f) :=
  ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).abs

theorem record_ne (t : ℕ) : (records t).Nonempty := by
  let z : Stream V := fun _ => (((0,fun _ => default),0),fun _ _ => false,fun i => ⟨0,v_pos i⟩)
  exact ⟨(z,z),fun _ _ => rfl⟩

theorem osc_set (hf : Continuous f) (t : ℕ) : IsCompact (score f '' records t) :=
  (agree_closed t).isCompact.image (score_cont f hf)

theorem osc_mem (hf : Continuous f) (t : ℕ) : variation f t ∈ score f '' records t :=
  (osc_set f hf t).sSup_mem ((record_ne t).image _)

theorem osc_pos (hf : Continuous f) (t : ℕ) : 0 ≤ variation f t := by
  obtain ⟨p,_,he⟩ := osc_mem f hf t
  rw [← he]
  exact abs_nonneg _

theorem change_bound (hf : Continuous f) {t : ℕ} {x y : Stream V} (h : Agree t x y) :
    |f x - f y| ≤ variation f t :=
  le_csSup (osc_set f hf t).bddAbove ⟨(x,y),h,rfl⟩

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListVanish -/

/-! Compactness forces the oscillations of a continuous observable to vanish uniformly over all stream pairs. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists Limit Filter Topology
open scoped Tower.Chain ENNReal

attribute [local instance] streamTop

variable {f : Stream V → ℝ}

theorem osc_zero (hf : Continuous f) : Tendsto (variation f) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun _ ha => Eventually.of_forall (fun t => ha.trans_le (osc_pos f hf t)),?_⟩
  intro ε he
  let F := fun t => records t ∩ {p | ε ≤ score f p}
  have hd : Antitone F := fun _ _ h _ hx => ⟨restrict hx.1 h,hx.2⟩
  have hc (t : ℕ) : IsClosed (F t) :=
    (agree_closed t).inter (isClosed_le continuous_const (score_cont f hf))
  have hx : ∃ k, ¬ (F k).Nonempty := by
    by_contra! hn
    obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
      (fun i => hd (Nat.le_succ i)) hn (hc 0).isCompact hc
    have hi := Set.mem_iInter.mp hp
    have hs : ε ≤ score f p := (hi 0).2
    have eq : p.1 = p.2 := identify (fun i => (hi i).1)
    simp [score,eq,he.not_ge] at hs
  obtain ⟨k,hk⟩ := hx
  filter_upwards [eventually_ge_atTop k] with t ht
  obtain ⟨p,hp,hv⟩ := osc_mem f hf t
  rw [← hv]
  exact lt_of_not_ge (fun he' => hk ⟨p,hd ht ⟨hp,he'⟩⟩)

theorem bounded_test (hf : Continuous f) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |f x| ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_range hf.abs).bddAbove
  exact ⟨max B 0,le_max_right ..,fun x => le_max_of_le_left (hB ⟨x,rfl⟩)⟩

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListPanel -/

/-! A panel consists of one rectangular array of low positions and all randomizing digits, with ordinary and higher digits fixed. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists Limit Filter Topology
open scoped Tower.Chain ENNReal

attribute [local instance] streamTop


structure Panel (A : Fleet) (t : ℕ) where
  n : ℕ
  hn : t < n
  a : ℤ
  k : Fin (spanAt A t)

variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}
namespace Panel
variable (U : Panel A t)

def roof := attic U.hn U.a U.k
def header := U.roof.headline P h
def lineAt (d j : ℤ) := move V (site U.a U.k d j) (display ((layout A).print P h) U.n)

theorem response_at {d j : ℤ} (hd : Valid A t d) (hj : Inside A t j) :
    key t (answer t (U.lineAt P h d j)) = U.header P h := by
  rw [lineAt,selected]
  let y := (deck A).digits A (site U.a U.k d j)
  change key t (choice ((layout A).cut P U.n y) ((layout A).view P h U.n y) t) = _
  unfold y
  rw [actual U.hn U.a U.k hd hj]
  exact congrArg (key t) (U.roof.response_high P h _ d le_rfl)

theorem printed (j d : ℤ) (hd : Valid A t d) (hj : Inside A t j) :
    (snapshot t (display ((layout A).print P h) U.n (site U.a U.k d j))).1 =
      U.roof.clip P h ((deck A).digits A j) d := by
  simp only [snapshot,display,Print.stream,Canvas.color,Canvas.J,Canvas.Z,Layout.print,
    Layout.canvas]
  rw [show (layout A).deck = deck A from rfl,actual U.hn U.a U.k hd hj]
  rfl


theorem low_values (j d : ℤ) (i : Fin t) :
    (snapshot t (display ((layout A).print P h) U.n (site U.a U.k d j))).2 i =
    (layout A).digits j i := by
  apply Fin.ext
  change (((deck A).digits A (site U.a U.k d j)).w i).toNat =
    (((deck A).digits A j).w i).toNat
  rw [(site_low U.a U.k d j i.isLt).1]

theorem shifted (d j z : ℤ) :
    U.lineAt P h d j z = display ((layout A).print P h) U.n (site U.a U.k d (z+j)) := by
  change display _ _ (z + site U.a U.k d j) = _
  rw [show z + site U.a U.k d j = site U.a U.k d (z+j) by unfold site; ring]

end Panel

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListWindow -/

/-! Simultaneous finite-window comparison, with a single permutation of the same samples at every observation time. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists Limit Filter Topology
open scoped Tower.Chain ENNReal

attribute [local instance] streamTop

variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}
namespace Panel
variable (U : Panel A t)

def interior (A : Fleet) (t : ℕ) (j : ℤ) := ∀ z ∈ window t, Inside A t (z+j)

def drawAt (s : Shift A t) (e : Extra) (j : ℤ) (x : Hand t) :=
  U.lineAt P h (U.roof.index P h s x e) j

theorem index_good (s : Shift A t) (x : Hand t) (e : Extra) :
    Valid A t (U.roof.index P h s x e) :=
  ⟨Nat.cast_nonneg _,Int.ofNat_lt.mpr (pack A t (s - U.roof.bias P h,x,e)).isLt⟩

variable (Y : Panel A t)

theorem compare (he : U.header P h = Y.header P h) :
    ∃ σ : Equiv.Perm (Hand t), ∀ (s : Shift A t) (e : Extra) (j : ℤ), interior A t j →
      Often (rate t) (fun x => Agree t (U.drawAt P h s e j x) (Y.drawAt P h s e j (σ x))) := by
  obtain ⟨σ,hσ⟩ := U.roof.couple P h Y.roof he
  refine ⟨σ,fun s e j hj => ?_⟩
  let p (z : ↥(window t)) (x : Hand t) :=
    U.roof.clip P h ((deck A).digits A (z.val+j)) (U.roof.index P h s x e) =
    Y.roof.clip P h ((deck A).digits A (z.val+j)) (Y.roof.index P h s (σ x) e)
  have ho := Lists.simultaneous p (fun z => hσ s e ((deck A).digits A (z.val+j)))
  rw [Fintype.card_coe] at ho
  refine (ho.weaken (table t).budget).mono ?_
  intro x hx z hz
  unfold drawAt
  rw [U.shifted,Y.shifted]
  apply Prod.ext
  · rw [U.printed _ _ _ _ (U.index_good P h s x e) (hj z hz),
      Y.printed _ _ _ _ (Y.index_good P h s (σ x) e) (hj z hz)]
    exact hx ⟨z,hz⟩
  exact funext fun i => (U.low_values P h _ _ i).trans (Y.low_values P h _ _ i).symm

end Panel

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListE -/

/-! Exact average over all values of the randomizing digit, by a bijection of the index sets. No assumption of equal frequencies of rounded labels is used. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists Limit Filter Topology
open scoped Tower.Chain ENNReal

attribute [local instance] streamTop

variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}
namespace Panel
variable (U : Panel A t)

abbrev DSlot (A : Fleet) (t : ℕ) := Fin ((deck A).F t)
abbrev Pos (A : Fleet) (t : ℕ) := Fin ((deck A).D A t)

theorem reindex (g : ℤ → ℝ) :
    E (fun d : DSlot A t => g d.val) =
      E (fun s : Shift A t => E (fun e : Extra => E (fun x : Hand t =>
        g (U.roof.index P h s x e)))) := by
  let f := fun d : DSlot A t => g d.val
  rw [← E_move (pack A t) f,E_prod]
  rw [← E_move (Equiv.addRight (-U.roof.bias P h))]
  apply Lists.congr
  intro s
  rw [E_prod]
  rw [E_swap (fun x e => f (pack A t (Equiv.addRight (-U.roof.bias P h) s,x,e)))]
  unfold Roof.index
  simp only [sub_eq_add_neg]
  rfl

def sample (f : Stream V → ℝ) (j : ℤ) :=
  E (fun d : DSlot A t => f (U.lineAt P h d.val j))

theorem express (f : Stream V → ℝ) (j : ℤ) :
    U.sample P h f j = E (fun s : Shift A t => E (fun e : Extra =>
      E (fun x : Hand t => f (U.drawAt P h s e j x)))) :=
  U.reindex P h (fun d => f (U.lineAt P h d j))

end Panel

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListInner -/

/-! Uniform comparison at interior low positions. It is crucial to average over the same d for all times of each individual test. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists Limit Filter Topology
open scoped Tower.Chain ENNReal

attribute [local instance] streamTop

variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}
namespace Panel
variable (U : Panel A t)

variable {f : Stream V → ℝ} {B : ℝ}

def spread (f : Stream V → ℝ) (B : ℝ) (t : ℕ) :=
  variation f t + 2*B*rate t

theorem inner (hf : Continuous f) (hb : ∀ x, |f x| ≤ B)
    (Y : Panel A t) (he : U.header P h = Y.header P h)
    {j : ℤ} (hj : interior A t j) :
    |U.sample P h f j - Y.sample P h f j| ≤ spread f B t := by
  obtain ⟨σ,hσ⟩ := U.compare P h Y he
  rw [U.express,Y.express,← E_sub]
  apply E_bound
  intro s
  rw [← E_sub]
  apply E_bound
  intro e
  rw [← E_move σ (fun x => f (Y.drawAt P h s e j x))]
  exact across (hσ s e j hj) (fun _ => hb _) (fun _ => hb _)
    (osc_pos f hf t) (fun _ h => change_bound f hf h)

theorem sample_le (hb : ∀ x, |f x| ≤ B) (j : ℤ) : |U.sample P h f j| ≤ B :=
  E_bound (fun _ => hb _)

theorem spread_pos (hf : Continuous f) (hb : 0 ≤ B) (t : ℕ) :
    0 ≤ spread f B t := by
  unfold spread rate
  have := osc_pos f hf t
  positivity

theorem spread_zero (hf : Continuous f) : Tendsto (spread f B) atTop (𝓝 0) := by
  unfold spread rate
  simpa using (osc_zero hf).add
    (tendsto_const_nhds (x:=2*B) |>.mul tendsto_one_div_add_atTop_nhds_zero_nat)

end Panel

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListEdge -/

/-! An elementary growth bound is enough to discard the ends of each low interval. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists Limit Filter Topology
open scoped Tower.Chain ENNReal

attribute [local instance] streamTop

variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}
namespace Panel
variable (U : Panel A t)

theorem square_le (A : Fleet) (t : ℕ) : (t+1)^2 ≤ (deck A).D A t := by
  induction t with
  | zero => simp [Deck.D]
  | succ t ih =>
    have ha := v_pos t
    have hb := q_pos A t
    have hc := (deck A).long t
    have hf : 4 ≤ V t * (Q A t * (deck A).F t) := by
      exact le_trans (show 4 ≤ (deck A).F t by omega)
        ((Nat.le_mul_of_pos_left _ hb).trans (Nat.le_mul_of_pos_left _ ha))
    rw [Deck.D]
    exact le_trans (by nlinarith [Nat.zero_le t] : (t+1+1)^2 ≤ (t+1)^2 * 4) (Nat.mul_le_mul ih hf)

theorem edge (g : Pos A t → ℕ) (hg : Function.Injective g) :
    Often (rate t) (fun j => t ≤ g j) := by
  apply by_count
  intro S hS
  let k : S → Fin t := fun i => ⟨g i.val,not_le.mp (hS i.val i.property)⟩
  have hin : Function.Injective k := fun u v h => Subtype.ext (hg (congrArg Fin.val h))
  have hs : S.card ≤ t := by simpa using Fintype.card_le_of_injective k hin
  rw [Fintype.card_fin,rate,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  norm_cast
  exact le_trans (show S.card * (t+1) ≤ (t+1)^2 by nlinarith) (square_le A t)

end Panel

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListTrim -/

/-! Including the endpoints of low intervals, the panel mean is determined up to a vanishing error by its finite profile header. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists Limit Filter Topology
open scoped Tower.Chain ENNReal

attribute [local instance] streamTop

variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}
namespace Panel
variable (U : Panel A t)

theorem interior_often : Often (rate t + rate t)
    (fun j : Pos A t => interior A t j.val) := by
  let endDist := fun i : Pos A t => (deck A).D A t - 1 - i.val
  have hin : Function.Injective endDist := by
    intro i j h
    unfold endDist at h
    exact Fin.ext (by omega)
  refine ((edge Fin.val Fin.val_injective).both (edge endDist hin)).mono ?_
  intro j hj z hz
  obtain ⟨h₁,h₂⟩ := hj
  unfold endDist at h₂
  rw [window,mem_Icc] at hz
  constructor <;> omega

def panelMean (f : Stream V → ℝ) := E (fun j : Pos A t => U.sample P h f j.val)

variable {f : Stream V → ℝ} {B : ℝ}

theorem norm_bound (hb : ∀ x, |f x| ≤ B) : |U.panelMean P h f| ≤ B :=
  E_bound (fun _ => U.sample_le P h hb _)

def err (f : Stream V → ℝ) (B : ℝ) (t : ℕ) :=
  spread f B t + 2*B*(rate t + rate t)

theorem discrepancy (hf : Continuous f) (hb : ∀ x, |f x| ≤ B) (hp : 0 ≤ B)
    (Y : Panel A t) (he : U.header P h = Y.header P h) :
    |U.panelMean P h f - Y.panelMean P h f| ≤ err f B t :=
  across interior_often (fun _ => U.sample_le P h hb _) (fun _ => Y.sample_le P h hb _)
    (spread_pos hf hp t) (fun _ hj => U.inner P h hf hb Y he hj)

theorem err_zero (hf : Continuous f) : Tendsto (err f B) atTop (𝓝 0) := by
  have hr : Tendsto rate atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  unfold err
  simpa using (spread_zero (B:=B) hf).add ((tendsto_const_nhds (x:=2*B)).mul (hr.add hr))

end Panel

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListTiling -/

/-! Ordinary averages along integer intervals, reorganized into full consecutive subintervals. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Limit
variable {A : Fleet} {t : ℕ}

def chunk (d : ℕ) (f : ℤ → ℝ) (a : ℤ) := block d f a / d

theorem e_chunk (d : ℕ) (f : ℤ → ℝ) (a : ℤ) :
    chunk d f a = E (fun i : Fin d => f (i.val+a)) := by
  unfold chunk block E
  rw [Fintype.card_fin,← Fin.sum_univ_eq_sum_range]

theorem subblocks (l m : ℕ) (f : ℤ → ℝ) (a : ℤ) :
    chunk (l*m) f a = E (fun j : Fin l => chunk m f (j.val*m+a)) := by
  unfold chunk E
  rw [tile,Fintype.card_fin,← Fin.sum_univ_eq_sum_range,← sum_div,Nat.cast_mul]
  ring

theorem level (A : Fleet) (t : ℕ) :
    (deck A).D A (t+1) = (deck A).F t * (spanAt A t * (deck A).D A t) := by
  rw [Deck.next,end_eq]; ring

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListPredict -/

/-! The predictor uses any actual representative of a realized finite word and zero for unrealized words. There is no continuous selection of infinite profiles in this argument. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists Limit Filter Topology
open scoped Tower.Chain ENNReal

attribute [local instance] streamTop

variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}
namespace Panel
variable (U : Panel A t)

variable {f : Stream V → ℝ} {B : ℝ}

open scoped Classical

def guess (f : Stream V → ℝ) (t : ℕ) (s : Fin t → Bool) :=
  if u : ∃ Z : Panel A t, Z.header P h = s then
    u.choose.panelMean P h f else 0

def predict (f : Stream V → ℝ) (t : ℕ) (p : Profile) := guess P h f t (key t p)

theorem predict_cont (f : Stream V → ℝ) (t : ℕ) : Continuous (predict P h f t) :=
  (continuous_of_discreteTopology (f:=guess P h f t)).comp
    (continuous_pi fun i => continuous_apply i.val)

theorem predict_bound (hb : ∀ x, |f x| ≤ B) (hp : 0 ≤ B) (t : ℕ) (p : Profile) :
    |predict P h f t p| ≤ B := by
  unfold predict guess
  split
  · exact norm_bound P h _ hb
  simpa using hp

theorem predict_close (hf : Continuous f) (hb : ∀ x, |f x| ≤ B) (hp : 0 ≤ B) :
    |U.panelMean P h f - guess P h f t (U.header P h)| ≤ err f B t := by
  have hu : ∃ Z : Panel A t, Z.header P h = U.header P h := ⟨U,rfl⟩
  rw [guess,dite_eq_left hu]
  exact U.discrepancy P h hf hb hp _ hu.choose_spec.symm

def residual (f : Stream V → ℝ) (t : ℕ) (x : Stream V) :=
  f x - predict P h f t (answer t x)

theorem residual_bound (hb : ∀ x, |f x| ≤ B) (hp : 0 ≤ B) (t : ℕ) (x : Stream V) :
    |residual P h f t x| ≤ 2*B := by
  rw [residual,two_mul]
  exact (abs_sub _ _).trans (add_le_add (hb x) (predict_bound P h hb hp _ _))

end Panel

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListResidual -/

/-! Within each panel the predictor subtracted at the center of the test is exactly constant. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists Limit Filter Topology
open scoped Tower.Chain ENNReal

attribute [local instance] streamTop

variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}
namespace Panel
variable (U : Panel A t)

variable {f : Stream V → ℝ} {B : ℝ}

theorem residual_small (hf : Continuous f) (hb : ∀ x, |f x| ≤ B) (hp : 0 ≤ B) :
    |U.panelMean P h (residual P h f t)| ≤ err f B t := by
  let c := guess P h f t (U.header P h)
  have he (j : Pos A t) (d : DSlot A t) :
      residual P h f t (U.lineAt P h d.val j.val) = f (U.lineAt P h d.val j.val) - c := by
    have hd : Valid A t d.val := ⟨Nat.cast_nonneg _, Int.ofNat_lt.mpr d.isLt⟩
    have hj : Inside A t j.val := ⟨Nat.cast_nonneg _, Int.ofNat_lt.mpr j.isLt⟩
    rw [residual,predict,U.response_at P h hd hj]
  have hh (j : Pos A t) :
      U.sample P h (residual P h f t) j.val = U.sample P h f j.val - c := by
    unfold sample
    simp only [he,E_sub,E_const]
  rw [panelMean]
  simp only [hh,E_sub,E_const]
  exact U.predict_close P h hf hb hp

end Panel

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListOrder -/

/-! Reordering the span digit, low residue, and randomizing digit inside an aligned rank block proves the desired predictor bound there. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists Limit Filter Topology
open scoped Tower.Chain ENNReal

attribute [local instance] streamTop

variable {A : Fleet}

theorem tile_order (t : ℕ) (g : ℤ → ℝ) (a : ℤ) :
    chunk ((deck A).D A (t+1)) g (((deck A).D A (t+1):ℤ)*a) =
    E (fun k : Fin (spanAt A t) => E (fun j : Panel.Pos A t =>
      E (fun d : Panel.DSlot A t => g (site a k d.val j.val)))) := by
  nth_rw 1 [level]
  rw [subblocks]
  simp only [subblocks]
  simp only [e_chunk]
  rw [E_swap]
  apply Lists.congr
  intro k
  rw [E_swap]
  apply Lists.congr
  intro j
  apply Lists.congr
  intro d
  congr 1
  simp only [site,Deck.next,end_eq,Nat.cast_mul]
  ring

variable {S : Set Profile} (P : Plan S) (h : Ready A)

def evaluate (f : Stream V → ℝ) (n : ℕ) (a : ℤ) :=
  f (move V a (display ((layout A).print P h) n))

theorem aligned_error {f : Stream V → ℝ} {B : ℝ}
    (hf : Continuous f) (hb : ∀ x, |f x| ≤ B) (hp : 0 ≤ B)
    {t n : ℕ} (hn : t < n) (a : ℤ) :
    |chunk ((deck A).D A (t+1)) (evaluate P h (Panel.residual P h f t) n)
      (((deck A).D A (t+1):ℤ)*a)| ≤ Panel.err f B t := by
  rw [tile_order]
  apply E_bound
  intro k
  exact Panel.residual_small P h ⟨n,hn,a,k⟩ hf hb hp

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListFree -/

/-! The translation of an interval costs two intervals of the same length less than one block. This is uniform in the starting integer and in the cutoff. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

open Limit
variable {A : Fleet} {t : ℕ}

variable {d m : ℕ} {g : ℤ → ℝ} {B ε : ℝ}

theorem block_abs (hb : ∀ j, |g j| ≤ B) (l : ℕ) (a : ℤ) :
    |block l g a| ≤ l*B := by
  unfold block
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s:=range l) (fun j _ => hb (j+a))

theorem chunk_bounds (he : ∀ a : ℤ, |chunk d g (d*a)| ≤ ε)
    (hm : 0 < m) (a : ℤ) : |chunk (m*d) g (d*a)| ≤ ε := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  rw [subblocks]
  apply E_bound
  intro i
  rw [show (i.val:ℤ)*d + d*a = d*(i.val+a) by ring]
  exact he _

theorem unaligned (hd : 0 < d) (he : ∀ a : ℤ, |chunk d g (d*a)| ≤ ε)
    (hb : ∀ j, |g j| ≤ B) (hm : 0 < m) (a : ℤ) :
    |chunk (m*d) g a| ≤ ε + 2*B/m := by
  obtain ⟨b,k,hk,rfl⟩ := Routing.aligned hd a
  have ha := chunk_bounds he hm b
  have hn : 0 < ((m*d:ℕ):ℝ) := by positivity
  rw [chunk,abs_div,abs_of_pos hn,div_le_iff₀ hn] at ha ⊢
  have hh := block_add k (m*d) g (d*b)
  rw [add_comm k,block_add] at hh
  have hl := abs_le.mp (block_abs hb k (d*b))
  have hr := abs_le.mp (block_abs hb k ((↑(m*d:ℕ):ℤ)+d*b))
  have hu : (k:ℝ)*B ≤ d*B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) ((abs_nonneg _).trans (hb 0))
  have hm' : 2*B/m*((m*d:ℕ):ℝ) = 2*(d*B) := by
    rw [Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
    ring
  rw [add_mul,hm',abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp ha
  constructor <;> linarith

end Katznelson.Refresh
end
end

/-! ## Katznelson.ListMoment -/

/-! The finite averaging criterion of Section 12, for the actual coloring, every continuous observable, every integer translate and all sufficiently high cutoffs. -/
section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists Limit Filter Topology
open scoped Tower.Chain ENNReal

attribute [local instance] streamTop

variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A)

def toll (f : Stream V → ℝ) (B : ℝ) (t : ℕ) :=
  Panel.err f B t + 2*(2*B)/((t:ℝ)+1)

theorem uniform_error {f : Stream V → ℝ} {B : ℝ}
    (hf : Continuous f) (hb : ∀ x, |f x| ≤ B) (hp : 0 ≤ B) (t : ℕ) :
    Envelope (move V) (display ((layout A).print P h)) (Panel.residual P h f t) (toll f B t) := by
  refine ⟨(t+1) * (deck A).D A (t+1),Nat.mul_pos (Nat.succ_pos _) ((deck A).pos ..),?_⟩
  filter_upwards [eventually_gt_atTop t] with n hn
  intro a
  have ha := unaligned ((deck A).pos A (t+1)) (aligned_error P h hf hb hp hn)
    (fun _ => Panel.residual_bound P h hb hp _ _) (Nat.succ_pos t) a
  rw [Nat.cast_succ] at ha
  simp only [avg,← System.add]
  exact ha

theorem moments (f : Stream V → ℝ) (hf : Continuous f) :
    Nonempty (Moment (display ((layout A).print P h)) f) := by
  obtain ⟨B,hp,hb⟩ := bounded_test hf
  refine ⟨⟨Panel.predict P h f,Panel.predict_cont P h f,B,Panel.predict_bound P h hb hp,
    toll f B,?_,uniform_error P h hf hb hp⟩⟩
  unfold toll
  simpa [div_eq_mul_inv] using (Panel.err_zero (B:=B) hf).add
    ((tendsto_const_nhds (x:=2*(2*B))).mul tendsto_one_div_add_atTop_nhds_zero_nat)

end Katznelson.Refresh
end
end

/-! ## Katznelson.TheoremB -/

/-! Theorem B and Corollary 14.1. The sequence of ranks and the finite randomizing tables are both constructed, not assumed. -/
section
noncomputable section
namespace Katznelson

/-- Theorem B, including the homeomorphism of the entire ergodic boundary.
The lower bound on other witnesses is cardinal, not a topological embedding. -/
theorem theoremB : Prescription := by
  intro S hne hs
  obtain ⟨P⟩ := Routing.plan hne
  exact ⟨_,Routing.Layout.conclude P (Refresh.layout Routing.assemble)
    Routing.schedule hs (Refresh.moments P Routing.schedule)⟩

open Filter Topology

/-- Corollary 14.1(i). -/
theorem finite_step (n : ℕ) :
    ∃ R : Set ℕ, 0 ∉ R ∧ TRn n R ∧ ¬ TRn (n+1) R ∧
      ∃ Y : Binary, Y.Avoids R ∧ Nonempty (Fin (n+1) ≃ Y.act.Boundary) :=
  consecutive theoremB n

/-- Corollary 14.1(ii). The non-limit terms are the images of positive integers. -/
theorem countable_step :
    ∃ R : Set ℕ, 0 ∉ R ∧ TRfin R ∧ ¬ TRcount R ∧
      ∃ Y : Binary, Y.Avoids R ∧ ∃ e : ℕ ≃ Y.act.Boundary,
        Tendsto e atTop (𝓝 (e 0)) :=
  finite_countable theoremB

/-- Corollary 14.1(iii), with exact cardinality for every minimal witness. -/
theorem cantor_step :
    ∃ R : Set ℕ, 0 ∉ R ∧ TRcount R ∧ ¬ TopRec R ∧ HasContinuumWitnesses R ∧
      ∃ Y : Binary, Y.Avoids R ∧ Nonempty (Profile ≃ₜ Y.act.Boundary) :=
  countable_continuum theoremB

end Katznelson
end
end

/-! ## Katznelson.ExampleWords -/

/-! Section 14: the word at index zero is the all-zero word. Each remaining index j designates the single one in position j. -/
section
noncomputable section
namespace Katznelson.Examples
open Finset

abbrev Word (m : ℕ) := Fin m → Bool

def prefixWord (m : ℕ) (p : Profile) : Word m := fun i => p i.val

def extend {m : ℕ} (w : Word m) : Profile :=
  fun i => if hi : i < m then w ⟨i,hi⟩ else false

theorem read_extend {m : ℕ} (w : Word m) : prefixWord m (extend w) = w := by
  funext i
  exact dite_eq_left i.isLt

theorem zeros (m : ℕ) : prefixWord m (spot 0) = fun _ => false := by
  funext i; simp [prefixWord,spot]

theorem truncate (m j : ℕ) :
    extend (prefixWord m (spot j)) = spot (if j ≤ m then j else 0) := by
  funext i
  unfold extend prefixWord spot
  split_ifs <;> simp <;> omega

theorem trunc_eq {m j : ℕ} (hj : j ≤ m) :
    extend (prefixWord m (spot j)) = spot j := by rw [truncate,ite_eq_left hj]

def sparse (m k : ℕ) := fun i : Fin (k+1) => prefixWord m (spot i.val)

theorem sparse_inj {m k : ℕ} (hk : k ≤ m) : Function.Injective (sparse m k) := by
  intro i j he
  have h := congrArg extend he
  rw [sparse,sparse,trunc_eq (by omega : i.val ≤ m),trunc_eq (by omega : j.val ≤ m)] at h
  exact Fin.ext (spot_inj h)

end Katznelson.Examples
end
end

/-! ## Katznelson.ExampleTable -/

/-! The middle column and all three batch counts of the table. Cardinality counts different prefixes, not profiles which extend them. -/
section
noncomputable section
namespace Katznelson.Examples
open Finset

def words (P : Set Profile) (m : ℕ) := prefixWord m '' P

theorem finite_words (m n : ℕ) :
    words (finiteProfiles n) m = Set.range (sparse m (min m n)) := by
  ext w
  constructor
  · rintro ⟨p,⟨i,rfl⟩,rfl⟩
    by_cases hi : i.val ≤ m
    · exact ⟨⟨i.val,by omega⟩,rfl⟩
    refine ⟨0,?_⟩
    apply funext
    intro j
    simp [sparse,prefixWord,spot,show j.val+1 ≠ i.val by omega]
  rintro ⟨i,rfl⟩
  exact ⟨spot i.val,⟨⟨i.val,by omega⟩,rfl⟩,rfl⟩

theorem limit_words (m : ℕ) : words limitProfiles m = Set.range (sparse m m) := by
  ext w
  constructor
  · rintro ⟨p,⟨i,rfl⟩,rfl⟩
    by_cases hi : i ≤ m
    · exact ⟨⟨i,by omega⟩,rfl⟩
    refine ⟨0,?_⟩
    funext j
    simp [sparse,prefixWord,spot,show j.val+1 ≠ i by omega]
  rintro ⟨i,rfl⟩
  exact ⟨spot i.val,⟨i.val,rfl⟩,rfl⟩

theorem all_words (m : ℕ) : words Set.univ m = Set.univ :=
  Set.eq_univ_of_forall fun w => ⟨extend w,Set.mem_univ _,read_extend w⟩

theorem sparse_size {m k : ℕ} (h : k ≤ m) :
    Nat.card (Set.range (sparse m k)) = k+1 := by
  rw [← Nat.card_congr (Equiv.ofInjective (sparse m k) (sparse_inj h)),Nat.card_fin]

theorem table_counts (m n : ℕ) :
    Nat.card (words (finiteProfiles n) m) = 1 + min m n ∧
    Nat.card (words limitProfiles m) = m+1 ∧
    Nat.card (words Set.univ m) = 2^m := by
  rw [finite_words,limit_words,all_words,sparse_size (min_le_left _ _),
    sparse_size le_rfl,Nat.card_congr (Equiv.Set.univ (Word m))]
  simp [Word,Nat.card_eq_fintype_card,add_comm]


def ZeroFill (P : Set Profile) := ∀ m, ∀ w ∈ words P m, extend w ∈ P

theorem finite_fill (n : ℕ) : ZeroFill (finiteProfiles n) := by
  intro m w hw
  obtain ⟨j,rfl⟩ := (finite_words m n ▸ hw : w ∈ Set.range (sparse m (min m n)))
  unfold sparse
  rw [trunc_eq (by omega : j.val ≤ m)]
  exact ⟨⟨j.val,by omega⟩,rfl⟩

theorem limit_fill : ZeroFill limitProfiles := by
  rintro m w ⟨p,⟨i,rfl⟩,rfl⟩
  rw [truncate]
  exact Set.mem_range_self _

theorem all_fill : ZeroFill Set.univ := fun _ _ _ => Set.mem_univ _

end Katznelson.Examples
end
end

/-! ## Katznelson.ExampleLex -/

/-! The printed stage order: the finite set of distinct admissible prefixes is sorted by lexicographic order. -/
section
noncomputable section
namespace Katznelson.Examples
open Finset

variable (S : Set Profile)

def entries (m : ℕ) : Set (Lex (Word m)) := {w | ofLex w ∈ words S m}

def plain (m : ℕ) : entries S m ≃ words S m where
  toFun w := ⟨ofLex w.val,w.property⟩
  invFun w := ⟨toLex w.val,w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def countAt (m : ℕ) := Nat.card (words S m)

theorem many (hn : S.Nonempty) (m : ℕ) : 0 < countAt S m := by
  have : Nonempty (words S m) := (hn.image _).to_subtype
  exact Nat.card_pos

def ordered (m : ℕ) : Fin (countAt S m) ≃o entries S m := by
  classical
  letI := Fintype.ofFinite (entries S m)
  exact Fintype.orderIsoFinOfCardEq _ (Nat.card_eq_fintype_card.symm.trans
    (Nat.card_congr (plain S m)))

def enumerate (m : ℕ) : Fin (countAt S m) ≃ words S m :=
  (ordered S m).toEquiv.trans (plain S m)

theorem lexicographic (m : ℕ) {i j : Fin (countAt S m)} (hij : i < j) :
    toLex (enumerate S m i).val < toLex (enumerate S m j).val :=
  (ordered S m).strictMono hij

end Katznelson.Examples
end
end

/-! ## Katznelson.ExampleStage -/

/-! A countable concatenation of nonempty finite stages. The indexing is unambiguous even when a stage contains just the zero word. -/
section
noncomputable section
namespace Katznelson.Examples
open Finset

variable {S : Set Profile} (hn : S.Nonempty)

/-- start of stage m+1 in the zero-based list of batches -/
def initial (S : Set Profile) : ℕ → ℕ
  | 0 => 0
  | m+1 => initial S m + countAt S (m+1)

include hn

theorem advance : StrictMono (initial S) := strictMono_nat_of_lt_succ fun i => by
  rw [initial]
  exact Nat.lt_add_of_pos_right (many S hn _)

theorem stage (n : ℕ) : ∃ m, initial S m ≤ n ∧ n < initial S (m+1) := by
  induction n with
  | zero => exact ⟨0,le_refl _,(advance hn) (Nat.lt_succ_self 0)⟩
  | succ n ih =>
    obtain ⟨m,h₁,h₂⟩ := ih
    by_cases he : n+1 < initial S (m+1)
    · exact ⟨m,by omega,he⟩
    exact ⟨m+1,by omega,by have hu : initial S (m+1) < initial S (m+1+1) := advance hn (Nat.lt_succ_self _); omega⟩

theorem locate (n : ℕ) :
    ∃ (m : ℕ) (j : Fin (countAt S (m+1))), n = initial S m + j.val := by
  obtain ⟨m,h₁,h₂⟩ := stage hn n
  rw [initial] at h₂
  exact ⟨m,⟨n - initial S m,by omega⟩,by simp [Nat.add_sub_of_le h₁]⟩

theorem same_stage {m l : ℕ} {i : Fin (countAt S (m+1))} {j : Fin (countAt S (l+1))}
    (he : initial S m + i.val = initial S l + j.val) : m = l := by
  have hu := (advance hn).lt_iff_lt.mp (show initial S m < initial S (l+1) by
    rw [initial]; omega)
  have hv := (advance hn).lt_iff_lt.mp (show initial S l < initial S (m+1) by
    rw [initial]; omega)
  omega


theorem concatenate (hz : ZeroFill S) : ∃ p : ℕ → Profile, (∀ n, p n ∈ S) ∧
    ∀ m (i : Fin (countAt S (m+1))), p (initial S m + i.val) =
      extend (enumerate S (m+1) i).val := by
  choose a j he using locate hn
  refine ⟨fun n => extend (enumerate S (a n+1) (j n)).val,
    fun n => hz _ _ (enumerate S _ _).property,?_⟩
  intro m i
  have aux (l : ℕ) (k : Fin (countAt S (l+1))) (hk : initial S m + i.val = initial S l + k.val) :
      extend (enumerate S (l+1) k).val = extend (enumerate S (m+1) i).val := by
    have hl := same_stage hn hk
    subst l
    rw [show k = i from Fin.ext (by omega)]
  exact aux _ _ (he _)

end Katznelson.Examples
end
end

/-! ## Katznelson.ExamplePlan -/

/-! The actual lexicographic queue is a valid Plan, so its labels may be fed through every subsequent step of the prescription proof. -/
section
noncomputable section
namespace Katznelson.Examples
open Finset

open Routing
variable {S : Set Profile}

def InOrder (P : Plan S) : Prop :=
  ∀ m (i : Fin (countAt S (m+1))),
    P.p (initial S m + i.val) = extend (enumerate S (m+1) i).val

theorem printed (hn : S.Nonempty) (hz : ZeroFill S) : ∃ P : Plan S, InOrder P := by
  obtain ⟨p,hp,he⟩ := concatenate hn hz
  refine ⟨⟨p,hp,?_⟩,he⟩
  intro m z h
  let w : words S (m+1) := ⟨prefixWord (m+1) z,⟨z,h,rfl⟩⟩
  let i := (enumerate S (m+1)).symm w
  have hv : enumerate S (m+1) i = w := (enumerate S _).apply_symm_apply _
  refine ⟨initial S m + i.val, (advance hn).id_le m |>.trans (Nat.le_add_right ..), ?_⟩
  intro j hj
  rw [he,hv,extend,dite_eq_left (show ask j < m+1 by have := ask_le j; omega)]
  rfl

theorem unbounded_batches (hn : S.Nonempty) (m : ℕ) (p : Profile) (hp : p ∈ S) :
    ∃ n ≥ m, ∀ P : Plan S, InOrder P → prefixWord (m+1) (P.p n) = prefixWord (m+1) p := by
  let w : words S (m+1) := ⟨prefixWord (m+1) p,⟨p,hp,rfl⟩⟩
  let i := (enumerate S (m+1)).symm w
  have hi : enumerate S (m+1) i = w := (enumerate S _).apply_symm_apply _
  refine ⟨initial S m + i.val,(advance hn).id_le m |>.trans (Nat.le_add_right ..),fun P hP => ?_⟩
  rw [hP m i,hi,read_extend]

end Katznelson.Examples
end
end

/-! ## Katznelson.ExampleIndices -/

/-! The first eight questions in Section 8, and the first and later occurrences of question four in Section 14. -/
section
noncomputable section
namespace Katznelson.Examples
open Finset

open Routing

/-- Zero-based values of the first eight displayed questions. -/
theorem first_eight :
    ask 0 = 0 ∧ ask 1 = 1 ∧ ask 2 = 0 ∧ ask 3 = 2 ∧
    ask 4 = 0 ∧ ask 5 = 1 ∧ ask 6 = 0 ∧ ask 7 = 3 :=
  ⟨odd_multiple 0 0,odd_multiple 1 0,odd_multiple 0 1,odd_multiple 2 0,
    odd_multiple 0 2,odd_multiple 1 1,odd_multiple 0 3,odd_multiple 3 0⟩

def question (i : ℕ) := ask (i-1)+1

theorem printed_eight :
    [1,2,3,4,5,6,7,8].map question = [1,2,1,3,1,2,1,4] := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := first_eight
  norm_num [question,a,b,c,d,e,f,g,h]

theorem fourth :
    question 8 = 4 ∧ (∀ i : ℕ, 1 ≤ i → i < 8 → question i ≠ 4) ∧
    ∀ n, ∃ i > n, question i = 4 := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := first_eight
  refine ⟨congrArg (· + 1) h,?_,?_⟩
  · intro i h₁ h₂
    interval_cases i <;> norm_num [question,a,b,c,d,e,f,g]
  intro n
  obtain ⟨i,hi,hj⟩ := repeats 3 n
  exact ⟨i+1,by omega,by rw [question,Nat.add_sub_cancel,hj]⟩

end Katznelson.Examples
end
end

/-! ## Katznelson.ExamplePairs -/

/-! The record pairings described in Section 8. The statements take their parameters in the manuscript's one-based indexing. -/
section
noncomputable section
namespace Katznelson.Examples
open Finset

open Routing

theorem seconds {D : Archive} (hq : D.question = ask) {a b : Record}
    (ha : a ∈ D.records) (hb : b ∈ D.records) (hd : a.bit ≠ b.bit)
    (hi : a.first + 1 = 2) (hl : a.last + 1 < 6) (hj : b.first + 1 = 6) :
    D.Compatible a b ∧ (a.d - b.d).natAbs ∈ D.forbidden := by
  have h : D.Compatible a b := by
    refine ⟨ha,hb,by omega,?_,hd⟩
    rw [hq,show a.first = 1 by omega,show b.first = 5 by omega]
    exact first_eight.2.1.trans first_eight.2.2.2.2.2.1.symm
  exact ⟨h,a,b,h,rfl⟩

theorem thirds {D : Archive} (hq : D.question = ask) {a b : Record}
    (hi : a.first+1 = 3) (hj : b.first+1 = 6) : ¬ D.Compatible a b := by
  intro hc
  have he := hc.2.2.2.1
  rw [hq,show a.first = 2 by omega,show b.first = 5 by omega,
    first_eight.2.2.1,first_eight.2.2.2.2.2.1] at he
  contradiction

end Katznelson.Examples
end
end

/-! ## Katznelson.ExampleFour -/

/-! The exact prefix 0100, the four resulting high bits, the common high profile, and exclusion of any same-batch mask in the second test. -/
section
noncomputable section
namespace Katznelson.Examples
open Finset

open Routing
variable {S : Set Profile}

theorem occurs (hn : S.Nonempty) (P : Plan S) (ho : InOrder P)
    (h : spot 2 ∈ S) : ∃ n ≥ 3, P.p n = spot 2 := by
  let w : words S 4 := ⟨prefixWord 4 (spot 2),⟨_,h,rfl⟩⟩
  obtain ⟨i,hi⟩ := (enumerate S 4).surjective w
  refine ⟨initial S 3 + i.val,((advance hn).id_le 3).trans (Nat.le_add_right ..),?_⟩
  rw [ho 3 i,hi]
  exact trunc_eq (by decide)

theorem four_batch (hn : S.Nonempty) (P : Plan S) (ho : InOrder P) (h : spot 2 ∈ S) :
    ∃ n ≥ 3,
      [0,1,2,3].map (P.p n) = [false,true,false,false] ∧
      [0,1,2,3].map (fun i => P.answer (start n+i)) = [false,true,false,false] ∧
      (∀ i < 4, P.atRank (start n+i) = spot 2) ∧
      ∀ j, start n ≤ j → j < start n + 1 → ¬ enabled P n 1 j := by
  obtain ⟨n,h₁,h₂⟩ := occurs hn P ho h
  refine ⟨n,h₁,?_,?_,?_,?_⟩
  · rw [h₂]; rfl
  · obtain ⟨a,b,c,d,_⟩ := first_eight
    simp only [List.map_cons,List.map_nil,P.bit (show 0 ≤ n by omega),
      P.bit (show 1 ≤ n by omega),P.bit (show 2 ≤ n by omega),P.bit h₁,h₂,a,b,c,d]
    rfl
  · exact fun i hi => (P.same (by omega : i ≤ n)).trans h₂
  exact fun _ hj _ hk => (not_lt.mpr hj) hk.1

end Katznelson.Examples
end
end

/-! ## Katznelson.ExampleFinite -/

/-! Section 4: any one positive distance and the three distances 1, 2, 4, including the exact chromatic numbers. -/
section
noncomputable section
namespace Katznelson.Examples
open Finset

theorem single_distance {r : ℕ} (hr : 0 < r) :
    FiniteTest 1 {r} ∧ ChromaticNumber {r} 2 := by
  have hf : FiniteTest 1 {r} := by
    refine ⟨Set.finite_singleton _,fun α => ⟨r,rfl,hr,fun i => ?_⟩⟩
    exact (torus_half _).trans_lt (by norm_num)
  refine ⟨hf,⟨?_,fun k hk => lower_finite (d:=1) (by decide) k (by omega) {r} hf⟩⟩
  refine ⟨fun i => ⟨((i/r)%2).toNat,by omega⟩,?_⟩
  rintro n (rfl : n = r) _ i h
  have he := congrArg Fin.val h
  change (((i+n)/n)%2).toNat = ((i/n)%2).toNat at he
  rw [Int.add_ediv_of_dvd_right (dvd_refl _),Int.ediv_self (by omega)] at he
  omega

theorem three_distances :
    FiniteTest 2 {1,2,4} ∧ ChromaticNumber {1,2,4} 3 := by
  have hf : FiniteTest 2 {1,2,4} := ⟨by simp,by simpa using tests_two⟩
  exact ⟨hf,example_two,fun k hk => lower_finite (d:=2) (by decide) k (by omega) _ hf⟩

end Katznelson.Examples
end
end

/-! ## Katznelson.ExampleSets -/

/-! Connecting the lexicographic stage table to the proof, not merely counting its entries. -/
section
noncomputable section
namespace Katznelson.Examples
open Finset

open Routing
variable {S : Set Profile}

def distances (P : Plan S) :=
  (archive P schedule ((Refresh.layout assemble).deck.D assemble)).forbidden

theorem arranged (hn : S.Nonempty) (hc : IsClosed S) (hz : ZeroFill S) :
    ∃ P : Plan S, InOrder P ∧ Prescribes (distances P) S := by
  obtain ⟨P,ho⟩ := printed hn hz
  exact ⟨P,ho,Layout.conclude P (Refresh.layout assemble) schedule hc
    (Refresh.moments P schedule)⟩

/-- The examples of Section 14 use the actual records from the ordered plans. -/
theorem separating_sets (n : ℕ) :
    (∃ P : Plan (finiteProfiles n), InOrder P ∧ Prescribes (distances P) (finiteProfiles n)) ∧
    (∃ P : Plan limitProfiles, InOrder P ∧ Prescribes (distances P) limitProfiles) ∧
    (∃ P : Plan Set.univ, InOrder P ∧ Prescribes (distances P) Set.univ) :=
  ⟨arranged (Set.range_nonempty _) (Set.finite_range _).isClosed (finite_fill n),
    arranged (Set.range_nonempty _) limit_closed limit_fill,
    arranged Set.univ_nonempty isClosed_univ all_fill⟩

end Katznelson.Examples
end
end

/-! ## Katznelson.UniformOrbits -/

/-! Uniform convergence of empirical laws, allowing arbitrary starting points. -/
section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


open scoped BoundedContinuousFunction
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [MetrizableSpace X] [Nonempty X]

theorem uniform_laws {T : System X} {μ : ProbabilityMeasure X}
    (hu : ∀ ν, T.InvariantLaw ν → ν = μ)
    {V : Set (ProbabilityMeasure X)} (hv : V ∈ 𝓝 μ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : X, T.orbitLaw (point x) n ∈ V := by
  by_contra h
  have bad : ∀ N : ℕ, ∃ m ≥ N, ∃ x : X, T.orbitLaw (point x) m ∉ V := by
    intro N
    obtain ⟨m,hm,he⟩ := frequently_atTop.mp (not_eventually.mp h) N
    exact ⟨m,hm,not_forall.mp he⟩
  choose φ hφ hbad using bad
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have select (m : ℕ) : ∃ x : X,
      (∃ i, φ i = m) → T.orbitLaw (point x) m ∉ V := by
    by_cases e : ∃ i, φ i = m
    · obtain ⟨i,rfl⟩ := e
      obtain ⟨x,hx⟩ := hbad i
      exact ⟨x,fun _ => hx⟩
    · exact ⟨Classical.arbitrary X,fun he => (e he).elim⟩
  choose y hy using select
  obtain ⟨ν,_,ψ,hψ,hν⟩ := isCompact_univ.tendsto_subseq
    (x := fun i => T.orbitLaw (point (y (φ i))) (φ i)) (fun _ => mem_univ _)
  have eq := hu ν (T.weak_invariant (fun m => point (y m))
    (ht.comp hψ.tendsto_atTop) hν)
  subst ν
  obtain ⟨n,hn⟩ := (hν.eventually (show ∀ᶠ u in 𝓝 μ, u ∈ V from hv)).exists
  exact hy (φ (ψ n)) ⟨ψ n,rfl⟩ hn

omit [Nonempty X] in
theorem empirical_value (T : System X) (g : X →ᵇ ℝ) (n : ℕ) (x : X) :
    (∫ z, g z ∂(T.orbitLaw (point x) n : Measure X)) =
      ((n : ℝ)+1)⁻¹ * ∑ i ∈ Finset.range (n+1), g (T i x) := by
  unfold System.orbitLaw
  rw [mix_integral, Finset.card_range, Nat.cast_add, Nat.cast_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [System.translates,point_map (T.cont _).measurable]
  exact integral_dirac _ _


theorem uniform_sums {T : System X} {μ : ProbabilityMeasure X}
    (hu : ∀ ν, T.InvariantLaw ν → ν = μ)
    (g : X →ᵇ ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : X,
      |((n : ℝ)+1)⁻¹ * (∑ i ∈ Finset.range (n+1), g (T i x)) -
        ∫ z, g z ∂(μ : Measure X)| < ε := by
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (show Tendsto (fun v : ProbabilityMeasure X => v) (𝓝 μ) (𝓝 μ) from tendsto_id) g
  have hv := Metric.tendsto_nhds.mp h ε he
  filter_upwards [uniform_laws hu hv] with n hn
  intro x
  have hx := hn x
  rw [← empirical_value,← Real.dist_eq]
  exact hx

end Katznelson.Paper
end
end

/-! ## Katznelson.CylinderFrequency -/

/-! Binary cylinder counts on arbitrary translates, with no typical-point exception. -/
section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


open scoped BoundedContinuousFunction

def cluster (Y : Binary) (F : Finset ℤ) (w : Bits) : Set Y.states :=
  {x | ∀ k ∈ F, x.val k = w k}

theorem cluster_clopen (Y : Binary) (F : Finset ℤ) (w : Bits) :
    IsClopen (cluster Y F w) := by
  have h (k : ℤ) : IsClopen {x : Y.states | x.val k = w k} := by
    have hc : Continuous (fun x : Y.states => x.val k) :=
      (continuous_apply k).comp continuous_subtype_val
    exact ⟨(isClosed_discrete {w k}).preimage hc,(isOpen_discrete {w k}).preimage hc⟩
  unfold cluster
  simp only [Set.ofPred_forall]
  exact ⟨isClosed_iInter fun i => isClosed_iInter fun _ => (h i).1,
    isOpen_biInter_finset fun i _ => (h i).2⟩

def probe (Y : Binary) (F : Finset ℤ) (w : Bits) : Y.states →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨(cluster Y F w).indicator (fun _ => 1),
      (cluster_clopen Y F w).continuous_indicator continuous_const⟩

open Classical in
def hits (y : Bits) (F : Finset ℤ) (w : Bits) (a : ℤ) (N : ℕ) :=
  (Finset.range N).filter fun i : ℕ => ∀ k ∈ F, y (k+(a+i)) = w k

theorem evaluate (Y : Binary) (F : Finset ℤ) (w : Bits) (x : Y.states) (a : ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range n, probe Y F w (Y.act i (Y.act a x))) =
      ((hits x.val F w a n).card : ℝ) := by
  classical
  let p : ℕ → Prop := fun i => ∀ k ∈ F, x.val (k+(a+i)) = w k
  let _ : DecidablePred p := Classical.decPred p
  have h (i : ℕ) : probe Y F w (Y.act i (Y.act a x)) = if p i then (1:ℝ) else 0 := by
    rw [← Y.act.add,add_comm]
    change (cluster Y F w).indicator (fun _ => (1 : ℝ)) (Y.act (a+i) x) = _
    by_cases hp : p i
    · rw [ite_eq_left hp,indicator_of_mem (show Y.act (a+i) x ∈ cluster Y F w from hp)]
    · rw [ite_eq_right hp,indicator_of_notMem (show Y.act (a+i) x ∉ cluster Y F w from hp)]
  simp_rw [h]
  rw [Finset.sum_boole]
  unfold hits
  congr 2
  ext i
  simp [p]


def frequencies (y : Bits) : Prop :=
  ∀ F : Finset ℤ, ∀ w : Bits, ∃ d : ℝ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ a : ℤ,
      |((hits y F w a (n+1)).card : ℝ) / ((n:ℝ)+1) - d| < ε

theorem strict_frequencies {Y : Binary} (h : Y.Strict) (x : Y.states) :
    frequencies x.val := by
  obtain ⟨μ,_,hu⟩ := h
  intro F w
  refine ⟨∫ z, probe Y F w z ∂(μ : Measure Y.states),fun ε he => ?_⟩
  filter_upwards [uniform_sums hu (probe Y F w) he] with n hn
  intro a
  have hy := hn (Y.act a x)
  rw [evaluate] at hy
  rw [div_eq_mul_inv,mul_comm]
  exact hy

end Katznelson.Paper
end
end

/-! ## Katznelson.Banach -/

/-! Identification of the interval test with the limsup of the suprema of translated densities. -/
section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


open Classical in
/-- Count terms in a+1,...,a+N by the offset 0 ≤ i < N. -/
def proportion (A : Set ℤ) (N : ℕ) (a : ℤ) : ℝ :=
  (((Finset.range N).filter (fun i : ℕ => a+1+i ∈ A)).card : ℝ) / N

def maximal (A : Set ℤ) (N : ℕ) : ℝ := ⨆ a : ℤ, proportion A N a

def upperBanach (A : Set ℤ) : ℝ := limsup (maximal A) atTop

variable (A : Set ℤ)

theorem proportion_le (N : ℕ) (a : ℤ) : proportion A N a ≤ 1 := by
  classical
  by_cases hn : N = 0
  · simp [proportion,hn]
  rw [proportion,div_le_iff₀ (by positivity),one_mul]
  exact Nat.cast_le.mpr ((Finset.card_le_card (Finset.filter_subset _ _)).trans
    (Finset.card_range N).le)

theorem le_maximal (N : ℕ) (a : ℤ) : proportion A N a ≤ maximal A N :=
  le_ciSup (show BddAbove (range (proportion A N)) from
    ⟨1,by rintro _ ⟨b,rfl⟩; exact proportion_le A N b⟩) a

theorem maximal_nonneg (N : ℕ) : 0 ≤ maximal A N :=
  le_trans (show 0 ≤ proportion A N 0 by unfold proportion; positivity) (le_maximal A N 0)

theorem bounded : IsBoundedUnder (· ≤ ·) atTop (maximal A) :=
  isBoundedUnder_of_eventually_le (a := 1)
    (Eventually.of_forall fun N => ciSup_le (proportion_le A N))

theorem cobounded : IsCoboundedUnder (· ≤ ·) atTop (maximal A) :=
  (isBoundedUnder_of_eventually_ge (Eventually.of_forall (maximal_nonneg A))).isCoboundedUnder_le

theorem upper_nonneg : 0 ≤ upperBanach A :=
  le_limsup_of_frequently_le (Eventually.of_forall (maximal_nonneg A)).frequently (bounded A)

theorem shift_count (m : ℕ) (a : ℤ) :
    proportion A (m+1) a = ((offsets A (a+1) m).card : ℝ) / ((m:ℝ)+1) := by
  unfold proportion offsets
  rw [Nat.cast_add,Nat.cast_one]

theorem positive_iff : 0 < upperBanach A ↔ Positive A := by
  constructor
  · intro h
    obtain ⟨δ,hδ,hlt⟩ := exists_between h
    refine ⟨δ,hδ,fun N => ?_⟩
    obtain ⟨n,hn,hn'⟩ := frequently_atTop.mp
      (frequently_lt_of_lt_limsup (cobounded A) hlt) (N+1)
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
    obtain ⟨a,ha⟩ := exists_lt_of_lt_ciSup (show δ < ⨆ a, proportion A (m+1) a from hn')
    rw [shift_count,lt_div_iff₀ (by positivity)] at ha
    exact ⟨m,by omega,a+1,ha.le⟩
  · rintro ⟨δ,hδ,h⟩
    refine lt_of_lt_of_le hδ (le_limsup_of_frequently_le (frequently_atTop.mpr ?_) (bounded A))
    intro N
    obtain ⟨m,hm,a,ha⟩ := h N
    refine ⟨m+1,by omega,le_trans ?_ (le_maximal A _ (a-1))⟩
    rw [shift_count,sub_add_cancel,le_div_iff₀ (by positivity)]
    exact ha

theorem zero_iff : upperBanach A = 0 ↔ ¬ Positive A := by
  rw [← positive_iff,not_lt]
  exact ⟨fun h => h.le,fun h => le_antisymm h (upper_nonneg A)⟩

/-- Proposition 3.1 in terms of the displayed limsup. -/
theorem folner_density (h : 0 < upperBanach A) :
    ∃ B : Box, upperBanach (B.region \ Diff A) = 0 := by
  obtain ⟨B,hb⟩ := folner ((positive_iff A).mp h)
  exact ⟨B,(zero_iff _).mpr hb⟩

end Katznelson.Paper
end
end

/-! ## Katznelson.WordConclusion -/

/-! Corollary 7.1 and its following assertion on uniform frequencies, with the same sequence. -/
section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


/-- Uniform recurrence applies to every finite pattern actually seen,
not just the initial segment or the pattern centered at zero. -/
theorem every_pattern {y : Bits} (hy : UniformWord y)
    (F : Finset ℤ) (w : Bits) (a : ℤ) (h : ∀ i ∈ F, y (i+a) = w i) :
    Syndetic {t : ℤ | ∀ i ∈ F, y (i+t) = w i} := by
  obtain ⟨G,hG⟩ := hy (F.image fun i => i+a)
  refine ⟨G,fun b => ?_⟩
  obtain ⟨j,hj,hp⟩ := hG (b-a)
  refine ⟨j,hj,fun i hi => ?_⟩
  rw [← h i hi,show i+(b+j) = i+a+(b-a+j) by ring]
  exact hp _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)


theorem with_frequencies :
    ∃ y : Bits, UniformWord y ∧ frequencies y ∧ GapFour (Ones y) ∧
      (∀ B : Box, ¬ B.region ⊆ Diff (Ones y)) ∧
      (∀ B : Box, Bohr (positivePart (B.region \ Diff (Ones y)))) ∧
      ∃ B : Box, upperBanach (B.region \ Diff (Ones y)) = 0 ∧
        upperBanach (Int.ofNat '' positivePart (B.region \ Diff (Ones y))) = 0 := by
  obtain ⟨R,Y,_,_,hR,hs,h4,hav⟩ := theoremA
  obtain ⟨y⟩ := Y.ne.to_subtype
  have hg := Y.gap y h4
  have hb (B : Box) := hR.inside B (fun _ hn hp => Y.avoid_diff y hav hn hp)
  refine ⟨y.val,Y.uniform_word y,strict_frequencies hs y,hg,fun B hs => ?_,hb,?_⟩
  · obtain ⟨n,⟨_,hn,hd⟩,_⟩ := (hb B).exists_pos
    exact hd (hs hn)
  obtain ⟨B,hB⟩ := folner hg.positive
  refine ⟨B,(zero_iff _).mpr hB,(zero_iff _).mpr (fun hp => hB (hp.mono ?_))⟩
  rintro _ ⟨n,hn,rfl⟩
  exact hn.2

end Katznelson.Paper
end
end

/-! ## Katznelson.Generator -/

/-! Equivalence of the integer-action convention and the homeomorphism convention for powers. -/
section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology

variable {X : Type} [TopologicalSpace X]

def action (T : X ≃ₜ X) : System X where
  run n x := (T^n) x
  zero x := by rw [zpow_zero,Homeomorph.one_apply]
  add n m x := by rw [zpow_add,Homeomorph.mul_apply]
  cont n := (T^n).continuous

theorem at_one (T : X ≃ₜ X) : action T 1 = (T : X → X) := by
  funext x
  change (T^(1:ℤ)) x = T x
  rw [zpow_one]

theorem at_nat (T : X ≃ₜ X) (n : ℕ) (x : X) :
    action T n x = (T : X → X)^[n] x := by
  induction n with
  | zero => rw [Nat.cast_zero,System.zero]; rfl
  | succ n ih =>
    rw [Nat.cast_succ,add_comm,System.add,at_one,ih,Function.iterate_succ_apply']

theorem at_generator (T : System X) (n : ℤ) (x : X) :
    action (T.homeo 1) n x = T n x := by
  induction n using Int.induction_on with
  | zero => rw [System.zero,System.zero]
  | succ n ih => rw [add_comm,System.add,System.add,at_one,ih]; rfl
  | pred n ih =>
    apply (T.homeo 1).injective
    rw [← at_one (T.homeo 1),← System.add,show 1+(-(n:ℤ)-1) = -(n:ℤ) by ring,ih]
    change _ = T 1 _
    rw [← System.add]
    ring_nf


theorem minimal_iff (T : X ≃ₜ X) :
    (action T).Minimal ↔ ∀ x, Dense (Set.range (fun n : ℤ => (T ^ n) x)) := by
  constructor
  · intro h x
    refine dense_iff_inter_open.mpr fun U hu hn => ?_
    obtain ⟨i,hi⟩ := h x U hu hn
    exact ⟨(T ^ i) x,hi,i,rfl⟩
  · intro h x U hu hn
    obtain ⟨_,hy,i,rfl⟩ := dense_iff_inter_open.mp (h x) U hu hn
    exact ⟨i,hy⟩

theorem returns_iff (T : X ≃ₜ X) (R : Set ℕ) (U : Set X) :
    (action T).Returns R U ↔
      ∃ n ∈ R, 0 < n ∧ (U ∩ (T : X → X)^[n] ⁻¹' U).Nonempty := by
  constructor
  · rintro ⟨n,hn,hp,x,hx,h⟩
    rw [at_nat] at h
    exact ⟨n,hn,hp,x,hx,h⟩
  · rintro ⟨n,hn,hp,x,hx,h⟩
    exact ⟨n,hn,hp,x,hx,by rw [at_nat]; exact h⟩

variable [MeasurableSpace X] [BorelSpace X]

theorem invariant_iff (T : X ≃ₜ X) (μ : ProbabilityMeasure X) :
    (action T).InvariantLaw μ ↔ MeasurePreserving T (μ : Measure X) μ := by
  rw [← at_one T]
  exact ⟨fun h => h 1,fun h => (action T).orbit_invariant
    (ProbabilityMeasure.toMeasure_injective h.map_eq)⟩

theorem ergodic_iff (T : X ≃ₜ X) (μ : ProbabilityMeasure X) :
    (action T).ErgodicLaw μ ↔ Ergodic T (μ : Measure X) := by
  rw [System.ergodic_iff, at_one]


omit [MeasurableSpace X] [BorelSpace X] in
theorem recover (T : System X) : action (T.homeo 1) = T := by
  have he : (action (T.homeo 1)).run = T.run :=
    funext (fun i => funext (at_generator T i))
  cases T
  unfold action at he ⊢
  congr 1

def ergodics (T : X ≃ₜ X) : Set (ProbabilityMeasure X) :=
  {μ | Ergodic T (μ : Measure X)}

theorem boundary_eq (T : X ≃ₜ X) : (action T).Boundary = ergodics T :=
  Set.ext (fun μ => ergodic_iff T μ)

theorem identifies (T : System X) : T.Boundary = ergodics (T.homeo 1) := by
  rw [← boundary_eq, recover]

end Katznelson.Paper
end
end

/-! ## Katznelson.Literal -/

/-! Direct restatements of the main theorems in terms of homeomorphisms, inverse images, and Mathlib measure predicates. -/
section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


variable {X : Type} [TopologicalSpace X]

def missed (T : X ≃ₜ X) (R : Set ℕ) (U : Set X) : Prop :=
  ∀ r ∈ R, U ∩ (T : X → X)^[r] ⁻¹' U = ∅

theorem omitted {T : X ≃ₜ X} {R : Set ℕ} {U : Set X} (hr : 0 ∉ R) :
    ¬ (action T).Returns R U ↔ missed T R U := by
  rw [returns_iff]
  constructor
  · intro h r hmem
    exact Set.not_nonempty_iff_eq_empty.mp
      (fun hn => h ⟨r,hmem,Nat.pos_of_ne_zero (fun e => hr (e ▸ hmem)),hn⟩)
  · rintro h ⟨r,hmem,_,hne⟩
    exact hne.ne_empty (h r hmem)

abbrev shift (Y : Binary) := Y.act.homeo 1

theorem dense_orbits (Y : Binary) (x : Y.states) :
    Dense (Set.range (fun n : ℤ => (shift Y ^ n) x)) :=
  (minimal_iff (shift Y)).mp (by rw [shift, recover]; exact Y.minimal) x

theorem misses {R : Set ℕ} (hr : 0 ∉ R) {Y : Binary} (h : Y.Avoids R) :
    missed (shift Y) R Y.one := by
  apply (omitted hr).mp
  rw [shift, recover]
  exact h.2

theorem covers {Y : Binary} (h : Y.Four) :
    (⋃ i : Fin 4, (shift Y : Y.states → Y.states)^[i.val] ⁻¹' Y.one) = univ := by
  refine eq_univ_iff_forall.mpr fun x => ?_
  obtain ⟨i,hi⟩ := h x
  apply Set.mem_iUnion.mpr
  refine ⟨i, ?_⟩
  rw [Set.mem_preimage, ← at_nat,shift,recover]
  exact hi

theorem unique {Y : Binary} (h : Y.Strict) :
    ∃! μ : ProbabilityMeasure Y.states, MeasurePreserving (shift Y) (μ : Measure Y.states) μ := by
  have he (μ : ProbabilityMeasure Y.states) :
      MeasurePreserving (shift Y) (μ : Measure Y.states) μ ↔ Y.act.InvariantLaw μ := by
    rw [← invariant_iff,shift,recover]
  simp_rw [he]
  exact h

/-- Theorem A with inverse iterates of one homeomorphism and Mathlib invariance. -/
theorem four_translates :
    ∃ (R : Set ℕ) (Y : Binary), 0 ∉ R ∧ (∀ r ∈ R, 4 ∣ r) ∧ Bohr R ∧
      (∀ x, Dense (Set.range (fun n : ℤ => (shift Y ^ n) x))) ∧
      (∃! μ : ProbabilityMeasure Y.states,
        MeasurePreserving (shift Y) (μ : Measure Y.states) μ) ∧
      Y.one.Nonempty ∧
      (⋃ i : Fin 4, (shift Y : Y.states → Y.states)^[i.val] ⁻¹' Y.one) = univ ∧
      missed (shift Y) R Y.one := by
  obtain ⟨R,Y,h0,hd,hb,hu,hf,ha⟩ := theoremA
  exact ⟨R,Y,h0,hd,hb,dense_orbits Y,unique hu,ha.1,covers hf,misses h0 ha⟩


/-- Theorem B. Only an injection is required in the universal conclusion.
The constructed subshift has a homeomorphism for the weak topology. -/
theorem prescription (P : Set Profile) (hne : P.Nonempty) (hc : IsClosed P) :
    ∃ R : Set ℕ, 0 ∉ R ∧
      (∀ {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [MetrizableSpace Z]
        [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z] (T : Z ≃ₜ Z),
        (∀ x, Dense (Set.range (fun n : ℤ => (T ^ n) x))) →
        (∃ U, IsOpen U ∧ Set.Nonempty U ∧ missed T R U) →
          Nonempty (P ↪ ergodics T)) ∧
      ∃ Y : Binary, (∀ x, Dense (Set.range (fun n : ℤ => (shift Y ^ n) x))) ∧
        Nonempty (P ≃ₜ ergodics (shift Y)) ∧ Y.one.Nonempty ∧ missed (shift Y) R Y.one := by
  obtain ⟨R,h0,hb,Y,ha,hy⟩ := theoremB P hne hc
  refine ⟨R,h0,?_,Y,dense_orbits Y,?_,ha.1,misses h0 ha⟩
  · intro Z _ _ _ _ _ _ T hm h
    rw [← boundary_eq]
    obtain ⟨U,ho,hn,hu⟩ := h
    exact hb (action T) ((minimal_iff T).mpr hm)
      (fun ht => (omitted h0).mpr hu (ht U ho hn))
  · rw [identifies] at hy
    exact hy

end Katznelson.Paper
end
end

/-! ## Katznelson.SharedFrequencies -/

/-! One common word frequency at all points of the subshift, uniformly over all intervals and all sequences. -/
section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


def shared (Y : Binary) : Prop :=
  ∀ F : Finset ℤ, ∀ w : Bits, ∃ d : ℝ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ x : Y.states, ∀ a : ℤ,
      |((hits x.val F w a (n+1)).card : ℝ) / ((n:ℝ)+1) - d| < ε

theorem uniform_over_subshift {Y : Binary} (h : Y.Strict) : shared Y := by
  obtain ⟨μ,_,hu⟩ := h
  intro F w
  refine ⟨∫ z, probe Y F w z ∂(μ : Measure Y.states),fun ε he => ?_⟩
  filter_upwards [uniform_sums hu (probe Y F w) he] with n hn
  intro x a
  have hy := hn (Y.act a x)
  rw [evaluate] at hy
  rw [div_eq_mul_inv,mul_comm]
  exact hy

/-- The observations immediately following Theorem A (p. 4). -/
theorem every_sequence :
    ∃ (R : Set ℕ) (Y : Binary), FourWitness R Y ∧ ChromaticNumber R 4 ∧
      shared Y ∧ ∀ x : Y.states, UniformWord x.val ∧ GapFour (Ones x.val) ∧
        ∀ r ∈ R, (r : ℤ) ∉ Diff (Ones x.val) := by
  obtain ⟨R,Y,h⟩ := theoremA
  have hs := h.2.2.2
  exact ⟨R,Y,h,h.exactly_four,uniform_over_subshift hs.1,fun x =>
    ⟨Y.uniform_word x,Y.gap x hs.2.1,fun _ hr => Y.avoid_diff x hs.2.2 hr
      (Nat.pos_of_ne_zero (fun e => h.1 (e ▸ hr)))⟩⟩

end Katznelson.Paper
end
end

/-! ## Katznelson.Support -/

/-! Topological supports for the limiting graph laws. -/
section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


open scoped ENNReal

/-- Proposition 8.2 with inclusion of topological supports. The convergence
is in the topology on Borel probabilities, i.e. weak convergence. -/
theorem forced_support {X : Type} [TopologicalSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [Nonempty X]
    (D : Archive) (T : System X) (p : Profile) (L : ℕ → ℕ) {η : ℕ → ℝ≥0∞}
    (hη : ∑' i, η i ≠ ∞) (h : Available D L η p) :
    ∃ μ : ProbabilityMeasure X, Ergodic (T 1) (μ : Measure X) ∧
      ∀ k, ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      (∀ᶠ i in atTop, D.question (φ i) = k) →
      ∀ ν : ProbabilityMeasure (X × X),
        Tendsto (fun i => graphLaw T μ (L (φ i))) atTop (𝓝 ν) →
        (ν : Measure (X × X)).support ⊆ D.relation T k (p k) := by
  obtain ⟨μ,he,hc⟩ := force D T p L hη h
  exact ⟨μ,he.generator,fun k φ ht hk ν hν =>
    Measure.support_subset_of_isClosed (D.relation_closed T k (p k)) (hc k φ ht hk ν hν)⟩

end Katznelson.Paper
end
end

/-! ## Katznelson.PrintedQueue -/

/-! Making precisely m record-bearing ranks for each length-m word, leaving all other positions unused. -/
section
noncomputable section
namespace Katznelson.Examples
open Finset


open Routing
variable {S : Set Profile}

/-- Stage m+1, word j. Two initial unused batches ensure the first
physical high rank is strictly larger than the number of roles. -/
def slot (S : Set Profile) (m : ℕ) (j : Fin (countAt S (m+1))) :=
  initial S m + j.val + 2

theorem fits_slot (hn : S.Nonempty) (m : ℕ) (j : Fin (countAt S (m+1))) :
    m+1 < slot S m j ∧ m+1 < start (slot S m j) := by
  have h : m ≤ initial S m := (advance hn).id_le m
  have ht := reach (slot S m j)
  unfold slot at *
  omega

def OrderedSlots (P : Plan S) : Prop :=
  ∀ m (j : Fin (countAt S (m+1))), P.p (slot S m j) = extend (enumerate S (m+1) j).val

theorem ordered_slots (hn : S.Nonempty) (hz : ZeroFill S) :
    ∃ P : Plan S, OrderedSlots P := by
  obtain ⟨P,hP⟩ := printed hn hz
  refine ⟨⟨fun n => P.p (n-2),fun n => P.inside _,?_⟩,?_⟩
  · intro m z h
    obtain ⟨n,hn',hv⟩ := P.visits m z h
    exact ⟨n+2,by omega,by simpa using hv⟩
  · intro m j
    change P.p (initial S m + j.val + 2 - 2) = _
    rw [Nat.add_sub_cancel,hP]

theorem test_at_slot {P : Plan S} (ho : OrderedSlots P) (m : ℕ)
    (p : Profile) (hp : p ∈ S) :
    ∃ j : Fin (countAt S (m+1)), ∀ i < m+1, P.p (slot S m j) (ask i) = p (ask i) := by
  let w : words S (m+1) := ⟨prefixWord (m+1) p,⟨p,hp,rfl⟩⟩
  let j := (enumerate S (m+1)).symm w
  have hv : enumerate S (m+1) j = w := (enumerate S _).apply_symm_apply _
  refine ⟨j,fun i hi => ?_⟩
  rw [ho,hv,extend,dite_eq_left (show ask i < m+1 by have := ask_le i; omega)]
  rfl

end Katznelson.Examples
end
end

/-! ## Katznelson.PrintedArchive -/

/-! Only the designated high ranks contribute records. Absolute differences are taken over the full sequence of batches. -/
section
noncomputable section
namespace Katznelson.Examples
open Finset


open Routing
variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) (D : ℕ → ℕ)

/-- A role is active exactly when it belongs to the stated prefix length. -/
def active (S : Set Profile) (n i : ℕ) : Prop :=
  ∃ m, ∃ j : Fin (countAt S (m+1)), n = slot S m j ∧ i < m+1

def retained : Archive :=
  ⟨ask,{a | ∃ r : Hop P A, active S r.n r.i ∧ r.record h D = a}⟩

theorem subset_forbidden :
    (retained P h D).forbidden ⊆ (archive P h D).forbidden := by
  rintro d ⟨a,b,⟨⟨r,_,hr⟩,⟨s,_,hs⟩,hd,hk,hb⟩,he⟩
  exact ⟨a,b,⟨⟨r,hr⟩,⟨s,hs⟩,hd,hk,hb⟩,he⟩

theorem retained_available (ho : OrderedSlots P) (p : Profile) (hp : p ∈ S) :
    Available (retained P h D) D η p := by
  intro m hm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨j,hp'⟩ := test_at_slot ho k p hp
  let n := slot S k j
  have hn : k+1 ≤ n := (fits_slot ⟨p,hp⟩ k j).1.le
  refine ⟨{ A := Highs A (k+1) n
            B := Lows P A (k+1) n
            high := fun i => (A (start n+i.val)).C.G
            aux := fun i => side P A n i.val
            label := table P h D
            size := enough P A h hn
            thin := fun i => ratio P A n i.val
            realize := ?_ }⟩
  intro x v i y w e a
  let r : Hop P A := ⟨n,i.val,i.isLt.trans_le hn,x i,y,v i,w,e,a⟩
  refine ⟨r.record h D,⟨r,⟨k,j,rfl,i.isLt⟩,rfl⟩,rfl,hp' _ i.isLt,?_⟩
  rw [one_term]
  exact lag P h D r

end Katznelson.Examples
end
end

/-! ## Katznelson.PrintedSets -/

/-! Using the precise batch lengths in the printed prescriptions and discarding the surplus records. -/
section
noncomputable section
namespace Katznelson.Examples
open Finset


open Routing
variable {S : Set Profile} (P : Plan S)

def exactRecords := retained P schedule ((Refresh.layout assemble).deck.D assemble)
def exactSet := (exactRecords P).forbidden

theorem exact_subset : exactSet P ⊆ distances P := subset_forbidden P _ _

/-- The complete layout supplies a binary obstruction for the larger
distance set. The lower bound is proved anew on the restricted archive. -/
theorem exact_prescription (ho : OrderedSlots P) (hc : IsClosed S) :
    Prescribes (exactSet P) S := by
  obtain ⟨h0,_,Y,⟨hy,hn⟩,he⟩ := Layout.conclude P (Refresh.layout assemble)
    schedule hc (Refresh.moments P schedule)
  have hz : 0 ∉ exactSet P := fun h => h0 (exact_subset P h)
  refine ⟨hz,?_,Y,⟨hy,?_⟩,he⟩
  · intro X τ c m a b ne T hm hbad
    exact force_cardinal (D := exactRecords P) hm hbad hz repeats Routing.total
      (retained_available P schedule ((Refresh.layout assemble).deck.D assemble) ho)
  · rintro ⟨r,hr,hp,hh⟩
    exact hn ⟨r,exact_subset P hr,hp,hh⟩

theorem proper_size {m : ℕ} {j : Fin (countAt S (m+1))} (hn : S.Nonempty) (i : ℕ) :
    active S (slot S m j) i ↔ i < m+1 := by
  refine ⟨?_,fun hi => ⟨m,j,rfl,hi⟩⟩
  rintro ⟨l,k,h,hi⟩
  have he := same_stage hn (i := j) (j := k) (Nat.add_right_cancel (show
    initial S m + j.val + 2 = initial S l + k.val + 2 from h))
  exact he.symm ▸ hi

end Katznelson.Examples
end
end

/-! ## Katznelson.PrintedSteps -/

/-! Corollary 14.1 with the specific closed profile sets, lexicographic order and the declared number of retained roles at each stage. -/
section
noncomputable section
namespace Katznelson.Examples
open Routing Filter Topology Set Function

theorem printed_finite (n : ℕ) :
    ∃ P : Plan (finiteProfiles n), OrderedSlots P ∧ 0 ∉ exactSet P ∧
      TRn n (exactSet P) ∧ ¬ TRn (n+1) (exactSet P) ∧
      ∃ Y : Binary, Y.Avoids (exactSet P) ∧ Nonempty (Fin (n+1) ≃ Y.act.Boundary) := by
  obtain ⟨P,ho⟩ := ordered_slots (Set.range_nonempty _) (finite_fill n)
  obtain ⟨h0,hmin,Y,hy,⟨e⟩⟩ := exact_prescription P ho (Set.finite_range _).isClosed
  let g := (finEq n).trans e.toEquiv
  refine ⟨P,ho,h0,hmin.test (Q := fun A => Nonempty (A ↪ Fin n)) ?_,
    hy.no_test (Q := fun A => Nonempty (A ↪ Fin (n+1))) ⟨g.symm.toEmbedding⟩,Y,hy,⟨g⟩⟩
  rintro A ⟨f⟩ j
  have hcard := Fintype.card_le_of_injective _ (((finEq n).toEmbedding.trans j).trans f).injective
  simp only [Fintype.card_fin] at hcard
  omega

theorem printed_limit :
    ∃ P : Plan limitProfiles, OrderedSlots P ∧ 0 ∉ exactSet P ∧
      TRfin (exactSet P) ∧ ¬ TRcount (exactSet P) ∧
      ∃ Y : Binary, Y.Avoids (exactSet P) ∧ ∃ e : ℕ ≃ Y.act.Boundary,
        Tendsto e atTop (𝓝 (e 0)) := by
  obtain ⟨P,ho⟩ := ordered_slots (Set.range_nonempty _) limit_fill
  obtain ⟨h0,hmin,Y,hy,⟨e⟩⟩ := exact_prescription P ho limit_closed
  let g := limEq.trans e.toEquiv
  have hc : Countable Y.act.Boundary := g.symm.injective.countable
  refine ⟨P,ho,h0,hmin.test (Q := Finite) ?_,hy.no_test (Q := Countable) hc,Y,hy,g,?_⟩
  · intro A ha j
    have : Finite A := ha
    have hf : Finite ℕ := Finite.of_injective _ (limEq.toEmbedding.trans j).injective
    exact _root_.not_finite ℕ
  · exact (e.continuous.tendsto _).comp limEq_tendsto

theorem printed_all :
    ∃ P : Plan Set.univ, OrderedSlots P ∧ 0 ∉ exactSet P ∧
      TRcount (exactSet P) ∧ ¬ TopRec (exactSet P) ∧
      HasContinuumWitnesses (exactSet P) ∧
      ∃ Y : Binary, Y.Avoids (exactSet P) ∧ Nonempty (Profile ≃ₜ Y.act.Boundary) := by
  obtain ⟨P,ho⟩ := ordered_slots Set.univ_nonempty all_fill
  obtain ⟨h0,hmin,Y,hy,⟨e⟩⟩ := exact_prescription P ho isClosed_univ
  refine ⟨P,ho,h0,hmin.test (Q := Countable) ?_,hy.no_top,?_,Y,hy,⟨(Homeomorph.Set.univ Profile).symm.trans e⟩⟩
  · intro A hA j
    have : Countable A := hA
    exact uncountable_profiles ((Equiv.Set.univ Profile).symm.toEmbedding.trans j).injective.countable
  · intro X τ c m a b ne T hm hnr
    obtain ⟨j⟩ := hmin T hm hnr
    obtain ⟨k⟩ := embeds_profiles T.Boundary
    exact Embedding.antisymm ((Equiv.Set.univ Profile).symm.toEmbedding.trans j) k

end Katznelson.Examples
end
end

/-! ## Katznelson.PrintedFour -/

/-! The four-bit worked example uses the very same slots as the three separation proofs. -/
section
noncomputable section
namespace Katznelson.Examples
open Finset


open Routing
variable {S : Set Profile}

/-- The four actual retained positions in the batch for 0100. -/
theorem actual_four (P : Plan S) (ho : OrderedSlots P) (h : spot 2 ∈ S) :
    ∃ j : Fin (countAt S 4), let n := slot S 3 j
      (∀ i, active S n i ↔ i < 4) ∧
      [0,1,2,3].map (P.p n) = [false,true,false,false] ∧
      [0,1,2,3].map (fun i => P.answer (start n+i)) = [false,true,false,false] ∧
      (∀ i < 4, P.atRank (start n+i) = spot 2) ∧
      ∀ k, start n ≤ k → k < start n + 1 → ¬ enabled P n 1 k := by
  let w : words S 4 := ⟨prefixWord 4 (spot 2),⟨_,h,rfl⟩⟩
  obtain ⟨j,hj⟩ := (enumerate S 4).surjective w
  let n := slot S 3 j
  have hn : 4 < n := (fits_slot ⟨_,h⟩ 3 j).1
  have hs : P.p n = spot 2 := by
    unfold n
    rw [ho,hj]
    exact trunc_eq (by decide)
  refine ⟨j,proper_size (m := 3) (j := j) ⟨_,h⟩,?_,?_,?_,?_⟩
  · change [0,1,2,3].map (P.p n) = _
    rw [hs]; rfl
  · change [0,1,2,3].map (fun i => P.answer (start n+i)) = _
    obtain ⟨a,b,c,d,_⟩ := first_eight
    simp only [List.map_cons,List.map_nil,P.bit (show 0 ≤ n by omega),
      P.bit (show 1 ≤ n by omega),P.bit (show 2 ≤ n by omega),
      P.bit (show 3 ≤ n by omega),hs,a,b,c,d]
    rfl
  · exact fun i hi => (P.same (by omega : i ≤ n)).trans hs
  exact fun _ h₁ _ h₂ => (not_lt.mpr h₁) h₂.1

end Katznelson.Examples
end
end

/-! ## Katznelson.SpherePair -/

/-! Unit quaternions give the ordinary Euclidean chord distance on the unit sphere in two complex coordinates. -/
section
noncomputable section
namespace Katznelson.Paper
open Set


open Spin UnitVector
open scoped Quaternion

def coords (q : Spin) := (z q,w q)

theorem coords_metric (p q : Spin) :
    dist p q = Real.sqrt (‖z p - z q‖^2 + ‖w p - w q‖^2) := by
  have he : p.val - q.val = joinQ (z p - z q) (w p - w q) := by
    ext <;> simp [joinQ,z,w]
  rw [Subtype.dist_eq,dist_eq_norm,he,← joinQ_norm,Real.sqrt_sq (norm_nonneg _)]

theorem cyclic_complex {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m) :
    ∃ s : ℕ, m ∣ s ∧ (∃ r : ℕ, 0 < r ∧ s = m^r) ∧
      ((∃ e : ℕ, m = 2^e) → ∃ e : ℕ, s = 2^e) ∧
      ∃ f : CS d → ℂ × ℂ, Continuous f ∧ (∀ x, ‖(f x).1‖^2 + ‖(f x).2‖^2 = 1) ∧
        ∀ x, f (turn (root s) x) = ch 1 (root m) • f x := by
  obtain ⟨s,h,⟨r,hr,he⟩,u,hu,ht⟩ := Sphere.cyclic_sphere hd hm
  refine ⟨s,h,⟨r,hr,he⟩,?_,fun x => coords (u x),
    (z_cont.comp hu).prodMk (w_cont.comp hu),fun x => unit _,?_⟩
  · rintro ⟨t,ht⟩
    exact ⟨t*r,by rw [he,ht,pow_mul]⟩
  intro x
  dsimp only
  rw [ht,coords,coords,z_rot,w_rot]
  rfl


/-- Lemma 5.1, with the Euclidean norm written out and the sup norm
on the product of d circles. -/
theorem rotations_complex {m d : ℕ} (hm : 2 ≤ m) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∃ (E : Set (ZMod Q)) (f : ZMod Q → ℂ × ℂ),
      0 ∉ E ∧ (∀ x, ‖(f x).1‖^2 + ‖(f x).2‖^2 = 1) ∧
      (∀ γ : ZMod Q →+ (Fin d → Torus), ∃ e ∈ E, ‖γ e‖ < η) ∧
      ∀ e ∈ E, ∀ x, Real.sqrt
        (‖(f (x+e)).1 - ch 1 (root m) * (f x).1‖^2 +
          ‖(f (x+e)).2 - ch 1 (root m) * (f x).2‖^2) < δ := by
  obtain ⟨Q,hQ,E,u,h0,hg,h⟩ := FiniteRotation.finite_rotations (d := d) hm hη hδ
  refine ⟨Q,hQ,E,fun x => coords (u x),h0,fun x => unit _,hg,?_⟩
  intro e he x
  have ht := h e he x
  rw [coords_metric,z_rot,w_rot] at ht
  exact ht

end Katznelson.Paper
end
end

/-! ## Katznelson.ComplexPhase -/

/-! Complex rather than quaternion phase estimates, including the inverse multiplier with an arbitrary band order. -/
section
noncomputable section
namespace Katznelson.Paper
open Switches Palette Spin
open scoped Real


variable {B : ℕ} {f g : Line B} {b : Fin B} {m : ℕ} {ε δ : ℝ}

def phase (f : Line B) (b : Fin B) : ℂ := ch 1 (f b).phase

theorem phase_unit (f : Line B) (b : Fin B) : ‖phase f b‖ = 1 :=
  ch_norm _ _

theorem phase_step (h : Push b m ε f g) (hd : ε < δ) :
    ‖phase g b - ch 1 (root m) * phase f b‖ < δ := by
  have he := h.phase.trans_lt hd
  rw [twist_one,← rot_add,spin_dist,ch_add'] at he
  exact he

theorem inverse_step (h : Push b m ε f g) (hd : ε < δ) :
    ‖phase f b - (ch 1 (root m))⁻¹ * phase g b‖ < δ := by
  have hc : ch 1 (root m) ≠ 0 := norm_ne_zero_iff.mp (by rw [ch_norm]; norm_num)
  calc
    _ = ‖ch 1 (root m) * (phase f b - (ch 1 (root m))⁻¹ * phase g b)‖ :=
      by rw [norm_mul,ch_norm,one_mul]
    _ < δ := by
      rw [mul_sub,mul_inv_cancel_left₀ hc,norm_sub_rev]
      exact phase_step h hd

def theta (f : Line B) (b : Fin B) : ℝ := (angle (scores f) b).val

theorem later {j : Fin B} (h : Push b m ε f g) (hd : ε < δ) (hj : b < j)
    (ha : 0 < theta f j ∨ 0 < theta g j) :
    ‖phase g j - phase f j‖ < δ := by
  have hu : scores f b < 3 ∨ scores g b < 3 := by
    by_contra! hc
    have h₁ : theta f j = 0 := congrArg Subtype.val (dark hj hc.1)
    have h₂ : theta g j = 0 := congrArg Subtype.val (dark hj hc.2)
    simp [h₁,h₂] at ha
  have he := (h.late j hj hu).trans_lt hd
  rw [spin_dist] at he
  exact he


theorem angle_change (he : 0 ≤ ε) (hp : max (π/2*ε) ε < δ)
    (h : ∀ j, |scores g j - scores f j| ≤ ε) (j : Fin B) :
    |theta g j - theta f j| < δ := by
  rw [theta,theta,← Real.dist_eq,← Subtype.dist_eq]
  exact (angle_close he h).trans_lt ((le_max_left _ _).trans_lt hp)

theorem crest_two : 2 ≤ crest (scores f) b ↔ ∃ i < b, 2 ≤ scores f i := by
  refine ⟨fun h => ?_,fun ⟨i,hi,he⟩ => he.trans (under hi)⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    ⟨b,Finset.mem_univ _⟩ (fun i => if i < b then scores f i else 0)
  unfold crest at h
  rw [hi] at h
  split at h
  · exact ⟨i,‹_›,h⟩
  norm_num at h

theorem guard_full (h : Push b m ε f g) (hc : crest (scores f) b < 2) :
    theta f b = π/2 ∧ theta g b = π/2 := by
  have he : angle (scores f) b = full :=
    lit fun i hi => (under hi).trans hc.le
  unfold theta
  rw [h.start le_rfl,he]
  exact ⟨rfl,rfl⟩

end Katznelson.Paper
end
end

/-! ## Katznelson.StatusChecks -/

/-! The two guard regimes on a vertical edge, including equality at the cutoff. -/
section
noncomputable section
namespace Katznelson.Paper
open Switches Palette Spin
open scoped Real

variable {I : Type} {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U : ℕ} {δ : ℝ} (C : Kit B w β K U δ)

theorem vertical_guard {i : I} {b : Fin (B i)} {v : C.T} (x : C.X) {y z : C.MasksAt}
    (h : z i = y i + (C.data i).step b v) (hs : ∀ j, j ≠ i → z j = y j) :
    (2 ≤ crest (scores (C.board x y i)) b →
      C.P x z = C.P x y ∧ C.bad x z = false ∧ C.bad x y = false) ∧
    (crest (scores (C.board x y i)) b < 2 →
      theta (C.board x y i) b = π/2 ∧ theta (C.board x z i) b = π/2) ∧
    (C.bad x y = true ∨ C.bad x z = true →
      theta (C.board x y i) b = π/2 ∧ theta (C.board x z i) b = π/2) := by
  have l := C.vertical x h hs
  have hprotect := fun hh => C.protected_step l (crest_two.mp hh)
  refine ⟨hprotect,guard_full l.action,fun hbad => guard_full l.action ?_⟩
  by_contra! hm
  obtain ⟨_,hz,hy⟩ := hprotect hm
  simp [hz,hy] at hbad


theorem vertical_values {i : I} {b : Fin (B i)} {v : C.T} (x : C.X) {y z : C.MasksAt}
    (h : z i = y i + (C.data i).step b v) (hs : ∀ j, j ≠ i → z j = y j) :
    let f := C.board x y i
    let g := C.board x z i
    let c := ch 1 (root (w i b))
    (∀ j, j ≠ i → C.board x z j = C.board x y j) ∧
    (∀ j, j ≠ b → scores g j = scores f j) ∧
    |scores g b - scores f b| < δ ∧
    (∀ j, |theta g j - theta f j| < δ) ∧
    (∀ j ≤ b, theta g j = theta f j) ∧
    (∀ j < b, phase g j = phase f j) ∧
    ‖phase g b - c * phase f b‖ < δ ∧
    ‖phase f b - c⁻¹ * phase g b‖ < δ ∧
    ∀ j > b, 0 < theta f j ∨ 0 < theta g j → ‖phase g j - phase f j‖ < δ := by
  have l := C.vertical x h hs
  have hp := l.action
  have hd : C.η < δ := (le_max_right _ _).trans_lt C.precision
  exact ⟨l.still,fun j hj => (hp.same j hj).1,(hp.score b).trans_lt hd,
    angle_change (C.pos.le.trans C.le) C.precision hp.score,
    fun _ hj => congrArg Subtype.val (hp.start hj),fun j hj => congrArg (ch 1) (hp.early j hj),
    phase_step hp hd,inverse_step hp hd,fun _ hj => later hp hd hj⟩

end Katznelson.Paper
end
end

/-! ## Katznelson.HorizontalValues -/

/-! Horizontal motion and the antipodal chord estimate in either orientation. -/
section
noncomputable section
namespace Katznelson.Paper
open Switches Palette Spin
open scoped Real

variable {I : Type} {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U : ℕ} {δ : ℝ} (C : Kit B w β K U δ)

/-- The three horizontal inequalities involve the actual real statuses,
unit complex values and real angles. The bounds are symmetric. -/
theorem horizontal_values {x x' : C.X} (h : C.G x x' ∨ C.G x' x)
    (y : C.MasksAt) (i : I) (b : Fin (B i)) :
    let f := C.board x y i
    let g := C.board x' y i
    |scores g b - scores f b| < δ ∧ ‖phase g b - phase f b‖ < δ ∧
      |theta g b - theta f b| < δ := by
  have hp : C.η < δ := (le_max_right _ _).trans_lt C.precision
  have forward {a c : C.X} (he : C.G a c) :
      |scores (C.board c y i) b - scores (C.board a y i) b| < δ ∧
      ‖phase (C.board c y i) b - phase (C.board a y i) b‖ < δ ∧
      |theta (C.board c y i) b - theta (C.board a y i) b| < δ := by
    have hv := C.side he y i
    refine ⟨(hv.score b).trans_lt (C.le.trans_lt hp),?_,
      angle_change (C.pos.le.trans C.le) C.precision
        (fun j => (hv.score j).trans C.le) b⟩
    have hv' := (hv.phase b).trans_lt hp
    rw [spin_dist] at hv'
    exact hv'
  rcases h with h | h
  · exact forward h
  dsimp only
  rw [abs_sub_comm,norm_sub_rev,abs_sub_comm (theta _ _)]
  exact forward h

theorem antipode {x x' : C.X} (h : C.G x x' ∨ C.G x' x) (y : C.MasksAt)
    (hl : C.bad x y ≠ true ∨ C.bad x' y ≠ true) :
    ‖(C.P x' y).val + (C.P x y).val‖ < δ := by
  have ht := h.elim (fun hc => C.high hc y hl) (fun hc => C.high_rev hc y hl)
  have hn (p : Spin) : (-p).val = -p.val := rfl
  rw [Subtype.dist_eq,dist_eq_norm,hn,sub_neg_eq_add] at ht
  exact ht

end Katznelson.Paper
end
end

/-! ## Katznelson.RankResult -/

/-! Avoiding a prescribed finite set of primes, and expressing all three probabilities as exact fractions. -/
section
noncomputable section
namespace Katznelson.Paper
open Switches Palette Spin
open scoped Real


open Finset

open Classical in
def fraction {X : Type} [Fintype X] (P : X → Prop) : ℝ :=
  ((univ.filter P).card : ℝ) / Fintype.card X

theorem fraction_lt {X : Type} [Fintype X] [Nonempty X] {P : X → Prop} {ξ : ℝ}
    (h : Less ξ P) : fraction P < ξ := by
  classical
  unfold fraction
  rw [div_lt_iff₀ (by positivity)]
  exact h _ (fun _ ht => (mem_filter.mp ht).2)

variable {I : Type} [Fintype I] {B : I → ℕ} {w : ∀ i, Fin (B i) → ℕ}
    {β : I → ℝ} {K U : ℕ} {δ : ℝ}

theorem mask_coprime (C : Kit B w β K U δ) (i : I) :
    (Nat.card C.X).Coprime (Nat.card (C.Y i)) := by
  have h := C.relative
  rw [Kit.MasksAt,Nat.card_pi] at h
  exact Nat.coprime_prod_right_iff.mp h i (mem_univ _)

theorem avoids_primes (C : Kit B w β K U δ) (p : ℕ) (hp : p.Prime) (hle : p ≤ U) :
    ¬ p ∣ Nat.card C.X ∧ ∀ i, ¬ p ∣ Nat.card (C.Y i) := by
  have h := (C.fresh p hp.pos hle).symm
  rw [Nat.card_prod,Nat.card_pi,Nat.coprime_mul_iff_right,Nat.coprime_prod_right_iff] at h
  exact ⟨hp.coprime_iff_not_dvd.mp h.1,fun i => hp.coprime_iff_not_dvd.mp (h.2 i (mem_univ _))⟩

/-- Lemma C.1: all choices at a rank are simultaneous. In particular the
two conditional bounds apply to *the same* channels as the graph. -/
theorem local_rank [Nonempty I] [DecidableEq I]
    (B : I → ℕ) (w : ∀ i, Fin (B i) → ℕ) (β : I → ℝ) (K : ℕ) {δ ξ : ℝ}
    (hb : ∀ i, 0 < B i) (hβ : ∀ i, 0 < β i)
    (hK : 2 ≤ K) (hd : 0 < δ) (hx : 0 < ξ) (F : Finset ℕ) :
    ∃ U, ∃ C : Kit B w β K U δ,
      (∀ p ∈ F, Nat.Prime p → ¬ p ∣ Nat.card C.X ∧ ∀ i, ¬ p ∣ Nat.card (C.Y i)) ∧
      (∀ i, (Nat.card C.X).Coprime (Nat.card (C.Y i))) ∧
      (∀ x, fraction (C.rare x) < ξ) ∧ (∀ y, fraction (fun x => C.rare x y) < ξ) ∧
      fraction (fun v : C.X × C.MasksAt => C.bad v.1 v.2 = true) < ξ := by
  obtain ⟨U,hu,C,h₁,h₂,h₃⟩ := Switches.simultaneous B w β K (F.sup id) hb hβ hK hd hx
  exact ⟨U,C,fun p hp h => avoids_primes C p h ((le_sup (f := id) hp).trans hu),
    mask_coprime C,fun x => fraction_lt (h₁ x),fun y => fraction_lt (h₂ y),fraction_lt h₃⟩

end Katznelson.Paper
end
end

/-! ## Katznelson.CommonMaximum -/

/-! The maximum over a nonempty collection of ranks; no extra coordinate and no dependence on its cardinality. -/
section
noncomputable section
namespace Katznelson.Channels
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {G U : I → Type}
   [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)] [∀ i, Fintype (U i)] {B : ℕ}

theorem common_max [Nonempty I] [∀ i, Nonempty (U i)]
    {s : ∀ i, Fin B → U i → G i} {β : I → ℝ}
    (h : ∀ i, Fair (s i) (β i)) (hp : ∀ i, 0 < β i) (hn : 0 < B) :
    let b := univ.sup' univ_nonempty β
    (∀ f : (∀ i, G i) → ℂ, f ≠ 0 → ∀ a : ℂ, (∀ x,
      mean (fun j => f (x + mixed (simultaneous s) j)) = a * f x) →
      ∃ r : ℝ, r ∈ Set.Icc 0 1 ∧ ‖a-r‖ ≤ 1/(B:ℝ)+b) ∧
    (∀ A : Finset (∀ i, G i), (∀ x ∈ A, ∀ y ∈ A, ¬edges (mixed (simultaneous s)) x y) →
      (A.card:ℝ) ≤ Fintype.card (∀ i, G i) * ((1/(B:ℝ)+b)/(1+(1/(B:ℝ)+b)))) := by
  let b := univ.sup' univ_nonempty β
  have hb : ∀ i, β i ≤ b := fun i => le_sup' β (mem_univ i)
  obtain ⟨i⟩ := ‹Nonempty I›
  exact product_result h hb ((hp i).le.trans (hb i)) hn

end Katznelson.Channels
end
end

/-! ## Katznelson.SignedTags -/

/-! Lemma 10.1 for records and differences with the actual truncated carry tags used in Lemma 11.1. -/
section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal


open Carry
variable {S : Set Profile} {P : Plan S} {A : Fleet}
  (F : Layout A) (h : Ready A) {n : ℕ}

/-- Equality of the actual truncated tags rules out every carry on
this tape. Unintended positions are part of the list. -/
theorem direct_on (u : Lineup P A) (a d : ℤ)
    (hk : Keys ((u.tape F.deck n).filterMap Place.key))
    (he : displacement (u.tape F.deck n) = d)
    (ht : (F.canvas P h n).carry (a+d) = (F.canvas P h n).carry a) :
    Direct (u.tape F.deck n) a := by
  apply carry_test _ hk
  rw [he,u.labels,u.labels]
  exact ht

theorem signed_record (r : Hop P A) (b : Bool) (hr : r.l < n) (a : ℤ)
    (ht : (F.canvas P h n).carry (a+Hop.signed b (r.record h (F.deck.D A)).d) =
      (F.canvas P h n).carry a) :
    Direct ((r.line h b).tape F.deck n) a :=
  direct_on F h _ _ _ (.inl ⟨r.a,List.perm_iff_count.mpr (r.tally h b F.deck hr)⟩)
    (r.integral h b F.deck hr) ht

theorem separated_records (r s : Hop P A) (e : r.l < s.i) (ha : r.a ≠ s.a)
    (hs : s.l < n) (a : ℤ)
    (ht : (F.canvas P h n).carry (a+((r.record h (F.deck.D A)).d -
      (s.record h (F.deck.D A)).d)) = (F.canvas P h n).carry a) :
    Direct ((r.both h s).tape F.deck n) a :=
  direct_on F h _ _ _ (r.ordered h s e ha F.deck hs)
    (r.difference h s e F.deck hs) ht


/-- The two endpoints are oriented by the signed displacement before
applying Direct. If this displacement is negative, the proof starts at
the larger endpoint. This covers the absolute value used in R. -/
theorem absolute_records (r s : Hop P A) (e : r.l < s.i) (ha : r.a ≠ s.a)
    (hs : s.l < n) (a : ℤ) :
    let d := (r.record h (F.deck.D A)).d - (s.record h (F.deck.D A)).d
    let b := a + (d.natAbs : ℤ)
    (F.canvas P h n).carry b = (F.canvas P h n).carry a →
      (b = a + d ∧ Direct ((r.both h s).tape F.deck n) a) ∨
      (a = b + d ∧ Direct ((r.both h s).tape F.deck n) b) := by
  intro d b ht
  rcases le_total 0 d with hd|hd
  · have hb : b = a + d := by unfold b; rw [Int.natCast_natAbs,abs_of_nonneg hd]
    exact .inl ⟨hb,separated_records F h r s e ha hs a (by rw [hb] at ht; exact ht)⟩
  have hb : a = b + d := by
    unfold b
    rw [Int.natCast_natAbs,abs_of_nonpos hd]
    ring
  refine .inr ⟨hb,separated_records F h r s e ha hs b ?_⟩
  change (F.canvas P h n).carry (b+d) = _
  rw [← hb,ht]

end Katznelson.Routing
end
end

/-! ## Katznelson.TestLevels -/

/-! Monotonicity of the tests and the finite intersection identity. No common bound on the number of measures across systems is required. -/
section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


variable {R : Set ℕ} {m n : ℕ}

theorem weaker_level (h : TRn n R) (hmn : m ≤ n) : TRn m R := by
  intro X τ c e a b ne T hm hq
  obtain ⟨i⟩ := hq
  exact h T hm ⟨i.trans ⟨Fin.castLE hmn,Fin.castLE_injective hmn⟩⟩

theorem finite_intersection : TRfin R ↔ ∀ n : ℕ, 1 ≤ n → TRn n R := by
  constructor
  · intro h n _ X τ c e a b ne T hm hq
    obtain ⟨i⟩ := hq
    exact h T hm (Finite.of_injective _ i.injective)
  · intro h X τ c e a b ne T hm hq
    let _ : Finite T.Boundary := hq
    let _ := Fintype.ofFinite T.Boundary
    have ht : TRn (Fintype.card T.Boundary) R := weaker_level (h (Fintype.card T.Boundary + 1) (by omega))
      (Nat.le_succ (Fintype.card T.Boundary))
    exact ht T hm ⟨(Fintype.equivFin T.Boundary).toEmbedding⟩

theorem count_then_fin (h : TRcount R) : TRfin R := by
  intro X τ c e a b ne T hm hq
  have : Finite T.Boundary := hq
  exact h T hm (inferInstanceAs (Countable T.Boundary))

theorem top_then_count (h : TopRec R) : TRcount R := by
  intro X τ c e a b ne T hm _
  exact h T hm

theorem strict_test_failure {Y : Binary} (hs : Y.Strict) (ha : Y.Avoids R) :
    ¬ TRn 1 R := by
  obtain ⟨_,_,hu⟩ := hs
  apply ha.no_test (Q := fun A => Nonempty (A ↪ Fin 1))
  exact ⟨⟨fun _ => 0,fun μ ν _ => Subtype.ext
    ((hu μ.val μ.property.1).trans (hu ν.val ν.property.1).symm)⟩⟩

end Katznelson.Paper
end
end

/-! ## Katznelson.OrbitGroup -/

/-! Translations on the compact closure of a cyclic subgroup. -/
section
noncomputable section
namespace Katznelson.Rotations
open Set TopologicalSpace Filter Topology MeasureTheory
open scoped BoundedContinuousFunction


variable {G : Type} [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]

def byStep (a : G) : System G where
  run n x := n • a + x
  zero x := by rw [zero_smul,zero_add]
  add n m x := by rw [add_smul,add_assoc]
  cont _ := continuous_const.add continuous_id

theorem dense_minimal {a : G} (hd : DenseRange (fun n : ℤ => n • a)) :
    (byStep a).Minimal := by
  intro x U ho hn
  obtain ⟨y,hy⟩ := hn
  have he : (((fun v : G => v+x) ⁻¹' U)).Nonempty :=
    ⟨y-x,by simpa only [mem_preimage,sub_add_cancel]⟩
  obtain ⟨_,hv,n,rfl⟩ := dense_iff_inter_open.mp hd _
    (ho.preimage (continuous_id.add continuous_const)) he
  exact ⟨n,hv⟩

abbrev carrier (a : G) := (AddSubgroup.zmultiples a).topologicalClosure

def generator (a : G) : carrier a :=
  ⟨a,AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples a)⟩


theorem generates (a : G) : DenseRange (fun n : ℤ => n • generator a) := by
  intro x
  apply closure_subtype.mpr
  refine closure_mono (s := (AddSubgroup.zmultiples a : Set G)) ?_ x.property
  intro y hy
  obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
  exact ⟨k • generator a,⟨k,rfl⟩,AddSubgroup.coe_zsmul _ _ _⟩

theorem compact [CompactSpace G] (a : G) : CompactSpace (carrier a) :=
  isCompact_iff_compactSpace.mp (AddSubgroup.zmultiples a).isClosed_topologicalClosure.isCompact

variable [MeasurableSpace G] [BorelSpace G] [MetrizableSpace G]

theorem shift_integral (μ : ProbabilityMeasure G) (f : G →ᵇ ℝ) :
    Continuous (fun g : G => ∫ x, f (g+x) ∂(μ : Measure G)) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
    (Eventually.of_forall fun v => (f.continuous.comp
      (continuous_const.add continuous_id : Continuous (fun y : G => v+y))).aestronglyMeasurable)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => f.norm_coe_le_norm _)
    (integrable_const _) (ae_of_all _ fun y => (f.continuous.comp
      (continuous_id.add continuous_const : Continuous (fun u : G => u+y))).tendsto g)

theorem invariant {a : G} (hd : DenseRange (fun n : ℤ => n • a))
    (μ : ProbabilityMeasure G) (hi : (byStep a).InvariantLaw μ) :
    (μ : Measure G).IsAddLeftInvariant := by
  constructor
  intro g
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (show Continuous (fun x : G => g+x) from continuous_const.add continuous_id).measurable.aemeasurable
    f.continuous.aestronglyMeasurable]
  refine hd.induction_on (p := fun u => (∫ x, f (u+x) ∂(μ : Measure G)) =
    ∫ x, f x ∂(μ : Measure G)) g (isClosed_eq (shift_integral μ f) continuous_const) ?_
  intro n
  have h := integral_map (hi n).measurable.aemeasurable
    (μ := (μ : Measure G)) (f := f) f.continuous.aestronglyMeasurable
  rw [(hi n).map_eq] at h
  exact h.symm


variable [CompactSpace G]

def whole (G : Type) [TopologicalSpace G] [CompactSpace G] [Nonempty G] :
    PositiveCompacts G := ⟨⟨univ,isCompact_univ⟩,by simp⟩

theorem haar_eq {a : G} (hd : DenseRange (fun n : ℤ => n • a))
    (μ : ProbabilityMeasure G) (hi : (byStep a).InvariantLaw μ) :
    (μ : Measure G) = Measure.addHaarMeasure (whole G) := by
  have : (μ : Measure G).IsAddLeftInvariant := invariant hd μ hi
  let ν := Measure.addHaarMeasure (whole G)
  have : IsProbabilityMeasure ν := ⟨Measure.addHaarMeasure_self (K₀ := whole G)⟩
  have he := Measure.isAddLeftInvariant_eq_smul (μ : Measure G) ν
  have h₁ := congrArg (fun ρ : Measure G => ρ univ) he
  simp [Measure.smul_apply] at h₁
  exact he.trans (by rw [h₁.symm,one_smul])


theorem one_boundary {a : G} (hd : DenseRange (fun n : ℤ => n • a)) :
    Nonempty ((byStep a).Boundary ↪ Fin 1) := by
  refine ⟨⟨fun _ => 0,fun μ ν _ => ?_⟩⟩
  exact Subtype.ext (ProbabilityMeasure.toMeasure_injective
    ((haar_eq hd μ.val μ.property.1).trans (haar_eq hd ν.val ν.property.1).symm))

end Katznelson.Rotations
end
end

/-! ## Katznelson.RotationTest -/

/-! Bohr recurrence is exactly recurrence for finite-dimensional torus rotations restricted to the orbit closure, hence is implied by the one-measure test. -/
section
noncomputable section
namespace Katznelson.Rotations
open Set TopologicalSpace Filter Topology MeasureTheory
open scoped BoundedContinuousFunction


variable {R : Set ℕ} {d : ℕ}

def Test (R : Set ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ a : Fin d → Torus, (byStep (generator a)).Recurrent R

theorem tr_one (h : TRn 1 R) : Test R := by
  intro k _ a
  let _ : CompactSpace (carrier a) := compact a
  exact h (byStep (generator a)) (dense_minimal (generates a)) (one_boundary (generates a))

theorem proj_step (a : Fin d → Torus) (n : ℕ) (x : carrier a) :
    ((byStep (generator a)) n x).val = n • a + x.val := by
  change (((n : ℤ) • generator a + x : carrier a)).val = _
  rw [AddSubgroup.coe_add,AddSubgroup.coe_zsmul, natCast_zsmul]
  rfl

theorem from_test (h : Test R) : Bohr R := by
  intro k hk ε he a
  let U := {x : carrier a | ‖x.val‖ < ε/2}
  have hU : IsOpen U := isOpen_lt continuous_subtype_val.norm continuous_const
  have hn : U.Nonempty := ⟨0,by change ‖(0 : Fin k → Torus)‖ < ε/2; rw [norm_zero]; positivity⟩
  obtain ⟨n,hn',hp,x,hx,hx'⟩ := h k hk a U hU hn
  refine ⟨n,hn',hp,fun i => ?_⟩
  change ‖x.val‖ < ε/2 at hx
  change ‖((byStep (generator a)) n x).val‖ < ε/2 at hx'
  rw [proj_step] at hx'
  have hq := norm_sub_le (n • a + x.val) x.val
  rw [add_sub_cancel_right] at hq
  exact (norm_le_pi_norm (n • a) i).trans_lt (hq.trans_lt (by linarith))

theorem to_test (h : Bohr R) : Test R := by
  intro k hk a U hu hn
  obtain ⟨x,hx⟩ := hn
  obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp hu x hx
  obtain ⟨n,hn,hp,hits⟩ := h k hk ε hε a
  refine ⟨n,hn,hp,x,hx,hs ?_⟩
  rw [Metric.mem_ball,Subtype.dist_eq,proj_step,dist_eq_norm,add_sub_cancel_right]
  exact (pi_norm_lt_iff hε).mpr hits

theorem bohr_iff : Bohr R ↔ Test R := ⟨to_test,from_test⟩

end Katznelson.Rotations
end
end

/-! ## Katznelson.Hierarchy -/

/-! The full chain in the introduction. -/
section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


/-- All proper inclusions and the intersection in (1.1).
Here each class is a subset of the power set of the natural numbers. -/
theorem hierarchy :
    {R | TRn 1 R} ⊂ {R | Bohr R} ∧
    (∀ n : ℕ, 1 ≤ n → {R | TRn (n+1) R} ⊂ {R | TRn n R}) ∧
    (⋂ n : ℕ, ⋂ _ : 1 ≤ n, {R | TRn n R}) = {R | TRfin R} ∧
    {R | TRcount R} ⊂ {R | TRfin R} ∧
    {R | TopRec R} ⊂ {R | TRcount R} := by
  refine ⟨⟨fun _ h => Rotations.from_test (Rotations.tr_one h),?_⟩,
    fun n _ => ⟨fun _ h => weaker_level h (Nat.le_succ _),?_⟩,?_,
    ⟨fun _ h => count_then_fin h,?_⟩,⟨fun _ h => top_then_count h,?_⟩⟩
  · intro hs
    obtain ⟨R,Y,_,_,hb,hu,_,ha⟩ := theoremA
    exact strict_test_failure hu ha (hs hb)
  · intro hs
    obtain ⟨R,_,hm,hn,_⟩ := finite_step n
    exact hn (hs hm)
  · ext R
    simp only [mem_iInter,mem_ofPred_eq]
    exact finite_intersection.symm
  · intro hs
    obtain ⟨R,_,hm,hn,_⟩ := countable_step
    exact hn (hs hm)
  · intro hs
    obtain ⟨R,_,hm,hn,_⟩ := cantor_step
    exact hn (hs hm)

end Katznelson.Paper
end
end

/-! ## Katznelson.SyndeticBlocks -/

/-! Syndeticity implies a fixed lower bound for the best translate of every interval. -/
section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


open Finset

theorem positive_syndetic {A : Set ℤ} (h : Syndetic A) : Positive A := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨j,hj,_⟩ := hF 0
  have hn : F.Nonempty := ⟨j,hj⟩
  have hp := hn.card_pos
  refine ⟨1/(F.card : ℝ),by positivity,fun N => ⟨N,le_rfl,?_⟩⟩
  have sub : range (N+1) ⊆ F.biUnion (fun a => offsets A a N) := by
    intro i hi
    obtain ⟨v,hv,h⟩ := hF i
    exact mem_biUnion.mpr ⟨v,hv,mem_offsets.mpr ⟨mem_range.mp hi,by rw [add_comm]; exact h⟩⟩
  obtain ⟨a,_,ha⟩ := exists_max_image F (fun t => (offsets A t N).card) hn
  have hc : N+1 ≤ F.card * (offsets A a N).card := calc
    _ = (range (N+1)).card := (card_range _).symm
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ t ∈ F, (offsets A t N).card := card_biUnion_le
    _ ≤ ∑ _t ∈ F, (offsets A a N).card := sum_le_sum ha
    _ = _ := by simp
  refine ⟨a,?_⟩
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  exact_mod_cast hc


theorem keep_pair {A D : Set ℤ} (ha : Positive A) (hd : ¬ Positive D) (t : ℤ) :
    ∃ b ∈ A, b ∉ D ∧ b+t ∉ D := by
  by_contra he
  apply hd
  obtain ⟨δ,hδ,h⟩ := ha
  refine ⟨δ/2,by positivity,fun N => ?_⟩
  obtain ⟨m,hm,a,hu⟩ := h N
  have sub : offsets A a m ⊆ offsets D a m ∪ offsets D (a+t) m := by
    intro i hi
    obtain ⟨hl,hx⟩ := mem_offsets.mp hi
    by_cases hw : a+i ∈ D
    · exact mem_union.mpr (.inl (mem_offsets.mpr ⟨hl,hw⟩))
    have hy : a+i+t ∈ D := by_contra (fun h₀ => he ⟨_,hx,hw,h₀⟩)
    rw [add_right_comm] at hy
    exact mem_union.mpr (.inr (mem_offsets.mpr ⟨hl,hy⟩))
  have hcard := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have hv : ((offsets A a m).card : ℝ) ≤
      ((offsets D a m).card : ℝ) + (offsets D (a+t) m).card := by exact_mod_cast hcard
  refine ⟨m,hm,?_⟩
  rcases le_total ((offsets D a m).card : ℝ) ((offsets D (a+t) m).card : ℝ) with hc|hc
  · exact ⟨a+t,by linarith⟩
  exact ⟨a,by linarith⟩

end Katznelson.Paper
end
end

/-! ## Katznelson.SecondDifference -/

/-! Section 3: removing the exceptional set by passing to the second difference. -/
section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


open Rotations

theorem along_open {X : Type} [TopologicalSpace X] [CompactSpace X]
    (T : System X) (h : T.Minimal) {V : Set X} (ho : IsOpen V) (hn : V.Nonempty) (x : X) :
    Syndetic {n : ℤ | T n x ∈ V} := by
  obtain ⟨F,hF⟩ := System.finite_cover h ho hn
  refine ⟨F,fun t => ?_⟩
  obtain ⟨j,hj,hv⟩ := hF (T t x)
  exact ⟨j,hj,show T (t+j) x ∈ V by rw [add_comm,T.add]; exact hv⟩

theorem syndetic_box (B : Box) : Syndetic B.region := by
  let U := {x : carrier B.α | ‖x.val‖ < B.ε}
  have ho : IsOpen U := isOpen_lt continuous_subtype_val.norm continuous_const
  have hn : U.Nonempty :=
    ⟨0,by change ‖(0 : Fin B.d → Torus)‖ < B.ε; rw [norm_zero]; exact B.rad⟩
  have hc : CompactSpace (carrier B.α) := Rotations.compact _
  have he : B.region = {n : ℤ | byStep (generator B.α) n 0 ∈ U} := by
    ext n
    change (∀ i, ‖n • B.α i‖ < B.ε) ↔ ‖(n • generator B.α + 0).val‖ < B.ε
    rw [add_zero,AddSubgroup.coe_zsmul,pi_norm_lt_iff B.rad]
    rfl
  rw [he]
  exact along_open _ (dense_minimal (generates _)) ho hn _

theorem second_difference {A : Set ℤ} (h : Positive A) :
    ∃ B : Box, B.region ⊆ Diff (Diff A) := by
  obtain ⟨B,hb⟩ := folner h
  let C : Box := {B with ε := B.ε/2,rad := half_pos B.rad}
  have sub : C.region ⊆ B.region := fun _ h i =>
    lt_trans (h i) (half_lt_self B.rad)
  refine ⟨C,fun t ht => ?_⟩
  obtain ⟨b,hc,hx,hy⟩ := keep_pair (positive_syndetic (syndetic_box C)) hb t
  have hz : b+t ∈ B.region := by
    intro i
    rw [add_smul]
    exact (norm_add_le _ _).trans_lt
      ((add_lt_add (hc i) (ht i)).trans_eq (add_halves B.ε))
  exact ⟨b,by_contra fun h₀ => hx ⟨sub hc,h₀⟩,by_contra fun h₀ => hy ⟨hz,h₀⟩⟩

end Katznelson.Paper
end
end

/-! ## Katznelson.Equicontinuity -/

/-! Equicontinuity and differences of return times. The acting maps need not be isometries. -/
section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


variable {X : Type} [MetricSpace X] {T : System X}

theorem shrink_returns (he : Equicontinuous T.run) (x : X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ Diff {j : ℤ | dist (T j x) x < δ} ⊆
      {j : ℤ | dist (T j x) x < ε} := by
  obtain ⟨δ,hd,h⟩ := Metric.equicontinuousAt_iff.mp (he x) (ε/2) (half_pos hε)
  refine ⟨δ,hd,?_⟩
  rintro n ⟨a,ha,hb⟩
  have h₁ := h (T a x) ha (-a)
  have h₂ := h (T (a+n) x) hb (-a)
  rw [System.cancel] at h₁
  rw [← T.add,neg_add_cancel_left,dist_comm] at h₂
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add h₂ h₁).trans_eq (add_halves ε))


theorem neighborhoods [CompactSpace X] (hm : T.Minimal) (he : Equicontinuous T.run)
    (x : X) {U : Set X} (ho : IsOpen U) (hx : x ∈ U) :
    ∃ B : Box, B.region ⊆ {j : ℤ | T j x ∈ U} := by
  obtain ⟨ε,hε,h⟩ := Metric.isOpen_iff.mp ho x hx
  obtain ⟨δ,hd,hs⟩ := shrink_returns he x hε
  obtain ⟨η,he',hw⟩ := shrink_returns he x hd
  have ha := along_open T hm (V := Metric.ball x η) Metric.isOpen_ball (Metric.nonempty_ball.mpr he') x
  obtain ⟨B,hb⟩ := second_difference (positive_syndetic ha)
  refine ⟨B,fun j hj => ?_⟩
  obtain ⟨a,h₁,h₂⟩ := hb hj
  exact h (hs ⟨a,hw h₁,hw h₂⟩)

def equiTest (R : Set ℕ) : Prop :=
  ∀ {Z : Type} [MetricSpace Z] [CompactSpace Z] [Nonempty Z] (S : System Z),
    S.Minimal → Equicontinuous S.run → S.Recurrent R

/-- Section 2.1. The direction from Bohr recurrence uses the second
difference inclusion of Section 3, avoiding structural duality. -/
theorem equicontinuous_iff (R : Set ℕ) : Bohr R ↔ equiTest R := by
  constructor
  · intro h Z _ _ _ S hm he U ho hn
    obtain ⟨x,hx⟩ := hn
    obtain ⟨B,hB⟩ := neighborhoods hm he x ho hx
    obtain ⟨n,hn,hp,hits⟩ := h B.d B.pos B.ε B.rad B.α
    exact ⟨n,hn,hp,x,hx,hB (by intro j; simpa using hits j)⟩
  intro h
  apply Rotations.from_test
  intro d _ a
  have hc : CompactSpace (Rotations.carrier a) := Rotations.compact a
  apply h _ (Rotations.dense_minimal (Rotations.generates a))
  apply UniformEquicontinuous.equicontinuous
  refine Metric.uniformEquicontinuous_iff.mpr fun ε he => ⟨ε,he,?_⟩
  intro x y hxy n
  change dist (n • Rotations.generator a + x) (n • Rotations.generator a + y) < ε
  rw [dist_add_left]
  exact hxy

end Katznelson.Paper
end
end

/-! ## Katznelson.CoverTest -/

/-! The cover implications and their fixed-q converse in Sections 1 and 2. -/
section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


variable {R : Set ℕ} {q : ℕ}

/-- The cover uses q different sets, with no demand that each member
be nonempty. The union is the nonempty space. -/
def coverFails (R : Set ℕ) (q : ℕ) : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MetrizableSpace X)
    (_ : Nonempty X) (T : System X), T.Minimal ∧ ∃ U : Fin q → Set X,
    (∀ j, IsOpen (U j)) ∧ (∀ x, ∃ j, x ∈ U j) ∧ (∀ j, ¬ T.Returns R (U j))

theorem fixed_colors : Colorable R q ↔ coverFails R q := by
  constructor
  · intro h
    obtain ⟨Y,hn,hc,hi,hmin,h⟩ := h.witness
    exact ⟨Y,inferInstance,isCompact_iff_compactSpace.mp hc.isCompact,
      inferInstance,hn.to_subtype,(System.shift (Fin q)).Restricted Y hi,hmin,h⟩
  rintro ⟨X,τ,c,m,e,T,_,U,_,hc,hb⟩
  by_contra he
  obtain ⟨i,hi⟩ := System.cover_return (T := T) he U hc
  exact hb i hi

/-- The two cover consequences of Proposition 1.1, even for sets
that have not been assumed open. -/
theorem three_cover {X : Type} [TopologicalSpace X] [Nonempty X] (T : System X)
    (h : Bohr R) (hq : q ≤ 3) :
    (∀ U : Fin q → Set X, (∀ x, ∃ i, x ∈ U i) → ∃ i, T.Returns R (U i)) ∧
    (∀ V : Set X, T.Cover q V → T.Returns R V) :=
  ⟨fun _ hc => System.cover_return (h.no_three hq) _ hc,
    fun _ hc => System.cover_translate_return (h.no_three hq) hc⟩

theorem top_bohr (h : TopRec R) : Bohr R :=
  Rotations.from_test (Rotations.tr_one
    (finite_intersection.mp (count_then_fin (top_then_count h)) 1 le_rfl))

end Katznelson.Paper
end
end

/-! ## Katznelson.Complements -/

/-! Complement formulation of the two questions following Proposition 2.1. -/
section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


def outside (D : Set ℤ) := {n : ℕ | 0 < n ∧ (n : ℤ) ∉ D}

theorem complement_test (D : Set ℤ) (hz : 0 ∈ D) (hs : ∀ t ∈ D, -t ∈ D) :
    Bohr (outside D) ↔ ¬ ∃ B : Box, B.region ⊆ D := by
  constructor
  · rintro h ⟨B,hsu⟩
    obtain ⟨n,hn,_,hp⟩ := h B.d B.pos B.ε B.rad B.α
    exact hn.2 (hsu (by intro j; simpa using hp j))
  intro h d hd ε he α
  let B : Box := ⟨d,hd,α,ε,he⟩
  obtain ⟨t,ht,hn⟩ := not_subset.mp (show ¬ B.region ⊆ D from fun hh => h ⟨B,hh⟩)
  have ne : t ≠ 0 := by rintro rfl; contradiction
  rcases lt_or_gt_of_ne ne with hneg|hpos
  · have e : ((-t).toNat : ℤ) = -t := Int.toNat_of_nonneg (by omega)
    have hp : 0 < (-t).toNat := by omega
    refine ⟨(-t).toNat,⟨hp,?_⟩,hp,fun i => ?_⟩
    · intro hi
      apply hn
      simpa only [e,neg_neg] using hs _ hi
    · have hh := ht i
      change ‖t • α i‖ < ε at hh
      simpa only [natCast_zsmul] using
        (show ‖((-t).toNat : ℤ) • α i‖ < ε by rw [e,neg_smul,norm_neg]; exact hh)
  have e := Int.toNat_of_nonneg hpos.le
  have hp : 0 < t.toNat := by omega
  refine ⟨t.toNat,⟨hp,by rwa [e]⟩,hp,fun i => ?_⟩
  simpa only [natCast_zsmul] using (show ‖(t.toNat : ℤ) • α i‖ < ε by rw [e]; exact ht i)

theorem meet_box (R : Set ℕ) (h : Bohr R) {D : Set ℤ}
    (hb : ∃ B : Box, B.region ⊆ D) :
    ∃ n ∈ R, 0 < n ∧ (n : ℤ) ∈ D := by
  obtain ⟨B,hs⟩ := hb
  obtain ⟨n,hn,hp,ht⟩ := h B.d B.pos B.ε B.rad B.α
  exact ⟨n,hn,hp,hs (by intro j; simpa using ht j)⟩


theorem difference_question :
    (∀ R : Set ℕ, Bohr R ↔ TopRec R) ↔
      ∀ A : Set ℤ, Syndetic A → ∃ B : Box, B.region ⊆ Diff A := by
  constructor
  · intro h A hs
    by_contra hd
    have hz : 0 ∈ Diff A := by
      obtain ⟨F,hF⟩ := hs
      obtain ⟨i,_,hi⟩ := hF 0
      exact ⟨0+i,hi,by rwa [add_zero]⟩
    have hn : ∀ n ∈ Diff A, -n ∈ Diff A := by
      rintro n ⟨a,ha,hb⟩
      exact ⟨a+n,hb,by simpa using ha⟩
    have hb := (complement_test (Diff A) hz hn).mpr hd
    exact ChromaticRec.diff (TopRec.chromatic ((h _).mp hb)) A hs fun _ h₁ _ a ha hb => h₁.2 ⟨a,ha,hb⟩
  intro h R
  refine ⟨fun hR => DiffRec.top ?_,top_bohr⟩
  intro A hs hi
  obtain ⟨n,hn,hp,a,ha,hb⟩ := meet_box R hR (h A hs)
  exact hi n hn hp a ha hb

def monoDiff {q : ℕ} (c : ℤ → Fin q) := {n : ℤ | ∃ a, c (a+n) = c a}

theorem coloring_question :
    (∀ R : Set ℕ, Bohr R ↔ TopRec R) ↔
      ∀ q : ℕ, ∀ c : ℤ → Fin q, ∃ B : Box, B.region ⊆ monoDiff c := by
  constructor
  · intro h q c
    by_contra hd
    have hz : 0 ∈ monoDiff c := ⟨0,by simp⟩
    have hn : ∀ n ∈ monoDiff c, -n ∈ monoDiff c := by
      rintro n ⟨a,ha⟩
      exact ⟨a+n,by simpa using ha.symm⟩
    have hb := (complement_test (monoDiff c) hz hn).mpr hd
    exact TopRec.chromatic ((h _).mp hb) q ⟨c,fun _ h₁ _ a ha => h₁.2 ⟨a,ha⟩⟩
  intro h R
  refine ⟨fun hR => DiffRec.top (ChromaticRec.diff ?_),top_bohr⟩
  rintro q ⟨c,hc⟩
  obtain ⟨n,hn,hp,a,ha⟩ := meet_box R hR (h q c)
  exact hc n hn hp a ha

end Katznelson.Paper
end
end

/-! ## Katznelson.ActualBand -/

/-! Applying the product theorem directly to the same ranks as in Lemma C.1. -/
section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


open Switches Channels Finset

theorem recast {X T : Type} [AddCommGroup X] [Fintype T]
    {B M : ℕ} {s : Fin M → T → X} {β : ℝ}
    (h : Fair s β) (eq : B = M) : Fair (fun i : Fin B => s (i.cast eq)) β := by
  subst M
  exact h

variable {L : Type} {I : L → Type} {B : ∀ l, I l → ℕ}
    {w : ∀ l, ∀ i, Fin (B l i) → ℕ}
    {β : ∀ l, I l → ℝ} {K U : L → ℕ} {δ : L → ℝ} {M : ℕ}
    (C : ∀ l, Kit (B l) (w l) (β l) (K l) (U l) (δ l))
    (i : ∀ l, I l)

abbrev maskAt (l : L) := (C l).Y (i l)
def localStep (eq : ∀ l, M = B l (i l)) (l : L) (b : Fin M) :=
  ((C l).data (i l)).step (b.cast (eq l))

/-- Ranks may have different channel sets; only the band count of the
selected channel must agree. There is no extra graph coordinate here. -/
theorem common_band [Fintype L] [Nonempty L] [DecidableEq L]
    (eq : ∀ l, M = B l (i l)) (hp : ∀ l, 0 < β l (i l)) (hn : 0 < M) :
    let b := univ.sup' univ_nonempty (fun l => β l (i l))
    let moves := mixed (Channels.simultaneous (localStep C i eq))
    (∀ f : (∀ l, maskAt C i l) → ℂ, f ≠ 0 → ∀ a : ℂ, (∀ x,
      mean (fun j => f (x + moves j)) = a * f x) →
      ∃ r : ℝ, r ∈ Set.Icc 0 1 ∧ ‖a-r‖ ≤ 1/(M:ℝ)+b) ∧
    (∀ A : Finset (∀ l, maskAt C i l), (∀ x ∈ A, ∀ y ∈ A, ¬edges moves x y) →
      (A.card:ℝ) ≤ Fintype.card (∀ l, maskAt C i l) * ((1/(M:ℝ)+b)/(1+(1/(M:ℝ)+b)))) :=
  common_max (s := localStep C i eq) (β := fun l => β l (i l))
    (fun l => recast ((C l).data (i l)).fair (eq l)) hp hn


open Palette
open scoped Real

/-- The local formulas do not depend on any other channel address. -/
theorem local_data {J : Type} {N : J → ℕ} {v : ∀ j, Fin (N j) → ℕ}
    {γ : J → ℝ} {k u : ℕ} {d : ℝ} (D : Kit N v γ k u d)
    (x : D.X) (y : D.MasksAt) :
    (D.bad x y = true ↔ ∀ j b, scores (D.board x y j) b < 2) ∧
    ∀ j, (∀ z : D.MasksAt, z j = y j → D.board x z j = D.board x y j) ∧
      ∀ b, let f := D.board x y j
        scores f b ∈ Set.Icc (0:ℝ) 6 ∧ ‖phase f b‖ = 1 ∧
        theta f b = π/2 * min 1 (max 0 (3 - crest (scores f) b)) := by
  refine ⟨light_iff _,fun j => ⟨fun z hz => ?_,fun b => ?_⟩⟩
  · exact congrArg ((D.data j).line x) hz
  exact ⟨(D.data j).range x (y j) b,phase_unit _ _,rfl⟩

/-- If an angle is not positive, the coefficient of that phase is zero
and the entire gate is independent of which value the phase takes. -/
theorem no_weight {n : ℕ} (f : Line n) (b : Fin n) (h : ¬ 0 < theta f b) :
    Real.sin (theta f b) = 0 ∧ ∀ u v w : Spin,
      gate (angle (scores f) b) u w = gate (angle (scores f) b) v w := by
  have hz : theta f b = 0 :=
    le_antisymm (le_of_not_gt h) (angle (scores f) b).property.1
  have eq : angle (scores f) b = shut := Subtype.ext hz
  rw [hz,Real.sin_zero,eq]
  exact ⟨rfl,gate_shut⟩

end Katznelson.Paper
end
end

/-! ## Katznelson.Interpolate -/

/-! The interpolation example in Section 3, credit to Griesmer. Almost periodic means uniformly approximable by trigonometric polynomials. -/
section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


/-- Almost periodicity in the uniform trigonometric approximation
form; no equivalence with alternative definitions is required here. -/
def approximable (g : ℤ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, ∃ (α : Fin d → Torus) (w : Fin d → ℂ),
    ∀ x : ℤ, dist (g x) (∑ j, w j * ch x (α j)) < ε

def interpolation (E : Set ℤ) : Prop :=
  ∀ f : ℤ → ℂ, (∃ C : ℝ, ∀ x ∈ E, ‖f x‖ ≤ C) →
    ∃ g, Set.EqOn g f E ∧ approximable g

theorem near_period {g : ℤ → ℂ} (h : approximable g) {R : Set ℕ} (hr : Bohr R) :
    ∃ n ∈ R, 0 < n ∧ ∀ x : ℤ, dist (g (x+n)) (g x) < 1 := by
  obtain ⟨d,α,w,ha⟩ := h (1/3) (by norm_num)
  let F (y : Fin d → Torus) := ∑ j, w j * ch 1 (y j)
  have hc : Continuous F := by
    exact continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((ch_cont 1).comp (continuous_apply j))
  have hF (x : ℤ) : dist (g x) (F (x • α)) < 1/3 := by
    simpa only [F,Pi.smul_apply,ch,one_smul] using ha x
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) (1/3) (by norm_num)
  have hh : Tests R d δ := by
    by_cases hz : d = 0
    · intro β
      obtain ⟨n,hn,hp⟩ := hr.exists_pos
      exact ⟨n,hn,hp,fun i => False.elim (by have := i.isLt; omega)⟩
    exact hr d (Nat.pos_of_ne_zero hz) δ hd
  obtain ⟨n,hn,hp,ht⟩ := hh α
  refine ⟨n,hn,hp,fun x => ?_⟩
  have hdist : dist ((x+n) • α) (x • α) < δ := by
    rw [dist_eq_norm,add_smul,add_sub_cancel_left,natCast_zsmul,pi_norm_lt_iff hd]
    exact ht
  have hm := hu hdist
  have h₁ := dist_triangle (g (x+n)) (F ((x+n) • α)) (g x)
  have h₂ := dist_triangle (F ((x+n) • α)) (F (x • α)) (g x)
  linarith [hF (x+n),show dist (F (x • α)) (g x) < 1/3 by rw [dist_comm]; exact hF x]


/-- Griesmer's interpolation example, for subsets of the integers,
as stated in the historical discussion of Section 3. -/
theorem interpolation_example {R : Set ℕ} {E : Set ℤ}
    (he : interpolation E) (hs : ∀ r ∈ R, (r : ℤ) ∈ Diff E) (hr : Bohr R) : TopRec R := by
  apply DiffRec.top
  apply ChromaticRec.diff
  rintro q ⟨c,hc⟩
  let f (x : ℤ) : ℂ := ((c x).val : ℂ)
  have hf : ∃ C : ℝ, ∀ x ∈ E, ‖f x‖ ≤ C := by
    refine ⟨q,fun x _ => ?_⟩
    rw [show f x = ((c x).val : ℂ) from rfl,Complex.norm_natCast]
    exact_mod_cast (c x).isLt.le
  obtain ⟨g,hg,ha⟩ := he f hf
  obtain ⟨n,hn,hp,hper⟩ := near_period ha hr
  obtain ⟨x,hx,hy⟩ := hs n hn
  have hd := hper x
  rw [hg hy,hg hx] at hd
  have hd' : dist ((c (x+n)).val : ℝ) ((c x).val : ℝ) < 1 := by
    unfold f at hd
    rw [dist_eq_norm,← Complex.ofReal_natCast,← Complex.ofReal_natCast,
      ← Complex.ofReal_sub,Complex.norm_real] at hd
    rwa [dist_eq_norm]
  rw [Real.dist_eq,abs_lt] at hd'
  exact hc n hn hp x (Fin.ext (by exact_mod_cast (show
      ((c (x+n)).val : ℤ) = ((c x).val : ℤ) by
        have h₁ : -(1 : ℤ) < (c (x+n)).val - ((c x).val : ℤ) := by exact_mod_cast hd'.1
        have h₂ : (c (x+n)).val - ((c x).val : ℤ) < 1 := by exact_mod_cast hd'.2
        omega)))

end Katznelson.Paper
end
end

/-! ## Katznelson.Illustrations -/

/-! The numerical choices illustrated in Sections 12 and C. They are not needed in the alternative proofs. -/
section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


/-- The index in the paragraph on the W and C states in Section 12.
The integer positions in the paper start at 1. -/
theorem frontier_index {i k : ℕ} (h : i ≤ k) :
    0 < k-i+1 ∧ i+(k-i+1)-1 = k ∧
      ∀ u : ℕ, 0 < u → i+u-1 = k → u = k-i+1 := by
  refine ⟨by omega, by omega, ?_⟩
  intro u hu he
  omega

/-- The example of how large one can choose R in the argument
preceding the rarity estimates in Appendix C. -/
theorem probe_number {l S : ℝ} (hl : 0 < l) (hs : 0 < S) (d R₀ : ℕ) :
    ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
      10*((d:ℝ)+1)+15 < l/(8*S)*((R:ℝ)/5 - 3*((R₀:ℝ)+1)) := by
  have hp : 0 < l/(8*S) := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (5*((10*((d:ℝ)+1)+15)/(l/(8*S)) + 3*((R₀:ℝ)+1)))
  refine ⟨N,fun R hR => ?_⟩
  rw [← div_lt_iff₀' hp]
  have hn : (N:ℝ) ≤ R := by exact_mod_cast hR
  linarith

/-- The local-lemma condition once the bad-event and dependency
bounds have been established. Here x stands for N^L. -/
theorem symmetric_bound {x : ℝ} (h : 1 ≤ x) (hl : 2 * Real.exp 1 < x) :
    Real.exp 1 * (x^15)⁻¹ * (1 + x^12) < 1 := by
  have hp : 0 < x := by linarith
  have h₁ : 1 ≤ x^12 := one_le_pow₀ h
  have h₂ : x ≤ x^3 := by simpa using pow_le_pow_right₀ h (by decide : 1 ≤ (3:ℕ))
  rw [← div_eq_mul_inv,div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul,
    show x^15 = x^3*x^12 by ring]
  calc
    _ ≤ 2 * Real.exp 1 * x^12 := by nlinarith [Real.exp_pos (1:ℝ)]
    _ < _ := mul_lt_mul_of_pos_right (hl.trans_le h₂) (by positivity)

end Katznelson.Paper
end
end

/-! ## Palomar.Challenge -/

/-! The exercise interface uses propositions, not placeholder proofs. -/
section
namespace Katznelson.Submission

def Sharp : Prop := ∃ R : Set ℕ, 0 ∉ R ∧ (∀ r ∈ R, 4 ∣ r) ∧ Bohr R ∧
    ChromaticNumber R 4 ∧ ∃ Y : Binary, Y.Strict ∧ Y.Four ∧ Y.Avoids R

def Minima : Prop := ∀ d : ℕ, 0 < d →
    LeastColors (fun S => BohrRank S d) 4 ∧ LeastColors (FiniteTest d) (min (d+1) 4)

def BoundaryProblem : Prop := ∀ P : Set Profile, P.Nonempty → IsClosed P →
  ∃ R : Set ℕ, 0 ∉ R ∧ Necessary R P ∧
    ∃ Y : Binary, Y.Avoids R ∧ Nonempty (P ≃ₜ Y.act.Boundary)

def Budget : Prop := ∀ (p K m d : ℕ) [Fact p.Prime], 2 ≤ K →
    3*(K*(p-1))/p ≤ d → d < m → ∀ a : ZMod p, a ≠ 0 →
    3*(K*(p-1))/p ≤ 3*K-1 ∧ ∀ c : Hamming.Word m p → Fin K,
      ∃ x y, x ≠ y ∧ Hamming.arc a d x y ∧ c x = c y

end Katznelson.Submission
end

/-! ## Palomar.Solution -/

section
namespace Katznelson.Submission

theorem sharp : Sharp := by
  obtain ⟨R,Y,h⟩ := theoremA
  exact ⟨R,h.1,h.2.1,h.2.2.1,h.exactly_four,Y,h.2.2.2⟩

theorem boundaries : BoundaryProblem := theoremB

theorem minima : Minima := fun _ hd => exact_minima hd
theorem exceptional_word : ExceptionalWord := exceptional
theorem budget : Budget := fun _ _ _ _ [_] hk hd hm _ ha =>
  Hamming.uniform_exception hk ha hd hm

end Katznelson.Submission
end
