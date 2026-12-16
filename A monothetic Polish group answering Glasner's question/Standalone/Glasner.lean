module

public import Lean.Elab.Tactic.NormCast
public import Lean.Elab.Tactic.Omega
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Convex.PartitionOfUnity
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Dynamics.Minimal
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.Minimal
public import Mathlib.Order.Zorn
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Tactic
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.Group.ZPow
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Clopen
public import Mathlib.Topology.Closure
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.Order
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.UrysohnsLemma

/-! # A monothetic Polish group answering Glasner's question

The construction uses the torus word of Extensions of Katznelson's Question and a hierarchy of recurrence properties.
For sources, credits and theorem names see the modular edition and LICENSE. -/

@[expose] public section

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

theorem reducer_multiple (ι : Type) [Fintype ι] [Nonempty ι] {m : ℕ} (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) : ∃ b : Reducer ι m ε, m ∣ b.s := by
  classical
  obtain ⟨s,hs,hdiv,f,hf,he⟩ := finite_sphere ι hm
  have hc : UniformContinuous (f ∘ euclid) :=
    CompactSpace.uniformContinuous_of_continuous (hf.comp euclid_cont)
  obtain ⟨ρ,hρ,hco⟩ := Metric.uniformContinuous_iff.mp hc ε hε
  let g (x : ι → ℂ) := if h : x ≠ 0 then f (euclid (radial x h)) else 1
  refine ⟨⟨s,hs,ρ/4,by positivity,g,fun b x y hx hy hb => ?_⟩,hdiv⟩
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

theorem reducer (ι : Type) [Fintype ι] [Nonempty ι] {m : ℕ} (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) : Nonempty (Reducer ι m ε) := by
  obtain ⟨b,_⟩ := reducer_multiple ι hm hε
  exact ⟨b⟩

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

theorem blender_multiple (ι : Type) [Fintype ι] [Nonempty ι] {m : ℕ} (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) : ∃ b : Blender ι m ε, m ∣ b.s := by
  obtain ⟨R,hdiv⟩ := reducer_multiple (ι × Bool) hm hε
  have ht := R.pos
  refine ⟨⟨R.s,R.order,R.tol/4,by positivity,fun w F => R.g (blendVec w F),?_⟩,hdiv⟩
  intro a w v F G hw hv hweight h
  have hl := hw.lower F
  have hl' := hv.lower G
  refine (R.ok a _ _ (norm_pos_iff.mp (by linarith)) (norm_pos_iff.mp (by linarith)) ?_).le
  rintro ⟨i,b⟩
  have he := weighted_pixel (hw.1 i).1 (hv.1 i).1 (hw.1 i).2 (by positivity)
    (hweight i) b (h i)
  rw [pixel_rotate,mul_left_comm (w i:ℂ)] at he
  exact he.trans (by nlinarith)

theorem blender (ι : Type) [Fintype ι] [Nonempty ι] {m : ℕ} (hm : 2 ≤ m)
    {ε : ℝ} (hε : 0 < ε) : Nonempty (Blender ι m ε) := by
  obtain ⟨b,_⟩ := blender_multiple ι hm hε
  exact ⟨b⟩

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

/-- Finite rotation variant of Lemma 6.1. The quaternion convention is left complex multiplication. -/
theorem finite_rotations {m d : ℕ} (hm : 2 ≤ m) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    FiniteInput m d η δ := input_of_available (of_supply hm supply) hη hδ

end Katznelson.FiniteRotation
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

/-! ## Katznelson.Haar -/

/-! Lemma 11.1. A coupling with one discrete marginal is given by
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

/-! ## Katznelson.WeightedInk -/

section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset Classical

variable {Λ τ ρ : Type} [Fintype ρ] (key : τ → ρ → Λ) (c : τ → ρ → ℂ)
    (D : Finset ρ)

/-- Only coefficients on the selected rows must have norm one. -/
theorem probe_saving_on [Fintype τ] [Fintype Λ] {N R : ℕ}
    (hn : (4*R+1)^2 * N ≤ D.card / 2 + 1)
    (hfr : Fresh key D) (hc : ∀ t (i : D), ‖c t i‖ = 1)
    (A : Finset (Ink Λ))
    (ha : ∀ z ∈ A, ∀ t, ‖probe z (key t) (c t)‖ ≤ R) :
    A.card ^ 2 * N^Fintype.card τ ≤ (Fintype.card (Ink Λ))^2 := by
  choose b hb using fun t (i : D) => favorable _ (hc t i)
  let e (t : τ) : D ↪ Λ × Dir :=
    ⟨fun i => (key t i.val,b t i),fun i j h =>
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
    refine coins_rise _ _ _ (fun i => ⟨(i.val,b t i),rfl⟩) ?_ _
    intro u i hi
    have h₁ : key t i.val = key t u.1 := congrArg Prod.fst hi.symm
    have h₂ : u.2 = b t i := congrArg Prod.snd hi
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

/-! ## Katznelson.ChartTape -/

section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset Classical

variable {n M s N J U P : ℕ} (H : Rows n M s)

/-- Round just the starting weights and the weights on the reset row. -/
abbrev Digit (M : ℕ) := Fin (M+1)

def luminance (a : Digit M) : ℝ := a.val / (M : ℝ)

def replay (w : Fin M → Digit M) (a : Fin N → H.Letter) (r : Fin N → Digit M) :
    ℕ → Fin M → Digit M
  | 0 => w
  | t+1 => if ht : t < N then
      fun l => if l ∈ H.mark (a ⟨t,ht⟩) then r ⟨t,ht⟩ else replay w a r t l
    else w

abbrev Tape (N J U : ℕ) := H.Listing N J U × (Fin M → Digit M) × (Fin N → Digit M)

def kept (b : H.Tape N J U) :=
  (H.free b.1.2.1).filter fun l => luminance (b.2.1 l) = 1

def scaled (P : ℕ) (b : H.Tape N J U) (u : Fin J × Fin P) (l : Fin M) : ℂ :=
  (luminance (H.replay b.2.1 b.1.2.1 b.2.2 (b.1.2.2 u.1).1 l) : ℂ) * H.amplitude P b.1 u l

theorem replay_free (w : Fin M → Digit M) (a : Fin N → H.Letter) (r : Fin N → Digit M)
    {l : Fin M} (hl : l ∈ H.free a) (t : ℕ) : H.replay w a r t l = w l := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [replay]
    split
    · next ht =>
      have hn : l ∉ H.mark (a ⟨t,ht⟩) :=
        fun h => (mem_sdiff.mp hl).2 (mem_biUnion.mpr ⟨_,mem_univ _,h⟩)
      simpa [hn] using ih
    · rfl

def Suitable (P : ℕ) (b : H.Tape N J U) :=
  H.Readable P b.1 ∧ N ≤ (H.kept b).card

def Quiet (R : ℕ) (b : H.Tape N J U) (z : H.Seed P) :=
  ∀ u, ‖probe z (H.scan P b.1 u) (H.scaled P b u)‖ ≤ R

def Screen (N J U R : ℕ) (z : H.Seed P) :=
  ∀ b : H.Tape N J U, H.Suitable P b → ¬ H.Quiet R b z

theorem screen_exists {R K : ℕ} (hn : (4*R+1)^2*K ≤ N/2+1)
    (hcard : Fintype.card (H.Tape N J U) ^ 2 < K^(J*P)) :
    ∃ z : H.Seed P, H.Screen N J U R z := by
  let A (b : H.Tape N J U) := (univ : Finset (H.Seed P)).filter
    fun z => H.Suitable P b ∧ H.Quiet R b z
  have he (b : H.Tape N J U) :
      (A b).card ^ 2 * K^(J*P) ≤ (Fintype.card (H.Seed P))^2 := by
    by_cases hb : H.Suitable P b
    case neg => simp [A,hb]
    have hd : (4*R+1)^2*K ≤ (H.kept b).card/2 + 1 := by have := hb.2; omega
    have hf : Fresh (H.scan P b.1) (H.kept b) :=
      fun t u i j hi => hb.1 t u i j (mem_filter.mp hi).1
    have hu : ∀ u (l : H.kept b), ‖H.scaled P b u l‖ = 1 := by
      intro u l
      obtain ⟨hl,hw⟩ := mem_filter.mp l.property
      unfold scaled amplitude
      rw [H.replay_free _ _ _ hl,hw,Complex.ofReal_one,one_mul,H.unit]
    have hw := probe_saving_on _ (H.scaled P b) _ hd hf hu
      (A b) (fun _ ht => (mem_filter.mp ht).2.2)
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hw
    convert hw using 2
    exact congrArg (fun v : Fintype (H.Seed P) => @Fintype.card (H.Seed P) v)
      (Subsingleton.elim _ _)
  obtain ⟨z,hz⟩ := avoid_all A hcard he
  exact ⟨z,fun b hb ht => hz b (mem_filter.mpr ⟨mem_univ _,hb,ht⟩)⟩

theorem counted_tape {b C : ℕ} (hb : 2 ≤ b) (hc : 4*C ≤ b) (hc' : 0 < C)
    (hn : 2*n ≤ b) (hu : 2*U+1 ≤ b) (hj : J = b^2) (hN : N = C*J)
    (hM : M = 4*N) (hP : 24*(30*n+14)*C < P) :
    Fintype.card (H.Tape N J U) ^ 2 < b^(J*P) := by
  have hb' : b ≤ J := by rw [hj]; nlinarith
  have hj' : J ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_left _ hc'
  have hm : M ≤ b^3 := by
    rw [hM,hN,hj,← mul_assoc,show b^3=b*b^2 by ring]
    exact Nat.mul_le_mul_right _ hc
  have he := H.sizeListing (by omega) (by omega) (hu.trans (by omega)) (by omega : N ≤ M)
    (by omega : J ≤ M)
  have hMM : M+1 ≤ M^2 := by nlinarith
  have he' : Fintype.card (H.Tape N J U) ≤ M^((30*n+14)*M) := by
    unfold Tape Digit
    rw [Fintype.card_prod,Fintype.card_prod (Fin M → Fin (M+1)) (Fin N → Fin (M+1))]
    have hd (k : ℕ) : Fintype.card (Fin k → Fin (M+1)) = (M+1)^k := by
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    rw [hd,hd]
    apply (Nat.mul_le_mul he (Nat.mul_le_mul (Nat.pow_le_pow_left hMM M)
      (Nat.pow_le_pow_left hMM N))).trans
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by omega)
    nlinarith
  apply lt_of_le_of_lt (Nat.pow_le_pow_left (he'.trans
    (Nat.pow_le_pow_left hm _)) 2)
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_lt_pow_right hb
  rw [hM,hN]
  convert Nat.mul_lt_mul_of_pos_left hP (show 0 < J by omega) using 1
  ring

end Katznelson.FiniteRotation.Rows
end
end

/-! ## Katznelson.Frames -/

section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset Classical

variable {n M s N J U P R : ℕ}

def grain (M : ℕ) : ℝ := 1 / M / M

/-- A weighted label can change at small cost precisely near zero amplitude. -/
def Coupled {α : Type} (a b : α) (x y δ : ℝ) : Prop :=
  |x-y| ≤ δ ∧ (a ≠ b → x ≤ δ ∧ y ≤ δ)

namespace Coupled
variable {α β : Type} {a b c : α} {x y z δ ε : ℝ}

theorem symm (h : Coupled a b x y δ) : Coupled b a y x δ :=
  ⟨by rw [abs_sub_comm]; exact h.1, fun t => (h.2 (Ne.symm t)).symm⟩

theorem mono (h : Coupled a b x y δ) (he : δ ≤ ε) : Coupled a b x y ε :=
  ⟨h.1.trans he,fun t => ⟨(h.2 t).1.trans he,(h.2 t).2.trans he⟩⟩

theorem map (h : Coupled a b x y δ) (g : α → β) : Coupled (g a) (g b) x y δ :=
  ⟨h.1,fun t => h.2 (fun he => t (congrArg g he))⟩

theorem trans (h : Coupled a b x y δ) (k : Coupled b c y z ε) :
    Coupled a c x z (δ+ε) := by
  refine ⟨(abs_sub_le x y z).trans (add_le_add h.1 k.1),fun t => ?_⟩
  have hx := abs_le.mp h.1
  have hy := abs_le.mp k.1
  by_cases he : a = b
  · have := k.2 (he ▸ t : b ≠ c)
    constructor <;> linarith
  have := h.2 he
  constructor <;> linarith

theorem scaled (h : Coupled a b x y δ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (u v : ℂ) (hu : ‖u‖ ≤ 4) (hv : ‖v‖ ≤ 4) (he : a = b → u = v) :
    ‖(x : ℂ)*u - (y : ℂ)*v‖ ≤ δ*8 := by
  by_cases hh : a = b
  · rw [he hh,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul h.1 (hv.trans (by norm_num)) (norm_nonneg _) ((abs_nonneg _).trans h.1)
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hx,abs_of_nonneg hy]
  have ha := mul_le_mul (h.2 hh).1 hu (norm_nonneg _) (hx.trans (h.2 hh).1)
  have hb := mul_le_mul (h.2 hh).2 hv (norm_nonneg _) (hy.trans (h.2 hh).2)
  linarith

end Coupled

variable (H : Rows n M s)

structure Frame where
  v : Bool → H.V
  w : Bool → Fin M → ℝ
  bounds : ∀ b l, w b l ∈ Set.Icc (0:ℝ) 1
  cover : ∀ l, ∃ b, w b l = 1

def Main (x y : H.Frame) (i : Fin n) :=
  ∀ b, y.v b = x.v b + H.push i ∧ y.w b = x.w b

def Side (x y : H.Frame) :=
  ∃ r : Fin M, ∀ b l, l ≠ r →
    Coupled (x.v b l) (y.v b l) (x.w b l) (y.w b l) (grain M)

def Transit (x y : H.Frame) (a : Move n) : Prop :=
  match a with
  | some i => H.Main x y i
  | none => H.Side x y

theorem side_rev {x y : H.Frame} (h : H.Side x y) : H.Side y x := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r, fun b l hl => (hr b l hl).symm⟩

def colour (z : H.Seed P) (i : Fin n) (v : H.V) (d : Fin n → ℤ) (q : Fin P) (l : Fin M) :=
  H.c i v l * entry z (H.key i v d l,q)

theorem colour_le (z : H.Seed P) (i : Fin n) (v : H.V) (d : Fin n → ℤ) (q : Fin P)
    (l : Fin M) : ‖H.colour z i v d q l‖ ≤ 4 := by
  rw [colour,norm_mul,H.unit,one_mul]
  exact entry_bound _ _

def signal (z : H.Seed P) (i : Fin n) (v : H.V) (w : Fin M → ℝ) (d : Fin n → ℤ) (q : Fin P) :=
  ∑ l, (w l : ℂ) * H.colour z i v d q l

def osc (z : H.Seed P) (i : Fin n) (x : H.Frame) (d : Fin n → ℤ) (q : Fin P × Bool) :=
  H.signal z i (x.v q.2) (x.w q.2) d q.1

end Katznelson.FiniteRotation.Rows
end
end

/-! ## Katznelson.Quantize -/

section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset Classical

variable {n M s N J U P R : ℕ}

theorem quantize (hm : 0 < M) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ a : Digit M, |x - luminance a| ≤ 1/M ∧ (x = 1 → luminance a = 1) := by
  have hp : 0 < (M:ℝ) := by positivity
  have ht := Nat.floor_le (mul_nonneg hx.1 hp.le)
  have hu := Nat.lt_floor_add_one (x*M)
  have hv : ⌊x*M⌋₊ ≤ M := by
    exact_mod_cast (ht.trans (mul_le_of_le_one_left hp.le hx.2))
  refine ⟨⟨_,Nat.lt_succ_of_le hv⟩,?_,?_⟩
  · simp only [luminance, abs_le]
    constructor
    · have := (div_le_iff₀ hp).mpr ht
      linarith [one_div_pos.mpr hp]
    field_simp
    linarith
  intro he
  subst x
  simp [luminance, hp.ne']

def allowance (M t : ℕ) : ℝ := 1/M + t * grain M

theorem allowance_succ (M t : ℕ) :
    allowance M (t+1) = allowance M t + grain M := by
  unfold allowance
  push_cast
  ring

theorem allowance_low (M t : ℕ) : 1/(M:ℝ) ≤ allowance M t := by
  unfold allowance grain
  exact le_add_of_nonneg_right (by positivity)

theorem allowance_high (hm : 0 < M) {t : ℕ} (ht : t ≤ M) :
    allowance M t ≤ 2/M := by
  have hp : 0 < (M:ℝ) := by positivity
  unfold allowance grain
  have he : (t:ℝ) ≤ M := by exact_mod_cast ht
  calc
    _ ≤ 1/(M:ℝ) + (M:ℝ) * (1/M/M) := by gcongr
    _ = 2/(M:ℝ) := by field_simp; ring

variable (H : Rows n M s)

def Tracks (b : Bool) (x : H.Frame) (v : H.V) (w : Fin M → Digit M) (t : ℕ) :=
  ∀ l, Coupled (x.v b l) (v l) (x.w b l) (luminance (w l)) (allowance M t)

theorem tracked_signal (hm : 0 < M) {b : Bool} {x : H.Frame} {v : H.V}
    {w : Fin M → Digit M} {t : ℕ} (h : H.Tracks b x v w t) (ht : t ≤ M)
    (z : H.Seed P) (i : Fin n) (d : Fin n → ℤ) (q : Fin P) :
    ‖H.osc z i x d (q,b) - H.signal z i v (fun l => luminance (w l)) d q‖ ≤ 16 := by
  simp only [osc,signal,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g := fun _ => (2/(M:ℝ)) * 8) (fun l _ => ?_)).trans
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hp : 0 < (M:ℝ) := by positivity
    field_simp
    norm_num
  apply ((h l).mono (allowance_high hm ht)).scaled (x.bounds b l).1 (by unfold luminance; positivity)
    _ _ (H.colour_le ..) (H.colour_le ..)
  intro he
  obtain ⟨he₁,he₂⟩ := H.stable i _ _ d l he
  rw [colour,colour,he₁,he₂]

def adjust (a : H.Letter) (r : Digit M) (w : Fin M → Digit M) (l : Fin M) :=
  if l ∈ H.mark a then r else w l

theorem track_side (hm : 0 < M) {x y : H.Frame} (h : H.Side x y)
    {b : Bool} {v : H.V} {w : Fin M → Digit M} {t : ℕ}
    (hv : H.Tracks b x v w t) (i : Fin n) :
    ∃ (a : H.Letter) (r : Digit M), 0 = H.change i a ∧
      H.Tracks b y (v + H.motion a) (H.adjust a r w) (t+1) := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨r,hr,_⟩ := quantize hm _ (y.bounds b l)
  refine ⟨.inr ⟨l,y.v b l - v l⟩,r,rfl,fun j => ?_⟩
  by_cases he : j = l
  · subst j
    simp only [Pi.add_apply,motion,Pi.single_eq_same,add_sub_cancel,adjust,mark,mem_singleton,
      ↓reduceIte]
    exact ⟨hr.trans (allowance_low _ _),fun h' => (h' rfl).elim⟩
  have hh := (hl b j he).symm.trans (hv j)
  simpa [adjust,mark,he,motion,Pi.single_eq_of_ne he,allowance_succ,add_comm (grain M)] using hh

end Katznelson.FiniteRotation.Rows
end
end

/-! ## Katznelson.Record -/

section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset Classical

variable {n M s N J U P R : ℕ} (H : Rows n M s)

def Cloud (j : Fin n) (z : H.Seed P) (U R : ℕ) (x : H.Frame) :=
  ∃ i : Fin n, j.val ≤ i.val ∧ ∃ d : Displacements n U, ∀ q : Fin P × Bool,
    ‖H.osc z i x (decode d) q‖ ≤ R

def Edge (j : Fin n) (z : H.Seed P) (U R : ℕ) (x y : H.Frame) (e : ℤ) :=
  H.Cloud j z U R x ∧ H.Cloud j z U R y ∧
    ∃ a : Move n, (H.Transit x y a ∧ e = lead a j) ∨ (H.Transit y x a ∧ e = -lead a j)

variable {j : Fin n} {z : H.Seed P}

theorem edge_bound (x y : H.Frame) (e : ℤ) (h : H.Edge j z U R x y e) : |e| ≤ 1 := by
  obtain ⟨_,_,a,⟨_,rfl⟩|⟨_,rfl⟩⟩ := h <;> simpa using lead_bound a j

theorem edge_rev (x y : H.Frame) (e : ℤ) (h : H.Edge j z U R x y e) :
    H.Edge j z U R y x (-e) := by
  obtain ⟨hx,hy,a,h⟩ := h
  refine ⟨hy,hx,a,?_⟩
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩
  · exact .inr ⟨h,rfl⟩
  exact .inl ⟨h,neg_neg _⟩

theorem track_edge (hm : 0 < M) {x y : H.Frame} {e : ℤ} (h : H.Edge j z U R x y e)
    {b : Bool} {v : H.V} {w : Fin M → Digit M} {t : ℕ}
    (hv : H.Tracks b x v w t) :
    ∃ (a : H.Letter) (r : Digit M), e = H.change j a ∧
      H.Tracks b y (v + H.motion a) (H.adjust a r w) (t+1) := by
  have ht : allowance M t ≤ allowance M (t+1) := by
    rw [allowance_succ]
    exact le_add_of_nonneg_right (by unfold grain; positivity)
  obtain ⟨_,_,a,h⟩ := h
  rcases a with _|i
  · rcases h with ⟨h,rfl⟩|⟨h,rfl⟩
    · exact H.track_side hm h hv j
    simpa [lead] using H.track_side hm (H.side_rev h) hv j
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩
  · refine ⟨.inl (true,i),0,rfl,fun l => ?_⟩
    obtain ⟨he,hw⟩ := (show H.Main x y i from h) b
    simpa [he,hw,motion,mark,adjust] using
      ((hv l).map (fun u => u + H.push i l)).mono ht
  refine ⟨.inl (false,i),0,rfl,fun l => ?_⟩
  obtain ⟨he,hw⟩ := (show H.Main y x i from h) b
  simpa [he,hw,motion,mark,adjust] using
    ((hv l).map (fun u => u + -H.push i l)).mono ht

theorem many_full (x : H.Frame) :
    ∃ b, M ≤ 2 * (univ.filter (fun l => x.w b l = 1)).card := by
  let A (b : Bool) := univ.filter (fun l => x.w b l = 1)
  have hu : A true ∪ A false = univ := by
    apply eq_univ_of_forall
    intro l
    obtain ⟨b,h⟩ := x.cover l
    cases b <;> simp [A,h]
  have hc := card_union_le (A true) (A false)
  rw [hu,card_univ,Fintype.card_fin] at hc
  by_cases h : M ≤ 2*(A true).card
  · exact ⟨true,h⟩
  exact ⟨false,show M ≤ 2*(A false).card by omega⟩

theorem record (hm : 0 < M) {f : ℕ → H.Frame} {d : ℕ → ℤ}
    (h : Travels (H.Edge j z U R) f d N) (b : Bool) :
    ∃ (v : ℕ → H.V) (w : Fin M → Digit M) (a : Fin N → H.Letter) (r : Fin N → Digit M),
      H.Follows j v d a ∧ (∀ l, (f 0).w b l = 1 → luminance (w l) = 1) ∧
        ∀ t ≤ N, H.Tracks b (f t) (v t) (H.replay w a r t) t := by
  choose w hw using fun l => quantize hm _ ((f 0).bounds b l)
  have start : H.Tracks b (f 0) ((f 0).v b) w 0 :=
    fun l => ⟨(hw l).1.trans (allowance_low _ _),fun hn => (hn rfl).elim⟩
  let : Nonempty H.Letter := ⟨.inr ⟨⟨0,hm⟩,0⟩⟩
  choose! a r hr using fun (t : ℕ) (ht : t < N) (u : H.V) (v : Fin M → Digit M)
    (hv : H.Tracks b (f t) u v t) => H.track_edge hm (h t ht) hv
  let step (t : ℕ) (p : H.V × (Fin M → Digit M)) :=
    (p.1 + H.motion (a t p.1 p.2), H.adjust (a t p.1 p.2) (r t p.1 p.2) p.2)
  let g : ℕ → H.V × (Fin M → Digit M) := Nat.rec ((f 0).v b,w) step
  have ok (t : ℕ) (ht : t ≤ N) : H.Tracks b (f t) (g t).1 (g t).2 t := by
    induction t with
    | zero => exact start
    | succ t ih => exact (hr t ht _ _ (ih (Nat.le_of_succ_le ht))).2
  let A : Fin N → H.Letter := fun t => a t (g t).1 (g t).2
  let B : Fin N → Digit M := fun t => r t (g t).1 (g t).2
  refine ⟨fun t => (g t).1,w,A,B,fun t => ⟨rfl,(hr t t.isLt _ _ (ok t t.isLt.le)).1⟩,
    fun l => (hw l).2,fun t ht => ?_⟩
  have he : H.replay w A B t = (g t).2 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [replay,dite_eq_left (show t < N from ht),ih (by omega)]
      rfl
  rw [he]
  exact ok t ht

end Katznelson.FiniteRotation.Rows
end
end

/-! ## Katznelson.CloudBound -/

section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset Classical

variable {n M s N J U P R : ℕ} (H : Rows n M s) {z : H.Seed P}

theorem trace_limit (hc : H.Screen N J U (R+16) z) {ν : ℝ}
    (hM : 4*N ≤ M) (hp : 0 < M)
    (hm : J*(2*U+1)+2*U ≤ M^2) (hg : (J:ℝ)*(2*U+1) ≤ ν*N)
    (j : Fin n) : Limited (H.Edge j z U R) N ν := by
  intro f d h
  by_contra! hl
  have hd : ∀ t < N, |d t| ≤ 1 := fun t ht => H.edge_bound _ _ _ (h t ht)
  have hgt : (↑(J*(2*U+1)) : ℤ) < drift d N := by
    exact_mod_cast (hg.trans_lt hl)
  choose v hv using fun t : Fin J =>
    first_visit hd (milestone U t) (by unfold milestone; positivity)
      ((Int.ofNat_le.mpr (Nat.mul_le_mul_right _ t.isLt.le)).trans_lt hgt)
  obtain ⟨b₀,hb₀⟩ := H.many_full (f 0)
  obtain ⟨g,w,a,r,haf,hw,ht⟩ := H.record hp h b₀
  choose k hk using fun t : Fin J => (h (v t) (v t).isLt).1
  choose o ho using fun t : Fin J => (hk t).2
  let b : H.Listing N J U := (g 0,a,fun t => (v t,k t,o t))
  have hs (t : Fin J) : H.seen b t = g (v t) := H.located haf _ (v t).isLt.le
  apply hc (b,w,r)
  · constructor
    swap
    · let Q := univ.filter fun l => (f 0).w b₀ l = 1
      have hu : Q ∪ H.free a ⊆ univ := subset_univ _
      have hi := card_le_card hu
      rw [card_univ,Fintype.card_fin] at hi
      have hu' := card_union_add_card_inter Q (H.free a)
      have hg : Q ∩ H.free a ⊆ H.kept (b,w,r) := fun l hl =>
        mem_filter.mpr ⟨(mem_inter.mp hl).2, hw l (mem_filter.mp (mem_inter.mp hl).1).2⟩
      have := card_le_card hg
      change M ≤ 2*Q.card at hb₀
      have := H.free_card a
      omega
    rintro ⟨t,q⟩ ⟨u,q'⟩ l l' hfree he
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
  rintro ⟨t,q⟩
  change ‖∑ l, ((luminance (H.replay w a r (v t) l) : ℂ) *
    H.c (k t) (H.seen b t) l) * entry z (H.key (k t) (H.seen b t) (decode (o t)) l,q)‖ ≤ _
  rw [hs]
  simp only [mul_assoc]
  have he := H.tracked_signal hp (ht (v t) (v t).isLt.le)
    (by have := (v t).isLt; omega) z (k t) (decode (o t)) q
  rw [norm_sub_rev] at he
  push_cast
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he (ho t (q,b₀))).trans (by linarith))

end Katznelson.FiniteRotation.Rows
end
end

/-! ## Katznelson.Atlas -/

/-! Parameter order for the random table. The number of complex
probes is chosen before the norm threshold, then the row count
is allowed to grow without bound. -/
section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset
variable {n M s N J U P R : ℕ}

variable (H : Rows n M s)

def Atlas (z : H.Seed P) (U R : ℕ) (ν : ℝ) :=
  ∃ g : Fin n → H.Frame → ℝ, ∀ i x y e, H.Edge i z U R x y e →
    |g i y - g i x - (e:ℝ)| ≤ ν

theorem atlas_exists (n U : ℕ) {ν : ℝ} (hν : 0 < ν) :
    ∃ P : ℕ, 0 < P ∧ ∀ R M₀ : ℕ, ∃ M : ℕ, M₀ ≤ M ∧ 3*n ≤ M ∧
      ∀ s : ℕ, ∀ H : Rows n M s, ∃ z : H.Seed P, H.Atlas z U R ν := by
  obtain ⟨C,hC⟩ := exists_nat_gt (((2:ℝ)*U+1)/ν)
  have hc : 0 < C := by exact_mod_cast (show (0:ℝ) < C from lt_trans (by positivity) hC)
  have hc' : 2*U+1 < ν*(C:ℝ) := by rw [mul_comm ν]; exact (div_lt_iff₀ hν).mp hC
  let P := 24*(30*n+14)*C+1
  refine ⟨P,Nat.succ_pos _,fun R M₀ => ?_⟩
  let b := 2 + 4*C + 3*n + (2*U+1) + 2*(4*(R+16)+1)^2 + M₀
  let J := b^2
  let N := C*J
  let M := 4*N
  have hb : 2 ≤ b := by unfold b; omega
  have hJ : b ≤ J := by unfold J; nlinarith
  have hN : J ≤ N := Nat.le_mul_of_pos_left _ hc
  have hM : b ≤ M := by unfold M; omega
  have hu : 2*U+1 ≤ b := by unfold b; omega
  have hn : 3*n ≤ b := by unfold b; omega
  refine ⟨M,le_trans (show M₀ ≤ b by unfold b; omega) hM,hn.trans hM,fun s H => ?_⟩
  have he := H.counted_tape (J := J) (N := N) hb (by unfold b; omega) hc (by omega)
    hu rfl rfl rfl (show 24*(30*n+14)*C < P by unfold P; omega)
  have hs : (4*(R+16)+1)^2*b ≤ N/2+1 := by
    have := Nat.mul_le_mul_right b (show 2*(4*(R+16)+1)^2 ≤ b by unfold b; omega)
    rw [mul_assoc,← sq] at this
    change 2*((4*(R+16)+1)^2*b) ≤ J at this
    omega
  obtain ⟨z,hz⟩ := H.screen_exists hs he
  have hm : J*(2*U+1)+2*U ≤ M^2 := by
    have hu' := hu.trans (hJ.trans hN)
    unfold M
    nlinarith [Nat.mul_le_mul hN hu']
  have hg : (J:ℝ)*(2*U+1) ≤ ν*N := by
    unfold N
    rw [Nat.cast_mul,← mul_assoc,mul_comm _ (J:ℝ)]
    exact mul_le_mul_of_nonneg_left hc'.le (by positivity)
  choose g gh using fun i => heights (show 0 < N by omega) hν
    (H.edge_bound) H.edge_rev (H.trace_limit hz le_rfl (by omega) hm hg i)
  exact ⟨z,g,gh⟩

end Katznelson.FiniteRotation.Rows
end
end

/-! ## Katznelson.WeightedSignal -/

section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset Classical

variable {n M s N J U P R : ℕ} (H : Rows n M s)
  {x y : H.Frame} {a : Move n}

theorem dom {x : H.Frame} (b : Bool) (l : Fin M) :
    ‖((x.w b l : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (x.bounds b l).1]
  exact (x.bounds b l).2

theorem osc_main (z : H.Seed P) (i j : Fin n) (h : H.Main x y j) (d d' : Fin n → ℤ)
    (he : ∀ t : Fin n, t.val ≤ i.val → d' t = d t + lead (some j) t)
    (q : Fin P × Bool) :
    ‖H.osc z i y d' q - ch (later (some j) i.val) (root s) * H.osc z i x d q‖ ≤ 16 := by
  obtain ⟨hv,hw⟩ := h q.2
  simp only [osc,signal,hv,hw]
  rw [mul_sum,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g := fun _ => 1/(M:ℝ) * 4) (fun l _ => ?_)).trans
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
    rcases Nat.eq_zero_or_pos M with ht | ht
    · rw [ht]; norm_num
    rw [mul_one_div,div_self (by positivity)]
    norm_num
  rw [mul_left_comm (ch ..),← mul_sub,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (H.dom ..)).trans
  rw [colour,colour,H.translate i j _ d d' he l,← mul_assoc,← sub_mul,norm_mul]
  exact mul_le_mul (H.phase i j _ l) (entry_bound _ _) (norm_nonneg _) (by positivity)

theorem osc_side (z : H.Seed P) (i : Fin n) (h : H.Side x y) (d : Fin n → ℤ)
    (q : Fin P × Bool) :
    ‖H.osc z i y d q - H.osc z i x d q‖ ≤ 16 := by
  obtain ⟨r,hr⟩ := h
  have hp : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by have := r.isLt; omega)
  simp only [osc,signal,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g := fun l => 1/(M:ℝ) * 8 + if l = r then 8 else 0)
    (fun l _ => ?_)).trans
  · rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
      mul_one_div,div_self (by linarith)]
    simp
    norm_num
  by_cases hl : l = r
  · simp only [hl,↓reduceIte]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul]
    apply (add_le_add (mul_le_mul (H.dom ..) (H.colour_le ..) (norm_nonneg _) (by norm_num))
      (mul_le_mul (H.dom ..) (H.colour_le ..) (norm_nonneg _) (by norm_num))).trans
    linarith [one_div_nonneg.mpr (show (0:ℝ) ≤ M by positivity)]
  simp only [hl,↓reduceIte,add_zero]
  have hc := (hr q.2 l hl).symm.mono (show grain M ≤ 1/M from
    div_le_self (by positivity) hp)
  apply hc.scaled (y.bounds q.2 l).1 (x.bounds q.2 l).1 _ _
    (H.colour_le ..) (H.colour_le ..)
  intro he
  obtain ⟨he₁,he₂⟩ := H.stable i _ _ d l he
  rw [colour,colour,he₁,he₂]

theorem osc_step (z : H.Seed P) (h : H.Transit x y a) (i : Fin n) (d d' : Fin n → ℤ)
    (he : ∀ j, d' j = d j + lead a j) (q : Fin P × Bool) :
    ‖H.osc z i y d' q - ch (later a i.val) (root s) * H.osc z i x d q‖ ≤ 16 := by
  cases a with
  | some j => exact H.osc_main z i j h d d' (fun t _ => he t) q
  | none =>
    have hd : d' = d := funext fun j => by simpa [lead] using he j
    rw [hd,later,ch_0,one_mul]
    exact H.osc_side z i h d q

end Katznelson.FiniteRotation.Rows
end
end

/-! ## Katznelson.Film -/

/-! The film_level field. Instead of a shortest-path metric, thicken
small-vector tests by sixteen per step and enlarge the label range
by one. This produces an integer-valued 1-Lipschitz envelope. -/
section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset
variable {n M s N J U P R : ℕ}

open Classical
variable (H : Rows n M s) {B D L : ℕ} {z : H.Seed P} {x y : H.Frame} {a : Move n}

def film_Dim (z : H.Seed P) (D L : ℕ) (x : H.Frame) (i : Fin n) (h : ℕ) :=
  ∃ d : Fin n → ℤ, (∀ j, |d j| ≤ (D:ℤ)+h) ∧
    ∀ q : Fin P × Bool, ‖H.osc z i x d q‖ ≤ (L:ℝ)+16*h

theorem film_step_norm (h : H.Transit x y a) (i : Fin n) (d d' : Fin n → ℤ)
    (he : ∀ j, d' j = d j + lead a j) (q : Fin P × Bool) :
    |‖H.osc z i y d' q‖ - ‖H.osc z i x d q‖| ≤ 16 := by
  have hh := (abs_norm_sub_norm_le _ _).trans (H.osc_step z h i d d' he q)
  rwa [norm_mul,ch_norm,one_mul] at hh

theorem film_dim_next {i : Fin n} {u : ℕ} (h : H.Transit x y a) (hx : H.film_Dim z D L x i u) :
    H.film_Dim z D L y i (u+1) := by
  obtain ⟨d,hd,he⟩ := hx
  refine ⟨fun j => d j + lead a j,fun j => ?_,fun q => ?_⟩
  · apply (abs_add_le _ _).trans
    rw [Nat.cast_add,Nat.cast_one,← add_assoc]
    exact add_le_add (hd j) (lead_bound a j)
  have hh := (abs_le.mp (H.film_step_norm (z := z) h i d (fun j => d j + lead a j)
    (fun _ => rfl) q)).2
  push_cast
  linarith [he q]

theorem film_dim_prev {i : Fin n} {u : ℕ} (h : H.Transit x y a) (hy : H.film_Dim z D L y i u) :
    H.film_Dim z D L x i (u+1) := by
  obtain ⟨d,hd,he⟩ := hy
  refine ⟨fun j => d j - lead a j,fun j => ?_,fun q => ?_⟩
  · apply (abs_sub _ _).trans
    rw [Nat.cast_add,Nat.cast_one,← add_assoc]
    exact add_le_add (hd j) (lead_bound a j)
  have hh := (abs_le.mp (H.film_step_norm (z := z) h i (fun j => d j - lead a j) d
    (fun j => (sub_add_cancel _ _).symm) q)).1
  push_cast
  linarith [he q]

def film_Scored (z : H.Seed P) (B D L : ℕ) (x : H.Frame) (v : ℕ) :=
  v = 0 ∨ ∃ (i : Fin n) (u : ℕ), v+u = (i.val+1)*B ∧ H.film_Dim z D L x i u

def film_scores (z : H.Seed P) (B D L : ℕ) (x : H.Frame) :=
  (range (n*B+1)).filter (H.film_Scored z B D L x)

theorem film_scored (z : H.Seed P) (B D L : ℕ) (x : H.Frame) :
    (H.film_scores z B D L x).Nonempty :=
  ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),Or.inl rfl⟩⟩

def film_score (z : H.Seed P) (B D L : ℕ) (x : H.Frame) :=
  (H.film_scores z B D L x).max' (H.film_scored z B D L x)

theorem film_score_ok (z : H.Seed P) (B D L : ℕ) (x : H.Frame) :
    H.film_score z B D L x ≤ n*B ∧ H.film_Scored z B D L x (H.film_score z B D L x) := by
  obtain ⟨hr,hs⟩ := mem_filter.mp (max'_mem _ (H.film_scored z B D L x))
  exact ⟨Nat.le_of_lt_succ (mem_range.mp hr),hs⟩

theorem film_charged {i : Fin n} {u : ℕ} (hx : H.film_Dim z D L x i u) (B : ℕ) :
    (i.val+1)*B ≤ H.film_score z B D L x + u := by
  have hb := Nat.mul_le_mul_right B (show i.val+1 ≤ n from i.isLt)
  by_cases hu : (i.val+1)*B ≤ u
  · omega
  have he : (i.val+1)*B-u ∈ H.film_scores z B D L x :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inr ⟨i,u,by omega,hx⟩⟩
  have hv : (i.val+1)*B-u ≤ H.film_score z B D L x := le_max' _ _ he
  omega

theorem film_score_step (z : H.Seed P) (B D L : ℕ) (h : H.Transit x y a) :
    H.film_score z B D L y ≤ H.film_score z B D L x + 1 ∧
    H.film_score z B D L x ≤ H.film_score z B D L y + 1 := by
  constructor
  · rcases (H.film_score_ok z B D L y).2 with h₀|⟨i,u,he,hy⟩
    · omega
    have := H.film_charged (H.film_dim_prev h hy) B
    omega
  rcases (H.film_score_ok z B D L x).2 with h₀|⟨i,u,he,hx⟩
  · omega
  have := H.film_charged (H.film_dim_next h hx) B
  omega

def film_level (z : H.Seed P) (B D L : ℕ) (x : H.Frame) := (H.film_score z B D L x:ℝ)/B

theorem film_level_high (hb : 0 < B) : H.film_level z B D L x ≤ n := by
  apply (div_le_iff₀ (by positivity : (0:ℝ) < B)).mpr
  exact_mod_cast (H.film_score_ok z B D L x).1

theorem film_level_step (z : H.Seed P) (D L : ℕ) (h : H.Transit x y a) (hb : 0 < B) :
    |H.film_level z B D L y - H.film_level z B D L x| ≤ 1/(B:ℝ) := by
  obtain ⟨h₁,h₂⟩ := H.film_score_step z B D L h
  have h₁' : (H.film_score z B D L y:ℝ) ≤ H.film_score z B D L x + (1:ℝ) := by exact_mod_cast h₁
  have h₂' : (H.film_score z B D L x:ℝ) ≤ H.film_score z B D L y + (1:ℝ) := by exact_mod_cast h₂
  rw [film_level,film_level,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < B)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_le]
  constructor <;> linarith

theorem film_earlier (hb : 0 < B) {j : Fin n} (hx : j.val < H.film_level z B D L x) :
    H.Cloud j z (D+n*B) (L+16*(n*B)) x := by
  have ht : j.val*B < H.film_score z B D L x := by
    exact_mod_cast (lt_div_iff₀ (by positivity : (0:ℝ) < B)).mp hx
  rcases (H.film_score_ok z B D L x).2 with h₀|⟨i,u,he,d,hd,hu⟩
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

theorem film_lower (hb : 0 < B) {i : Fin n} (hx : H.film_level z B D L x < (i.val:ℝ)+1)
    (d : Fin n → ℤ) (hd : ∀ j, |d j| ≤ (D:ℤ)) :
    (L:ℝ) < ‖H.osc z i x d‖ := by
  by_contra! he
  have ht : H.film_score z B D L x < (i.val+1)*B := by
    exact_mod_cast (div_lt_iff₀ (by positivity : (0:ℝ) < B)).mp hx
  have hf : H.film_Dim z D L x i 0 :=
    ⟨d,by simpa using hd,by simpa using (pi_norm_le_iff_of_nonneg (by positivity)).mp he⟩
  have := H.film_charged hf B
  omega

end Katznelson.FiniteRotation.Rows
end
end

/-! ## Katznelson.FilmRead -/

/-! Read the part of the random table attached to a single layer. -/
section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset
variable {n M s N J U P R : ℕ}

variable {m B D L : ℕ} {ρ : ℝ} (F : Reducer (Fin P × Bool) m ρ)
    (H : Rows n M F.s) (z : H.Seed P) {x y : H.Frame} {a : Move n}

def film_raw (k : ℕ) (x : H.Frame) (d : Fin n → ℤ) :=
  if hk : k < n then F.g (H.osc z ⟨k,hk⟩ x (trim k d)) else 1

theorem film_raw_ok (hb : 0 < B) (hL : 16 ≤ F.tol * (L:ℝ)) (hρ : 0 < ρ) (h : H.Transit x y a)
    (k : ℕ) (hx : |H.film_level z B D L x-k| < 1) (hy : |H.film_level z B D L y-k| < 1)
    (d d' : Fin n → ℤ) (hd : ∀ i, |d i| ≤ (D:ℤ)) (hd' : ∀ i, |d' i| ≤ (D:ℤ))
    (he : ∀ i : Fin n, i.val ≤ k → d' i = d i + lead a i) :
    dist (film_raw F H z k y d') (twist m (later a k) * film_raw F H z k x d) ≤ ρ := by
  by_cases hk : k < n
  case neg =>
    have hz : later a k = 0 := by
      cases a with
      | none => rfl
      | some j => simp [later,show ¬ k < j.val by omega]
    simpa [film_raw,hk,hz] using hρ.le
  let i : Fin n := ⟨k,hk⟩
  have h₁ := H.film_lower (z := z) (i := i) (D := D) (L := L) (x := x) hb
    (by change _ < (k:ℝ)+1; linarith [(abs_lt.mp hx).2]) _ (trim_bound k hd)
  have h₂ := H.film_lower (z := z) (i := i) (D := D) (L := L) (x := y) hb
    (by change _ < (k:ℝ)+1; linarith [(abs_lt.mp hy).2]) _ (trim_bound k hd')
  rw [film_raw,film_raw,dite_eq_left hk,dite_eq_left hk]
  refine (F.ok _ _ _ (norm_pos_iff.mp (lt_of_le_of_lt (by positivity) h₁))
    (norm_pos_iff.mp (lt_of_le_of_lt (by positivity) h₂)) ?_).le
  intro q
  apply le_trans _ (hL.trans (mul_le_mul_of_nonneg_left h₁.le F.pos.le))
  cases a with
  | none =>
    have heq : trim k d' = trim k d := by
      funext j
      by_cases hj : j.val ≤ k
      · simp [trim,hj,he j hj,lead]
      simp [trim,hj]
    rw [heq,later,ch_0,one_mul]
    exact H.osc_side _ _ h _ q
  | some j =>
    apply H.osc_main _ _ _ h
    intro r hr
    change r.val ≤ k at hr
    simp [trim,hr,he r hr]

end Katznelson.FiniteRotation.Rows
end
end

/-! ## Katznelson.Stage -/

section
noncomputable section
namespace Katznelson.FiniteRotation
open Spin

variable {m n M P : ℕ} {κ : ℝ} {O : Outer m κ} {I : Inner O n}
    {F : Reducer (Fin P × Bool) I.core.s I.core.tol} {H : Rows n M F.s}

abbrev Speakers (n : ℕ) := Fin n → ℝ

def listen (k : ℕ) (w : Speakers n) := if h : k < n then w ⟨k,h⟩ else 0

def Play {s : ℕ} (O : Outer m κ) (H : Rows n M s)
    (x y : H.Frame × Speakers n) (a : Move n) : Prop :=
  H.Transit x.1 y.1 a ∧ ∀ i, Tracks O.S.P O.S.ν (x.2 i) (y.2 i) (lead a i)

theorem play_layers {z : H.Seed P} {B L : ℕ}
    (hb : 0 < B) (hslow : 1/(B:ℝ) ≤ speed O.top.tol) (hL : 16 ≤ F.tol*L)
    (hz : H.Atlas z (I.D+n*B) (L+16*(n*B)) I.T.ν) :
    Nonempty (Layers I (Play O H)) := by
  obtain ⟨g,hg⟩ := hz
  refine ⟨⟨fun x => H.film_level z B I.D L x.1,fun _ => by unfold Rows.film_level; positivity,
    fun _ => H.film_level_high hb,fun _ _ _ h => (H.film_level_step _ _ _ h.1 hb).trans hslow,
    fun k x i => if i.val < k then g i x.1 else 0,fun k x => listen k x.2,
    fun k x => Rows.film_raw F H z k x.1,?_,?_,?_⟩⟩
  · intro x y a h k _ hx hy i
    refine ⟨0,?_⟩
    by_cases hi : i.val < k
    case neg => simpa [hi,early] using I.T.hn.le
    have ht : (i.val:ℝ)+1 ≤ k := by exact_mod_cast hi
    have hx' : (i.val:ℝ) < H.film_level z B I.D L x.1 := by linarith [(abs_lt.mp hx).1]
    have hy' : (i.val:ℝ) < H.film_level z B I.D L y.1 := by linarith [(abs_lt.mp hy).1]
    simpa [hi,early] using hg i x.1 y.1 (lead a i)
      ⟨H.film_earlier hb hx',H.film_earlier hb hy',a,Or.inl ⟨h.1,rfl⟩⟩

  · rintro x y a ⟨_,h⟩ k _
    unfold listen current
    split
    · exact h _
    refine ⟨0,?_⟩
    simpa using O.S.hn.le
  intro x y a h k _ hx hy
  exact Rows.film_raw_ok F H z hb hL I.core.pos h.1 k hx hy



/-- The period of the auxiliary sliders depends on the outer tolerance but
not on the number of axes. The row periods may depend on both. -/
structure Stage (O : Outer m κ) (n : ℕ) where
  M : ℕ
  hm : 0 < M
  s : ℕ
  H : Rows n M s
  gen : H.V
  onto : ∀ l, ∀ x : H.D l, ∃ k : ℤ, k • gen l = x
  f : H.Frame × Speakers n → Spin
  bound : ∀ x y a, Play O H x y a → dist (f y) (twist m (mult a) * f x) ≤ κ

theorem stage_exists (O : Outer m κ) (hn : 0 < n) : Nonempty (Stage O n) := by
  obtain ⟨r,M₀,hh⟩ := supply κ O
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨I⟩ := inner_exists O n
  have hsp := speed_pos O.top.pos
  obtain ⟨B,hB⟩ := exists_nat_gt (1/speed O.top.tol)
  have hb : (0:ℝ) < B := lt_trans (by positivity) hB
  have hslow : 1/(B:ℝ) ≤ speed O.top.tol :=
    (div_le_iff₀ hb).mpr (by rw [mul_comm]; exact ((div_lt_iff₀ hsp).mp hB).le)
  obtain ⟨P,hP,hg⟩ := Rows.atlas_exists n (I.D+n*B) I.T.hn
  let : NeZero P := ⟨hP.ne'⟩
  obtain ⟨F⟩ := reducer (Fin P × Bool) I.core.order I.core.pos
  obtain ⟨L,hL⟩ := exists_nat_gt (16/F.tol)
  have hl : 16 ≤ F.tol*L := by rw [mul_comm]; exact ((div_lt_iff₀ F.pos).mp hL).le
  obtain ⟨M,hM,hnM,hz⟩ := hg (L+16*(n*B)) (M₀+1)
  obtain ⟨A⟩ := hh n M F.s hn (by omega) hnM F.order
  obtain ⟨z,hz'⟩ := hz F.s A.V
  obtain ⟨U⟩ := play_layers (I := I) (F := F) (by exact_mod_cast hb) hslow hl hz'
  let : IsAddCyclic (A.V.V × A.W) := A.cyc
  obtain ⟨g,hg⟩ := IsAddCyclic.exists_generator (α := A.V.V × A.W)
  refine ⟨⟨M,by omega,F.s,A.V,g.1,?_,U.output,fun _ _ _ h => ?_⟩⟩
  · intro l x
    obtain ⟨k,hk⟩ := hg (Pi.single l x,0)
    refine ⟨k,?_⟩
    simpa using congrArg (fun v : A.V.V × A.W => v.1 l) hk
  exact U.output_ok h

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Smooth -/

section
noncomputable section
namespace Katznelson.FiniteRotation
open Filter Topology

open scoped Quaternion
variable {X Y : Type} [MetricSpace Y] [CompactSpace Y] {κ η : ℝ}

theorem smooth_cover (π : X → Y) (hp : Function.Surjective π)
    (g : X → Spin) (hk : κ < 1) (he : 0 < η)
    (h : ∀ x y, dist (π x) (π y) ≤ η → dist (g x) (g y) ≤ κ) :
    ∃ f : Y → Spin, Continuous f ∧ ∀ x, dist (f (π x)) (g x) ≤ 2*κ := by
  let C (y : Y) := ⋂ x : X, ⋂ _ : π x = y, Metric.closedBall (g x).val κ
  have hC (y : Y) : Convex ℝ (C y) :=
    convex_iInter fun _ => convex_iInter fun _ => convex_closedBall _ _
  have hloc (y : Y) : ∃ q, ∀ᶠ z in 𝓝 y, q ∈ C z := by
    obtain ⟨x,rfl⟩ := hp y
    refine ⟨(g x).val,Metric.eventually_nhds_iff_ball.mpr ⟨η,he,fun z hz => ?_⟩⟩
    apply Set.mem_iInter.mpr
    intro w
    apply Set.mem_iInter.mpr
    rintro rfl
    exact h x w (by rw [dist_comm]; exact (Metric.mem_ball.mp hz).le)
  obtain ⟨u,hu⟩ := exists_continuous_forall_mem_convex_of_local_const hC hloc
  have near (x : X) : dist (u (π x)) (g x).val ≤ κ :=
    Metric.mem_closedBall.mp (Set.mem_iInter.mp (Set.mem_iInter.mp (hu (π x)) x) rfl)
  have hn (x : X) : |‖u (π x)‖ - 1| ≤ κ := by
    have h₁ := near x
    rw [dist_eq_norm] at h₁
    simpa using (abs_norm_sub_norm_le _ _).trans h₁
  have hp' (y : Y) : 0 < ‖u y‖ := by
    obtain ⟨x,rfl⟩ := hp y
    linarith [(abs_le.mp (hn x)).1]
  let f (y : Y) : Spin := ⟨‖u y‖⁻¹ • u y,by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,Real.norm_of_nonneg (hp' y).le,
      inv_mul_cancel₀ (hp' y).ne']⟩
  refine ⟨f,Continuous.subtype_mk
    ((u.continuous.norm.inv₀ fun y => (hp' y).ne').smul u.continuous) _,fun x => ?_⟩
  have hd : dist (f (π x)).val (u (π x)) ≤ κ := by
    have hfu (y : Y) : ‖u y‖ • (f y).val = u y := smul_inv_smul₀ (hp' y).ne' _
    rw [dist_comm,dist_eq_norm,← hfu (π x)]
    rw [show ‖u (π x)‖ • (f (π x)).val - (f (π x)).val =
        (‖u (π x)‖ - 1) • (f (π x)).val by rw [sub_smul,one_smul],norm_smul,Spin.norm,mul_one,Real.norm_eq_abs]
    exact hn x
  exact (dist_triangle _ (u (π x)) _).trans ((add_le_add hd (near x)).trans (by linarith))

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Repair -/

section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

open scoped RealInnerProductSpace
open Submodule Module

variable {n d : ℕ} {Y : Type} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]

/-- Projection trace computed by summing Parseval in two orders. -/
theorem axes_trace (K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ∑ i, ‖K.orthogonalProjectionOnto (EuclideanSpace.basisFun (Fin n) ℝ i)‖ ^ 2 =
      (finrank ℝ K : ℝ) := by
  let b := stdOrthonormalBasis ℝ K
  let a := EuclideanSpace.basisFun (Fin n) ℝ
  calc
    _ = ∑ i, ∑ j, ‖inner ℝ (b j) (K.orthogonalProjectionOnto (a i))‖ ^ 2 :=
      sum_congr rfl (fun i _ => (b.sum_sq_norm_inner_right _).symm)
    _ = ∑ j, ∑ i, ‖inner ℝ (b j : EuclideanSpace ℝ (Fin n)) (a i)‖ ^ 2 := by
      simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
      rw [sum_comm]
    _ = ∑ _j : Fin (finrank ℝ K), (1:ℝ) := by
      apply sum_congr rfl
      intro j _
      rw [a.sum_sq_norm_inner_left,Submodule.norm_coe,b.orthonormal.1 j,one_pow]
    _ = _ := by simp

theorem axis_kernel_strict (F : (Fin n → ℝ) →ₗ[ℝ] Y)
    (hd : finrank ℝ Y ≤ d) {ν : ℝ} (hν : 0 < ν) (hn : (d:ℝ) < (n:ℝ)*ν^2) :
    ∃ i : Fin n, ∃ u : Fin n → ℝ, F u = 0 ∧
      ∀ j, |u j - (lead (some i) j : ℝ)| < ν := by
  let E := EuclideanSpace ℝ (Fin n)
  let G : E →ₗ[ℝ] Y := F.comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
  let K := (LinearMap.ker G)ᗮ
  have hb : finrank ℝ K ≤ d := by
    have hr := (LinearMap.range G).finrank_le.trans hd
    have hs := G.finrank_range_add_finrank_ker
    have hh := (LinearMap.ker G).finrank_add_finrank_orthogonal
    unfold K
    omega
  let a := EuclideanSpace.basisFun (Fin n) ℝ
  have h : ∃ i, ‖K.orthogonalProjectionOnto (a i)‖ ^ 2 < ν ^ 2 := by
    by_contra! hh
    have he := sum_le_sum (s := univ) (fun i _ => hh i)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    have ha : (finrank ℝ K:ℝ) ≤ d := by exact_mod_cast hb
    exact hn.not_ge (he.trans ((axes_trace K).le.trans ha))
  obtain ⟨i,hi⟩ := h
  refine ⟨i, (a i - K.starProjection (a i)).ofLp, ?_,?_⟩
  · change a i - K.starProjection (a i) ∈ LinearMap.ker G
    simp [K]
  intro j
  have he : (a i).ofLp j = (lead (some i) j : ℝ) := by
    simp [a,EuclideanSpace.basisFun_apply,EuclideanSpace.single,lead,eq_comm]
  have hu := PiLp.norm_apply_le (K.starProjection (a i)) j
  rw [Submodule.starProjection_apply,Submodule.norm_coe,Real.norm_eq_abs] at hu
  rw [← he,PiLp.sub_apply,sub_right_comm,sub_self,zero_sub,abs_neg]
  exact hu.trans_lt (by nlinarith [norm_nonneg (K.orthogonalProjectionOnto (a i))])

theorem axis_kernel (F : (Fin n → ℝ) →ₗ[ℝ] Y)
    (hd : finrank ℝ Y ≤ d) {ν : ℝ} (hν : 0 < ν) (hn : (d:ℝ) < (n:ℝ)*ν^2) :
    ∃ i : Fin n, ∃ u : Fin n → ℝ, F u = 0 ∧
      ∀ j, |u j - (lead (some i) j : ℝ)| ≤ ν := by
  obtain ⟨i,u,hu,he⟩ := axis_kernel_strict F hd hν hn
  exact ⟨i,u,hu,fun j => (he j).le⟩

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.DialsReal -/

section
noncomputable section
namespace Katznelson.FiniteRotation.Stage
open Spin

variable {m n : ℕ} {κ : ℝ} {O : Outer m κ} (A : Stage O n)

def Q : ℕ := Fintype.card A.H.V

theorem q_pos : 0 < (A.Q : ℝ) := by
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card A.H.V)

theorem q_kills (l : Fin A.M) (j : ℤ) : (j * A.Q) • A.gen l = 0 := by
  have he : (A.Q : ℤ) • A.gen = 0 := by
    rw [natCast_zsmul]; exact card_nsmul_eq_zero
  have hk : (A.Q : ℤ) • A.gen l = 0 := congrFun he l
  rw [mul_smul,hk,smul_zero]

def panel (v : Fin A.M → ℝ) : A.H.Frame where
  v := fun b l => slot (v l * A.Q) b • A.gen l
  w := fun b l => wt (v l * A.Q) b
  bounds := fun _ _ => clamp_mem _
  cover := fun _ => (wt_peak _).2

def axis (i : Fin n) (l : Fin A.M) :=
  ((A.onto l (A.H.push i l)).choose : ℝ) / A.Q

theorem panel_push (i : Fin n) (v : Fin A.M → ℝ) :
    A.H.Main (A.panel v) (A.panel (v + A.axis i)) i := by
  intro b
  constructor <;> funext l
  · let j := (A.onto l (A.H.push i l)).choose
    have he : (v + A.axis i) l * A.Q - bias b = v l * A.Q - bias b + (j:ℝ) := by
      rw [Pi.add_apply,add_mul,axis,div_mul_cancel₀ _ A.q_pos.ne']
      unfold j; ring
    simp only [panel,slot]
    rw [he,round_add_intCast,add_smul,Pi.add_apply]
    exact congrArg (_ + ·) (A.onto l (A.H.push i l)).choose_spec
  let j := (A.onto l (A.H.push i l)).choose
  have he : (v + A.axis i) l * A.Q - v l * A.Q - (j:ℝ) = 0 := by
    rw [Pi.add_apply,add_mul,axis,div_mul_cancel₀ _ A.q_pos.ne']
    unfold j; ring
  have hh := wt_change (v l * A.Q) ((v + A.axis i) l * A.Q) b j
  rw [he,abs_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at hh
  exact hh

def image (x : (Fin A.M → ℝ) × Speakers n) : Spin :=
  A.f (A.panel x.1, fun i => x.2 i * O.S.P)

theorem image_push (v : Fin A.M → ℝ) (w : Speakers n) (i : Fin n)
    (u : Speakers n) (hu : ∀ j, |u j * O.S.P - (lead (some i) j : ℝ)| ≤ O.S.ν) :
    dist (A.image ((v,w)+(A.axis i,u))) (twist m 1 * A.image (v,w)) ≤ κ := by
  have he : Play O A.H (A.panel v,fun j => w j * O.S.P)
      (A.panel (v + A.axis i),fun j => (w+u) j * O.S.P) (some i) := by
    refine ⟨A.panel_push _ _,fun j => ⟨0,?_⟩⟩
    simpa [add_mul] using hu j
  simpa [image,mult] using A.bound _ _ _ he

theorem image_small : SmallReset A.image κ := by
  intro l x u hu
  have he : Play O A.H (A.panel x.1,fun j => x.2 j * O.S.P)
      (A.panel (x.1+u),fun j => x.2 j * O.S.P) none := by
    refine ⟨⟨l,fun b r hr => ?_⟩,fun j => ⟨0,?_⟩⟩
    · simp [panel, hu r (by simpa using hr), Rows.Coupled,Rows.grain]
      positivity
    simp [lead,O.S.hn.le]
  simpa [image,mult] using A.bound _ _ _ he

end Katznelson.FiniteRotation.Stage
end
end

/-! ## Katznelson.ChartNear -/

section
noncomputable section
namespace Katznelson.FiniteRotation.Stage
open Spin

variable {m n : ℕ} {κ : ℝ} {O : Outer m κ} (A : Stage O n)

def budget : ℝ := min (Rows.grain A.M / 8 / A.Q) (O.S.ν / O.S.P)

theorem budget_pos : 0 < A.budget := by
  have := A.q_pos
  have := A.hm
  have := O.S.hp
  have := O.S.hn
  unfold budget Rows.grain
  positivity

theorem panel_close (v w : Fin A.M → ℝ)
    (h : ∀ l, ∃ j : ℤ, |w l - v l - j| ≤ A.budget) :
    A.H.Side (A.panel v) (A.panel w) := by
  refine ⟨⟨0,A.hm⟩,fun b l _ => ?_⟩
  obtain ⟨j,hj⟩ := h l
  let k := j * (A.Q:ℤ)
  have hp := A.q_pos
  have he : |w l * A.Q - v l * A.Q - (k:ℝ)| ≤ Rows.grain A.M / 8 := by
    have ht := (le_div_iff₀ hp).mp (hj.trans (min_le_left _ _))
    rw [← abs_of_pos hp,← abs_mul] at ht
    unfold k
    push_cast
    simpa only [sub_mul] using ht
  have hd : |wt (v l * A.Q) b - wt (w l * A.Q) b| ≤ Rows.grain A.M := by
    rw [abs_sub_comm]
    exact (wt_change _ _ _ k).trans (by linarith)
  refine ⟨hd,fun hn => ?_⟩
  have h₁ := (wt_peak (v l * A.Q)).1 b
  have h₂ := (wt_peak (w l * A.Q)).1 b
  have hh : ¬(0 < wt (v l * A.Q) b ∧ 0 < wt (w l * A.Q) b) := by
    rintro ⟨ha,hb⟩
    have hm : (1:ℝ) ≤ A.M := by exact_mod_cast A.hm
    have hg : Rows.grain A.M ≤ 1 :=
      (div_le_self (by positivity) hm).trans (div_le_self zero_le_one hm)
    have hs := slot_change ha hb (he.trans (by linarith))
    apply hn
    simp only [panel,hs,add_smul]
    rw [show k • A.gen l = 0 from A.q_kills _ _,add_zero]
  rw [abs_le] at hd
  change wt _ _ ≤ _ ∧ wt _ _ ≤ _
  by_cases ha : 0 < wt (v l * A.Q) b
  · have := not_lt.mp (fun hb => hh ⟨ha,hb⟩)
    constructor <;> linarith [h₁.1,h₂.1]
  constructor <;> linarith [h₁.1,h₂.1]

theorem image_close (x y : (Fin A.M → ℝ) × Speakers n)
    (hv : ∀ l, ∃ j : ℤ, |y.1 l - x.1 l - j| ≤ A.budget)
    (hw : ∀ l, ∃ j : ℤ, |y.2 l - x.2 l - j| ≤ A.budget) :
    dist (A.image y) (A.image x) ≤ κ := by
  have he : Play O A.H (A.panel x.1,fun j => x.2 j * O.S.P)
      (A.panel y.1,fun j => y.2 j * O.S.P) none := by
    refine ⟨A.panel_close _ _ hv,fun l => ?_⟩
    obtain ⟨j,hj⟩ := hw l
    have hp : 0 < (O.S.P : ℝ) := by exact_mod_cast O.S.hp
    have ht := (le_div_iff₀ hp).mp (hj.trans (min_le_right _ _))
    rw [← abs_of_pos hp,← abs_mul] at ht
    exact ⟨j,by simpa [lead,sub_mul] using ht⟩
  simpa [image,mult] using A.bound _ _ _ he

end Katznelson.FiniteRotation.Stage
end
end

/-! ## Katznelson.SparseRepair -/

section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset Classical Submodule Module

variable {n d : ℕ} {Y : Type} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]

theorem sparse_reset (C : (Fin n → ℝ) →ₗ[ℝ] Y) (hd : finrank ℝ Y ≤ d)
    (v : Fin n → ℝ) :
    ∃ T : Finset (Fin n), T.card ≤ d ∧
      ∃ u : Fin n → ℝ, u ∈ supported (fun _ => ℝ) T ∧ C (v+u) = 0 := by
  let b := Pi.basisFun ℝ (Fin n)
  obtain ⟨S,hS,he,hi⟩ := exists_linearIndependent ℝ (Set.range (C ∘ b))
  let : Fintype S := (Set.finite_range _ |>.subset hS).fintype
  choose i h using fun x : S => hS x.property
  let T := univ.image i
  have hc : T.card ≤ d :=
    card_image_le.trans (by rw [card_univ]; exact hi.fintype_card_le_finrank.trans hd)
  have hs : -C v ∈ span ℝ S := by
    rw [he,Set.range_comp,← map_span,b.span_eq,← LinearMap.range_eq_map]
    exact Submodule.neg_mem _ (C.mem_range_self _)
  have hs' : ∀ y ∈ span ℝ S, ∃ u : Fin n → ℝ,
      u ∈ supported (fun _ => ℝ) T ∧ C u = y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      refine ⟨b (i ⟨x,hx⟩),fun j hj => ?_,h ⟨x,hx⟩⟩
      rw [show b = Pi.basisFun ℝ (Fin n) from rfl, Pi.basisFun_apply]
      exact Pi.single_eq_of_ne (fun hh => hj (mem_image.mpr ⟨_,mem_univ _,hh.symm⟩)) _
    | zero => exact ⟨0,fun _ _ => rfl,map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,ha,rfl⟩ := hx
      obtain ⟨b,hb,rfl⟩ := hy
      exact ⟨a+b,fun j hj => by simp [ha j hj,hb j hj],map_add ..⟩
    | smul c x _ hx =>
      obtain ⟨a,ha,rfl⟩ := hx
      exact ⟨c • a,fun j hj => by simp [ha j hj],map_smul ..⟩
  obtain ⟨u,hu,hc'⟩ := hs' _ hs
  exact ⟨T,hc,u,hu,by rw [map_add,hc',add_neg_cancel]⟩

namespace Stage
variable {m : ℕ} {κ : ℝ} {O : Outer m κ} (A : Stage O n)

theorem repaired (hk : 0 < κ) (hn : (d:ℝ) < (n:ℝ)*O.S.ν^2)
    (F : ((Fin A.M → ℝ) × Speakers n) →ₗ[ℝ] Y) (hd : finrank ℝ Y ≤ d) :
    ∃ u, F u = 0 ∧ ∀ x,
      dist (A.image (x+u)) (twist m 1 * A.image x) ≤ ((d:ℝ)+1)*κ := by
  let E := F.comp (LinearMap.inr ℝ (Fin A.M → ℝ) (Speakers n))
  let C := F.comp (LinearMap.inl ℝ (Fin A.M → ℝ) (Speakers n))
  obtain ⟨i,t,ht,he⟩ := axis_kernel E hd O.S.hn hn
  let u : Speakers n := (O.S.P : ℝ)⁻¹ • t
  have hp : 0 < (O.S.P:ℝ) := by exact_mod_cast O.S.hp
  have hu : F (0,u) = 0 := by
    change E u = 0
    unfold u
    rw [map_smul,ht,smul_zero]
  obtain ⟨T,hT,v,hv,hc⟩ := sparse_reset C hd (A.axis i)
  refine ⟨(A.axis i,u)+(v,0),?_,fun x => ?_⟩
  · rw [show (A.axis i,u)+(v,0) = (A.axis i+v,0)+(0,u) by ext <;> simp,
      map_add,hu,add_zero]
    exact hc
  rw [← add_assoc,add_mul,one_mul]
  refine (dist_triangle _ (A.image (x+(A.axis i,u))) _).trans
    (add_le_add ((A.image_small.bound T _ v hv).trans (by gcongr)) (A.image_push x.1 x.2 i u ?_))
  intro j
  have h : u j * O.S.P = t j := by
    simp only [u,Pi.smul_apply,smul_eq_mul]
    field_simp
  rw [h]
  exact he j

end Stage

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.Split -/

section
noncomputable section
namespace Katznelson.FiniteRotation
open Spin

variable {M n N : ℕ}

def unpair (M n : ℕ) : (Fin (M+n) → ℝ) ≃ₗ[ℝ] (Fin M → ℝ) × Speakers n :=
  (LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv).trans
    (LinearEquiv.sumArrowLequivProdArrow (Fin M) (Fin n) ℝ ℝ)

def dropT (x : Fin N → ℝ) : Fin N → Torus := fun i => (x i : Torus)

theorem drop_add (x y : Fin N → ℝ) : dropT (x+y) = dropT x + dropT y := by
  ext i
  exact AddCircle.coe_add _ _ _

theorem drop_onto : Function.Surjective (dropT (N := N)) := by
  intro y
  have hs : ∀ i, ∃ x : ℝ, (x : Torus) = y i :=
    fun i => QuotientAddGroup.mk_surjective _
  choose x hx using hs
  exact ⟨x,funext hx⟩

theorem drop_near {x y : Fin N → ℝ} {ε : ℝ} (h : dist (dropT y) (dropT x) ≤ ε)
    (i : Fin N) : ∃ j : ℤ, |x i - y i - j| ≤ ε := by
  have hh := (dist_le_pi_dist (dropT x) (dropT y) i).trans ((dist_comm _ _).le.trans h)
  change dist (x i : Torus) (y i : Torus) ≤ ε at hh
  rw [dist_eq_norm,← AddCircle.coe_sub,AddCircle.norm_eq] at hh
  exact ⟨round (x i - y i),by simpa using hh⟩

namespace Stage
variable {m : ℕ} {κ : ℝ} {O : Outer m κ} (A : Stage O n)

def screen (x : Fin (A.M+n) → ℝ) := A.image (unpair A.M n x)

theorem screen_close (x y : Fin (A.M+n) → ℝ) (h : dist (dropT x) (dropT y) ≤ A.budget) :
    dist (A.screen x) (A.screen y) ≤ κ :=
  A.image_close _ _ (fun l => drop_near ((dist_comm _ _).le.trans h) (finSumFinEquiv (Sum.inl l)))
    (fun i => drop_near ((dist_comm _ _).le.trans h) (finSumFinEquiv (Sum.inr i)))

theorem screen_move {d : ℕ} (hk : 0 < κ) (hn : (d:ℝ) < (n:ℝ)*O.S.ν^2)
    (L : Submodule ℝ (Fin (A.M+n) → ℝ))
    (hd : Module.finrank ℝ ((Fin (A.M+n) → ℝ) ⧸ L) ≤ d) :
    ∃ u ∈ L, ∀ x, dist (A.screen (x+u)) (twist m 1 * A.screen x) ≤ ((d:ℝ)+1)*κ := by
  let e := unpair A.M n
  obtain ⟨v,hv,h⟩ := A.repaired hk hn (L.mkQ.comp e.symm.toLinearMap) hd
  refine ⟨e.symm v,(Submodule.Quotient.mk_eq_zero L).mp hv,fun x => ?_⟩
  change dist (A.image (e (x+e.symm v))) (twist m 1 * A.image (e x)) ≤ _
  rw [map_add,e.apply_symm_apply]
  exact h _

end Stage

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.SmoothShift -/

section
noncomputable section
namespace Katznelson.FiniteRotation.Stage
open Spin

variable {m n d : ℕ} {κ : ℝ} {O : Outer m κ} (A : Stage O n)

theorem smooth_shift (hk : 0 < κ) (hk' : κ < 1)
    (hn : (d:ℝ) < (n:ℝ)*O.S.ν^2) :
    ∃ f : (Fin (A.M+n) → Torus) → Spin, Continuous f ∧
      ∀ L : Submodule ℝ (Fin (A.M+n) → ℝ), Module.finrank ℝ ((Fin (A.M+n) → ℝ) ⧸ L) ≤ d →
      ∃ u ∈ L, ∀ x, dist (f (x + dropT u)) (twist m 1 * f x) ≤ ((d:ℝ)+5)*κ := by
  obtain ⟨f,hf,h⟩ := smooth_cover dropT drop_onto A.screen hk' A.budget_pos A.screen_close
  refine ⟨f,hf,fun L hL => ?_⟩
  obtain ⟨u,hu,hw⟩ := A.screen_move hk hn L hL
  refine ⟨u,hu,fun x => ?_⟩
  obtain ⟨v,rfl⟩ := drop_onto x
  rw [← drop_add]
  apply (dist_triangle _ (A.screen (v+u)) _).trans
  apply (add_le_add (h _) (dist_triangle _ (twist m 1 * A.screen v) _)).trans
  rw [spin_left,dist_comm (A.screen v)]
  linarith [hw v,h v]

end Katznelson.FiniteRotation.Stage
end
end

/-! ## Katznelson.TorusRotation -/

section
noncomputable section
namespace Katznelson.FiniteRotation
open Spin

/-- A torus with shifts meeting *every* real subspace of the indicated
codimension, not just rational planes. The uniform margin is explicit. -/
structure OpenRotation (m d : ℕ) (δ : ℝ) where
  N : ℕ
  large : d < N
  f : (Fin N → Torus) → Spin
  cont : Continuous f
  O : Set (Fin N → Torus)
  op : IsOpen O
  hit : ∀ L : Submodule ℝ (Fin N → ℝ), Module.finrank ℝ ((Fin N → ℝ) ⧸ L) ≤ d →
    ∃ u ∈ L, dropT u ∈ O
  act : ∀ w ∈ O, ∀ x, dist (f (x+w)) (rot (root m) * f x) ≤ δ/2

/-- Torus rotations (Lemma 6.1). The tables in this proof are bounded
finite sign tables, and the error estimates are uniform also at chart changes. -/
theorem torus_rotations {m : ℕ} (hm : 2 ≤ m) (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (OpenRotation m d δ) := by
  let κ := min (1/2:ℝ) (δ/4 / ((d:ℝ)+5))
  have hk : 0 < κ := by unfold κ; positivity
  have hk' : κ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hc : ((d:ℝ)+5)*κ ≤ δ/4 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨O⟩ := outer_exists hm hk
  have hp := O.S.hn
  obtain ⟨p,hp'⟩ := exists_nat_gt ((d:ℝ)/O.S.ν^2)
  let n := p+d+1
  have hn : (d:ℝ) < (n:ℝ)*O.S.ν^2 :=
    (div_lt_iff₀ (by positivity)).mp (hp'.trans_le (Nat.cast_le.mpr (by unfold n; omega)))
  obtain ⟨A⟩ := stage_exists O (show 0 < n by unfold n; omega)
  obtain ⟨f,hf,h⟩ := A.smooth_shift hk hk' hn
  obtain ⟨ε,hε,hc'⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (δ/4) (by positivity)
  let Good (w : Fin (A.M+n) → Torus) := ∀ x, dist (f (x+w)) (twist m 1 * f x) ≤ δ/4
  let W := ⋃ w : {w // Good w}, Metric.ball w.val ε
  refine ⟨⟨A.M+n,by unfold n; omega,f,hf,W,isOpen_iUnion fun _ => Metric.isOpen_ball,
    fun L hL => ?_,fun w hw x => ?_⟩⟩
  · obtain ⟨u,hu,he⟩ := h L hL
    exact ⟨u,hu,Set.mem_iUnion.mpr ⟨⟨dropT u,fun x => (he x).trans hc⟩,Metric.mem_ball_self hε⟩⟩
  obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hw
  have ha : dist (x+w) (x+v.val) < ε := by rw [dist_add_left]; exact hv
  have hb : dist (f (x+v.val)) (rot (root m) * f x) ≤ δ/4 := by
    simpa using v.property x
  exact (dist_triangle _ (f (x+v.val)) _).trans
    ((add_le_add (hc' ha).le hb).trans (by linarith))

end Katznelson.FiniteRotation
end
end

/-! ## Katznelson.GridApprox -/

section
noncomputable section
namespace Katznelson.FiniteRotation
open Metric

variable {N : ℕ}

theorem grid_approx (θ : Fin N → Torus) (U : Set (Fin N → Torus)) (hop : IsOpen U)
    (hθ : θ ∈ U) {T : ℕ} (hT : 0 < T) (B : ℕ) :
    ∃ Q : ℕ, B < Q ∧ T ∣ Q ∧ ∃ a ∈ U, (Q:ℤ) • a = 0 := by
  obtain ⟨ρ,hρ,hu⟩ := Metric.isOpen_iff.mp hop _ hθ
  obtain ⟨L,hL⟩ := exists_nat_gt (1/ρ)
  let Q := T*(L+B+1)
  have hq : L+B+1 ≤ Q := Nat.le_mul_of_pos_left _ hT
  have hp : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hv : 1 / (Q:ℝ) < ρ := by
    rw [div_lt_iff₀ hp,mul_comm,← div_lt_iff₀ hρ]
    exact hL.trans_le (Nat.cast_le.mpr (by omega))
  obtain ⟨x,rfl⟩ := drop_onto θ
  let z (i : Fin N) := round (x i * (Q:ℝ))
  let v (i : Fin N) := (z i : ℝ) / Q
  refine ⟨Q,by omega,dvd_mul_right _ _,dropT v,hu ?_,?_⟩
  · apply Metric.mem_ball.mpr
    rw [dist_comm]
    apply lt_of_le_of_lt _ hv
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    change dist (x i : Torus) (v i : Torus) ≤ _
    rw [dist_eq_norm,← AddCircle.coe_sub,UnitAddCircle.norm_eq]
    apply (round_le _ 0).trans
    rw [Int.cast_zero,sub_zero,le_div_iff₀ hp,← abs_of_pos hp,← abs_mul,sub_mul]
    unfold v
    rw [div_mul_cancel₀ _ hp.ne']
    exact (abs_sub_round _).trans (by norm_num)
  rw [natCast_zsmul]
  funext i
  change Q • (v i : Torus) = 0
  unfold v
  rw [← AddCircle.coe_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']
  exact (AddCircle.coe_eq_zero_iff _).2 ⟨z i,by simp⟩

/-- Preserve a finite list of successful open shifts while closing the orbit. -/
theorem close_grid (θ : Fin N → Torus) {O : Set (Fin N → Torus)} (hop : IsOpen O)
    {S : Set ℕ} {B : ℕ} (hS : ∀ d ∈ S, d ≤ B ∧ d • θ ∈ O)
    {ρ : ℝ} (hθ : ‖θ‖ < ρ) {T : ℕ} (hT : 0 < T) :
    ∃ Q : ℕ, B < Q ∧ T ∣ Q ∧ ∃ a : Fin N → Torus, ‖a‖ < ρ ∧
      (Q:ℤ) • a = 0 ∧ ∀ d ∈ S, d • a ∈ O := by
  have hs : S.Finite := (Set.finite_Iic B).subset (fun _ hd => (hS _ hd).1)
  let : Fintype S := hs.fintype
  let U := {x : Fin N → Torus | ‖x‖ < ρ} ∩
    ⋂ d : S, (fun x : Fin N → Torus => d.val • x) ⁻¹' O
  have hU : IsOpen U := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_iInter_of_finite fun d => hop.preimage (continuous_const_smul _))
  obtain ⟨Q,hq,ht,a,⟨ha,hh⟩,he⟩ := grid_approx θ U hU
    ⟨hθ,Set.mem_iInter.mpr fun d => (hS d d.property).2⟩ hT B
  exact ⟨Q,hq,ht,a,ha,he,fun d hd => Set.mem_iInter.mp hh ⟨d,hd⟩⟩

end Katznelson.FiniteRotation
end
end

/-! ## NilBohr.Definitions -/

/-!
# Definitions for Alweiss--Farhangi, arXiv:2610.16605v4

These definitions use positive starting points and positive common differences.
The syntactic degree of a special generalized polynomial is the sum of its
positive exponents, including when one of its real coefficients is zero.

`PolychromaticApproximation` is the *statement* of Theorem 1.9, not an axiom.
`MainTheorem.polychromaticApproximation` proves it. The consequences file
keeps the deductions modular, and `Theorems.lean` discharges their hypotheses.
-/

section

noncomputable section

namespace NilBohr

/-- Distance to the nearest integer; mathlib's `round` breaks ties upward. -/
def integerDistance (x : ℝ) : ℝ := |x - (round x : ℝ)|

/-- A nonempty special generalized polynomial expression. -/
inductive SpecialGP where
  | atom (coefficient : ℝ) (weight : ℕ) (positive : 0 < weight)
  | nest (coefficient : ℝ) (weight : ℕ) (positive : 0 < weight)
      (tail : SpecialGP)

namespace SpecialGP

/-- The degree attached to the expression, not the minimal degree of its function. -/
def degree : SpecialGP → ℕ
  | atom _ w _ => w
  | nest _ w _ tail => w + tail.degree

/-- Evaluate the nested expression with nearest-integer rounding, ties upward. -/
def eval : SpecialGP → ℝ → ℝ
  | atom a w _, t => a * t ^ w
  | nest a w _ tail, t => a * t ^ w * (round (tail.eval t) : ℝ)

theorem degree_pos (P : SpecialGP) : 0 < P.degree := by
  cases P with
  | atom a w hw => exact hw
  | nest a w hw tail => exact Nat.add_pos_left hw tail.degree

/-- Multiplication of the outermost coefficient only. -/
def scale (q : ℝ) : SpecialGP → SpecialGP
  | atom a w hw => atom (q * a) w hw
  | nest a w hw tail => nest (q * a) w hw tail

@[simp] theorem degree_scale (q : ℝ) (P : SpecialGP) :
    (P.scale q).degree = P.degree := by
  cases P <;> rfl

@[simp] theorem eval_scale (q : ℝ) (P : SpecialGP) (t : ℝ) :
    (P.scale q).eval t = q * P.eval t := by
  cases P <;> simp only [scale, eval] <;> ring

end SpecialGP

/-- The indicated progression does not sample every color. -/
def OmitsColor {r : ℕ} (c : ℕ → Fin r) (a d k : ℕ) : Prop :=
  ∃ e : Fin r, ∀ j : ℕ, j < k → c (a + j * d) ≠ e

/-- Definition 1.2 with two colors and with positive differences. -/
def TwoLarge (S : Set ℕ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ c : ℕ → Fin 2,
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
      ∀ j : ℕ, j < k → c (a + j * d) = c a

/-- The special-generalized-polynomial formulation of nil-Bohr recurrence
in Definition 1.6. This definition does not assert the external nilmanifold
characterization of Huang--Shao--Ye. -/
def NilBohrRecurrent (S : Set ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ P : Fin m → SpecialGP,
    ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 0 < d ∧ d ∈ S ∧
      ∀ i : Fin m, integerDistance ((P i).eval (d : ℝ)) < ε

/-- Exact quantifier order of Theorem 1.9. In particular, `C` and `k₀` are
chosen before the coefficients, and the coloring is chosen before `k`.
The proposition is proved in `MainTheorem.lean`; defining it here does not
postulate it as an axiom. -/
def PolychromaticApproximation : Prop :=
  ∀ r m D : ℕ, 2 ≤ r → 0 < m → 0 < D →
    ∃ C : ℝ, 0 < C ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ P : Fin m → SpecialGP, (∀ i, (P i).degree ≤ D) →
        ∃ c : ℕ → Fin r,
          ∀ a d k : ℕ, 0 < a → 0 < d → k₀ ≤ k →
            OmitsColor c a d k →
              ∀ i : Fin m,
                integerDistance ((P i).eval (d : ℝ)) ≤ C / (k : ℝ) ^ (P i).degree

/-- Statement of Lemma 5.1: the approximation constant can be prescribed,
with a threshold still uniform in the coefficients. -/
def ArbitrarilySmallPolychromaticApproximation : Prop :=
  ∀ r m D : ℕ, 2 ≤ r → 0 < m → 0 < D →
    ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ P : Fin m → SpecialGP, (∀ i, (P i).degree ≤ D) →
        ∃ c : ℕ → Fin r,
          ∀ a d k : ℕ, 0 < a → 0 < d → k₀ ≤ k →
            OmitsColor c a d k →
              ∀ i : Fin m,
                integerDistance ((P i).eval (d : ℝ)) ≤ ε / (k : ℝ) ^ (P i).degree

/-- No nonconstant positive-start `k`-term progression is contained in `A`. -/
def APFree (A : Finset ℕ) (k : ℕ) : Prop :=
  ∀ a d : ℕ, 0 < a → 0 < d →
    (∀ j : ℕ, j < k → a + j * d ∈ A) → False

/-- The restricted progression-free property in (1.3). -/
def RestrictedAPFree (A : Finset ℕ) (B : Set ℕ) (k : ℕ) : Prop :=
  ∀ a d : ℕ, 0 < a → 0 < d → d ∈ B →
    (∀ j : ℕ, j < k → a + j * d ∈ A) → False

/-- The exact coloring implication used in the finite deletion argument. -/
def ColoringFor {r : ℕ} (c : ℕ → Fin r) (B : Set ℕ) (k : ℕ) : Prop :=
  ∀ a d : ℕ, 0 < a → 0 < d → OmitsColor c a d k → d ∈ B

/-- The finite extremal number `r_k(Ω)` from (1.2). -/
def extremalNumber (Ω : Finset ℕ) (k : ℕ) : ℕ := by
  classical
  exact (Ω.powerset.filter fun A => APFree A k).sup Finset.card

/-- The restricted finite extremal number `r_k(Ω;B)` from (1.3). -/
def restrictedExtremalNumber (Ω : Finset ℕ) (B : Set ℕ) (k : ℕ) : ℕ := by
  classical
  exact (Ω.powerset.filter fun A => RestrictedAPFree A B k).sup Finset.card

/-- The shrinking neighborhood `B_k(c)` in Corollary 1.11. -/
def approximationNeighborhood {m : ℕ} (P : Fin m → SpecialGP)
    (c : ℝ) (k : ℕ) : Set ℕ :=
  {d | 0 < d ∧ ∀ i, integerDistance ((P i).eval (d : ℝ)) ≤
    c / (k : ℝ) ^ (P i).degree}

/-- The epsilon--unbounded-subsequence definition of upper density at least
`δ`, using counts in the positive interval `{1,...,N}`. This formulation
avoids assigning a value to a `limsup` of an unbounded or empty sequence. -/
def UpperDensityAtLeast (A : Set ℕ) (δ : ℝ) : Prop := by
  classical
  exact ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ,
    ∃ N : ℕ, N₀ ≤ N ∧ 0 < N ∧
      δ - ε ≤ ((Finset.Icc 1 N).filter fun n => n ∈ A).card / (N : ℝ)

/-- The fixed-density Szemeredi-largeness used in Theorem 1.8. -/
def DensityLarge (S : Set ℕ) (δ : ℝ) : Prop :=
  ∀ A : Set ℕ, UpperDensityAtLeast A δ → ∀ k : ℕ, 2 ≤ k →
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
      ∀ j : ℕ, j < k → a + j * d ∈ A

end NilBohr
end
end

/-! ## NilBohr.QuantitativeBohrEnergy -/

/-!
# Quantitative geometry of the torus shell energy

The elementary estimates here retain the dependence on the number of
frequencies. They are independent of the compactness arguments used for
general polynomial curves.
-/

section
noncomputable section

namespace NilBohr.QuantitativeBohr

open scoped BigOperators

theorem integerDistance_nonneg (x : ℝ) : 0 ≤ integerDistance x := abs_nonneg _

theorem integerDistance_le_half (x : ℝ) : integerDistance x ≤ 1 / 2 := abs_sub_round x

theorem integerDistance_le_abs (x : ℝ) : integerDistance x ≤ |x| := by
  simpa [integerDistance] using round_le x (0 : ℤ)

theorem integerDistance_add_int (x : ℝ) (z : ℤ) :
    integerDistance (x + z) = integerDistance x := by
  unfold integerDistance
  rw [round_add_intCast, Int.cast_add]
  congr 1
  ring

theorem integerDistance_triangle (x y : ℝ) :
    integerDistance x ≤ |x - y| + integerDistance y := by
  calc
    integerDistance x ≤ |x - (round y : ℝ)| := round_le x (round y)
    _ = |(x - y) + (y - (round y : ℝ))| := by congr 1; ring
    _ ≤ |x - y| + integerDistance y := abs_add_le _ _

theorem integerDistance_lipschitz (x y : ℝ) :
    |integerDistance x - integerDistance y| ≤ |x - y| := by
  have hxy := integerDistance_triangle x y
  have hyx := integerDistance_triangle y x
  rw [abs_sub_comm y x] at hyx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem squared_integerDistance_lipschitz (x y : ℝ) :
    |integerDistance x ^ 2 - integerDistance y ^ 2| ≤ |x - y| := by
  have hx0 := integerDistance_nonneg x
  have hy0 := integerDistance_nonneg y
  have hx := integerDistance_le_half x
  have hy := integerDistance_le_half y
  have heq : integerDistance x ^ 2 - integerDistance y ^ 2 =
      (integerDistance x - integerDistance y) * (integerDistance x + integerDistance y) := by ring
  rw [heq, abs_mul, abs_of_nonneg (add_nonneg hx0 hy0)]
  calc
    |integerDistance x - integerDistance y| * (integerDistance x + integerDistance y) ≤
        |x - y| * (integerDistance x + integerDistance y) :=
      mul_le_mul_of_nonneg_right (integerDistance_lipschitz x y) (add_nonneg hx0 hy0)
    _ ≤ |x - y| := mul_le_of_le_one_right (abs_nonneg _) (by linarith)

def energy {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i, integerDistance (x i) ^ 2

def speed {d : ℕ} (v : Fin d → ℝ) : ℝ := ∑ i, |v i|

def curveEnergy {d : ℕ} (x v : Fin d → ℝ) (t : ℝ) : ℝ :=
  energy (fun i => x i + t * v i)

theorem speed_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ speed v :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem abs_le_speed {d : ℕ} (v : Fin d → ℝ) (i : Fin d) : |v i| ≤ speed v :=
  Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)

theorem speed_sq_le {d : ℕ} (v : Fin d → ℝ) :
    speed v ^ 2 ≤ (d : ℝ) * ∑ i, v i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
    (fun _ => (1 : ℝ)) (fun i => |v i|)
  simpa [speed, sq_abs] using h

theorem energy_add_int {d : ℕ} (x : Fin d → ℝ) (z : Fin d → ℤ) :
    energy (fun i => x i + z i) = energy x := by
  simp only [energy, integerDistance_add_int]

theorem curveEnergy_lipschitz {d : ℕ} (x v : Fin d → ℝ) (s t : ℝ) :
    |curveEnergy x v t - curveEnergy x v s| ≤ |t - s| * speed v := by
  unfold curveEnergy energy speed
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i, (integerDistance (x i + t * v i) ^ 2 - integerDistance (x i + s * v i) ^ 2)| ≤
        ∑ i, |integerDistance (x i + t * v i) ^ 2 - integerDistance (x i + s * v i) ^ 2| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |t - s| * |v i| := by
      apply Finset.sum_le_sum
      intro i hi
      have h := squared_integerDistance_lipschitz (x i + t * v i) (x i + s * v i)
      have heq : x i + t * v i - (x i + s * v i) = (t - s) * v i := by ring
      simpa only [heq, abs_mul] using h
    _ = |t - s| * ∑ i, |v i| := (Finset.mul_sum _ _ _).symm

theorem round_monotone_real : Monotone (round : ℝ → ℤ) := by
  intro x y hxy
  simp only [round_eq]
  exact Int.floor_mono (by linarith)

theorem round_difference_bound (x y : ℝ) :
    |(round y : ℝ) - (round x : ℝ)| ≤ |y - x| + 1 := by
  have hx := abs_sub_round x
  have hy := abs_sub_round y
  have hdecomp : (round y : ℝ) - (round x : ℝ) =
      ((round y : ℝ) - y) + (y - x) + (x - (round x : ℝ)) := by ring
  rw [hdecomp]
  calc
    |((round y : ℝ) - y) + (y - x) + (x - (round x : ℝ))| ≤
        |(round y : ℝ) - y| + |y - x| + |x - (round x : ℝ)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ |y - x| + 1 := by rw [abs_sub_comm (round y : ℝ) y]; linarith

/-- Rounding a real affine sequence has total variation at most its
Euclidean displacement plus one; the bound does not grow with the sample count. -/
theorem sum_round_increments_le (x u : ℝ) (N : ℕ) :
    (∑ j ∈ Finset.range N,
      |(round (x + (j + 1 : ℕ) * u) : ℝ) - (round (x + (j : ℝ) * u) : ℝ)|) ≤
      (N : ℝ) * |u| + 1 := by
  let f : ℕ → ℝ := fun j => (round (x + (j : ℝ) * u) : ℝ)
  have hend : |f N - f 0| ≤ (N : ℝ) * |u| + 1 := by
    have h := round_difference_bound x (x + (N : ℝ) * u)
    simpa [f, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] using h
  change (∑ j ∈ Finset.range N, |f (j + 1) - f j|) ≤ _
  by_cases hu : 0 ≤ u
  · have hf : Monotone f := by
      intro a b hab
      apply Int.cast_le.mpr
      apply round_monotone_real
      have hmul := mul_le_mul_of_nonneg_right
        (show (a : ℝ) ≤ b by exact_mod_cast hab) hu
      linarith
    have hsum : (∑ j ∈ Finset.range N, |f (j + 1) - f j|) = f N - f 0 := by
      simp_rw [abs_of_nonneg (sub_nonneg.mpr (hf (Nat.le_succ _)))]
      exact Finset.sum_range_sub f N
    rw [hsum]
    exact (le_abs_self _).trans hend
  · have hf : Antitone f := by
      intro a b hab
      apply Int.cast_le.mpr
      apply round_monotone_real
      have hmul := mul_le_mul_of_nonpos_right
        (show (a : ℝ) ≤ b by exact_mod_cast hab) (le_of_not_ge hu)
      linarith
    have hsum : (∑ j ∈ Finset.range N, |f (j + 1) - f j|) = -(f N - f 0) := by
      simp_rw [abs_of_nonpos (sub_nonpos.mpr (hf (Nat.le_succ _)))]
      rw [Finset.sum_neg_distrib, Finset.sum_range_sub]
    rw [hsum]
    exact (neg_le_abs _).trans hend

/-- If the number of mesh cells exceeds the total possible rounded-coordinate
variation, one cell has identical rounded coordinates at both endpoints. -/
theorem exists_constant_round_cell {d : ℕ} (x v : Fin d → ℝ)
    (N : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hcount : (N : ℝ) * δ * speed v + d < N) :
    ∃ j : ℕ, j < N ∧ ∀ i,
      round (x i + ((j + 1 : ℕ) : ℝ) * δ * v i) =
        round (x i + (j : ℝ) * δ * v i) := by
  classical
  let jump : ℕ → Fin d → ℝ := fun j i =>
    |(round (x i + ((j + 1 : ℕ) : ℝ) * δ * v i) : ℝ) -
      (round (x i + (j : ℝ) * δ * v i) : ℝ)|
  have htotal : (∑ j ∈ Finset.range N, ∑ i, jump j i) ≤
      (N : ℝ) * δ * speed v + d := by
    rw [Finset.sum_comm]
    calc
      (∑ i, ∑ j ∈ Finset.range N, jump j i) ≤
          ∑ i : Fin d, ((N : ℝ) * |δ * v i| + 1) := by
        apply Finset.sum_le_sum
        intro i hi
        simpa only [jump, mul_assoc] using sum_round_increments_le (x i) (δ * v i) N
      _ = (N : ℝ) * δ * speed v + d := by
        simp_rw [abs_mul, abs_of_nonneg hδ]
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [← Finset.mul_sum]
        simp only [speed, Finset.mul_sum, mul_assoc]
  by_contra! h
  have hlower : (N : ℝ) ≤ ∑ j ∈ Finset.range N, ∑ i, jump j i := by
    calc
      (N : ℝ) = ∑ _j ∈ Finset.range N, (1 : ℝ) := by simp
      _ ≤ ∑ j ∈ Finset.range N, ∑ i, jump j i := by
        apply Finset.sum_le_sum
        intro j hj
        obtain ⟨i, hi⟩ := h j (Finset.mem_range.mp hj)
        have hone : (1 : ℝ) ≤ jump j i := by
          have hne : round (x i + ((j + 1 : ℕ) : ℝ) * δ * v i) -
              round (x i + (j : ℝ) * δ * v i) ≠ 0 := sub_ne_zero.mpr hi
          have hpos := abs_pos.mpr hne
          have hz : (1 : ℤ) ≤ |round (x i + ((j + 1 : ℕ) : ℝ) * δ * v i) -
              round (x i + (j : ℝ) * δ * v i)| := by omega
          dsimp [jump]
          exact_mod_cast hz
        exact hone.trans (Finset.single_le_sum (fun i _ => abs_nonneg _) (Finset.mem_univ i))
  linarith

/-- A nonstationary torus line has a boundary-free interval of duration
`1/(4*speed)` before time `2*d/speed`. -/
theorem exists_long_constant_round_cell {d : ℕ} (hd : 0 < d)
    (x v : Fin d → ℝ) (hv : 0 < speed v) :
    ∃ j : ℕ, j < 8 * d ∧ ∀ i,
      round (x i + ((j + 1 : ℕ) : ℝ) * (1 / (4 * speed v)) * v i) =
        round (x i + (j : ℝ) * (1 / (4 * speed v)) * v i) := by
  apply exists_constant_round_cell x v (8 * d) (1 / (4 * speed v)) (by positivity)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have heq : ((8 * d : ℕ) : ℝ) * (1 / (4 * speed v)) * speed v = 2 * d := by
    push_cast
    field_simp
    ring
  rw [heq]
  push_cast
  linarith

theorem round_affine_constant_between (x v s t : ℝ) (_hst : s ≤ t)
    (heq : round (x + t * v) = round (x + s * v))
    (u : ℝ) (hu : u ∈ Set.Icc s t) :
    round (x + u * v) = round (x + s * v) := by
  by_cases hv : 0 ≤ v
  · have hlo : round (x + s * v) ≤ round (x + u * v) := by
      apply round_monotone_real
      nlinarith [mul_le_mul_of_nonneg_right hu.1 hv]
    have hhi : round (x + u * v) ≤ round (x + t * v) := by
      apply round_monotone_real
      nlinarith [mul_le_mul_of_nonneg_right hu.2 hv]
    omega
  · have hlo : round (x + t * v) ≤ round (x + u * v) := by
      apply round_monotone_real
      nlinarith [mul_le_mul_of_nonpos_right hu.2 (le_of_not_ge hv)]
    have hhi : round (x + u * v) ≤ round (x + s * v) := by
      apply round_monotone_real
      nlinarith [mul_le_mul_of_nonpos_right hu.1 (le_of_not_ge hv)]
    omega

/-- On a boundary-free cell the torus energy has exactly the Euclidean
quadratic second difference. -/
theorem curveEnergy_second_difference {d : ℕ} (x v : Fin d → ℝ)
    (s t : ℝ) (hst : s ≤ t)
    (heq : ∀ i, round (x i + t * v i) = round (x i + s * v i)) :
    curveEnergy x v s + curveEnergy x v t - 2 * curveEnergy x v ((s + t) / 2) =
      (t - s) ^ 2 / 2 * ∑ i, v i ^ 2 := by
  unfold curveEnergy energy integerDistance
  simp only [sq_abs]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hm := round_affine_constant_between (x i) (v i) s t hst (heq i)
    ((s + t) / 2) (by constructor <;> linarith)
  rw [heq i, hm]
  ring

/-- An explicit torus-line oscillation bound: a nonstationary line cannot
remain within `1/(256*d)` of a single energy level throughout time
`[0, 2*d/speed]`. This is the quantitative geometric step in Section 2. -/
theorem not_confined_curveEnergy {d : ℕ} (hd : 0 < d)
    (x v : Fin d → ℝ) (hv : 0 < speed v) (A : ℝ) :
    ¬ (∀ t ∈ Set.Icc (0 : ℝ) (2 * d / speed v),
      |curveEnergy x v t - A| ≤ 1 / (256 * d)) := by
  intro hconf
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  let δ : ℝ := 1 / (4 * speed v)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨j, hj, hjround⟩ := exists_long_constant_round_cell hd x v hv
  let s : ℝ := (j : ℝ) * δ
  let t : ℝ := ((j + 1 : ℕ) : ℝ) * δ
  have hst : s ≤ t := by dsimp [s, t]; push_cast; nlinarith
  have hs0 : 0 ≤ s := mul_nonneg (Nat.cast_nonneg j) hδ.le
  have ht0 : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) hδ.le
  have htT : t ≤ 2 * d / speed v := by
    calc
      t ≤ ((8 * d : ℕ) : ℝ) * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show j + 1 ≤ 8 * d by omega)) hδ.le
      _ = 2 * d / speed v := by dsimp [δ]; push_cast; ring
  have hsT : s ≤ 2 * d / speed v := hst.trans htT
  have hm0 : 0 ≤ (s + t) / 2 := by positivity
  have hmT : (s + t) / 2 ≤ 2 * d / speed v := by linarith
  have hs := abs_le.mp (hconf s ⟨hs0, hsT⟩)
  have ht := abs_le.mp (hconf t ⟨ht0, htT⟩)
  have hm := abs_le.mp (hconf ((s + t) / 2) ⟨hm0, hmT⟩)
  have hdiff : t - s = δ := by dsimp [t, s]; push_cast; ring
  have heq := curveEnergy_second_difference x v s t hst hjround
  rw [hdiff] at heq
  have hupper : δ ^ 2 / 2 * (∑ i, v i ^ 2) ≤ 4 * (1 / (256 * d)) := by linarith
  have hcs := speed_sq_le v
  have hform : δ ^ 2 / 2 * (∑ i, v i ^ 2) = (∑ i, v i ^ 2) / (32 * speed v ^ 2) := by
    dsimp [δ]
    field_simp
    ring
  have hlower : 1 / (32 * d) ≤ δ ^ 2 / 2 * (∑ i, v i ^ 2) := by
    rw [hform]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  have hstrict : 4 * (1 / (256 * (d : ℝ))) < 1 / (32 * d) := by
    calc
      4 * (1 / (256 * (d : ℝ))) = (1 / 64 : ℝ) / d := by ring
      _ < (1 / 32 : ℝ) / d := div_lt_div_of_pos_right (by norm_num) hdR
      _ = 1 / (32 * d) := by ring
  linarith

end NilBohr.QuantitativeBohr
end
end

/-! ## NilBohr.Alweiss -/

/-!
# A binary obstruction on the phase set of Alweiss

This file gives a direct proof of the coloring obstruction using squared
circle distances. The recurrence property needed for this construction
is isolated here and proved in the subsequent modules using circle towers.
-/

section
noncomputable section
namespace NilBohr.Alweiss

open Filter Topology QuantitativeBohr

/-- Phase restrictions sufficient for the binary obstruction. All finite
partial sums are bounded, so the definition does not depend on the value
of an infinite sum in a nonsummable case. -/
def PhaseSet (α : ℕ → ℝ) : Set ℕ :=
  {d | 0 < d ∧ ∃ (i : ℕ) (z : ℕ → ℤ) (w : ℕ → ℝ),
    (∀ j, (d : ℝ) * α j = w j + (z j : ℝ)) ∧
    |w i + 1 / 100| ≤ 1 / 1000000 ∧
    (∀ j, j ≠ i → |w j| ≤ 1 / 1000000) ∧
    ∀ s : Finset ℕ, ∑ j ∈ s, |w j| ≤ 1 / 32}

/-- The recurrence part of the construction, separated from the coloring. -/
def RecurrenceInput : Prop :=
  ∃ α : ℕ → ℝ, Summable α ∧ NilBohrRecurrent (PhaseSet α)

/-- The energy of a frequency family at an integer time. -/
def value (α : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' j, integerDistance ((n : ℝ) * α j) ^ 2

/-- The two colors of consecutive energy bands of width 1/10. -/
def color (α : ℕ → ℝ) (n : ℕ) : Fin 2 :=
  ⟨(⌊10 * value α n⌋ % 2).toNat, by omega⟩

theorem value_converges {α : ℕ → ℝ} (hα : Summable α) (n : ℕ) :
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, integerDistance ((n : ℝ) * α j) ^ 2)
      atTop (𝓝 (value α n)) := by
  have h : Summable (fun j => integerDistance ((n : ℝ) * α j) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (hα.mul_left (n : ℝ)).abs
    intro j
    have h₁ := integerDistance_le_half ((n : ℝ) * α j)
    have h₂ := integerDistance_nonneg ((n : ℝ) * α j)
    have h₃ := integerDistance_le_abs ((n : ℝ) * α j)
    nlinarith
  exact h.hasSum.tendsto_sum_nat

theorem phase_shift (a d t : ℕ) (β w : ℝ) (z : ℤ)
    (h : (d : ℝ) * β = w + z) :
    integerDistance (((a + t * d : ℕ) : ℝ) * β) =
      integerDistance ((a : ℝ) * β + (t : ℝ) * w) := by
  rw [show ((a + t * d : ℕ) : ℝ) * β =
      ((a : ℝ) * β + (t : ℝ) * w) + (((t : ℤ) * z : ℤ) : ℝ) by
        push_cast
        linear_combination (t : ℝ) * h]
  exact integerDistance_add_int _ _

theorem consecutive {α : ℕ → ℝ} (hα : Summable α) {d : ℕ}
    (hd : d ∈ PhaseSet α) (a : ℕ) :
    |value α (a + d) - value α a| ≤ 1 / 32 := by
  obtain ⟨_, _, z, w, h, _, _, hsum⟩ := hd
  apply le_of_tendsto ((value_converges hα (a + d)).sub (value_converges hα a)).abs
  filter_upwards with N
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum ?_).trans (hsum (Finset.range N)))
  intro j _
  have hshift := phase_shift a d 1 (α j) (w j) (z j) (h j)
  simp only [Nat.cast_one, one_mul] at hshift
  rw [hshift]
  simpa only [add_sub_cancel_left] using
    squared_integerDistance_lipschitz ((a : ℝ) * α j + w j) ((a : ℝ) * α j)

theorem equal_band {α : ℕ → ℝ} (hα : Summable α) {d : ℕ}
    (hd : d ∈ PhaseSet α) (a : ℕ) (hc : color α (a + d) = color α a) :
    ⌊10 * value α (a + d)⌋ = ⌊10 * value α a⌋ := by
  have h := abs_le.mp (consecutive hα hd a)
  have hup : ⌊10 * value α (a + d)⌋ < ⌊10 * value α a⌋ + 2 := by
    apply Int.cast_lt (R := ℝ) |>.mp
    push_cast
    linarith [Int.floor_le (10 * value α (a + d)), Int.lt_floor_add_one (10 * value α a)]
  have hdwn : ⌊10 * value α a⌋ < ⌊10 * value α (a + d)⌋ + 2 := by
    apply Int.cast_lt (R := ℝ) |>.mp
    push_cast
    linarith [Int.floor_le (10 * value α a), Int.lt_floor_add_one (10 * value α (a + d))]
  have hp := congrArg Fin.val hc
  simp only [color] at hp
  omega

/-- Squared distance to the integer lattice is the lower envelope of the
quadratics centered at integers, hence has this upper second difference. -/
theorem curvature (x w : ℝ) :
    integerDistance x ^ 2 - 2 * integerDistance (x + 50 * w) ^ 2 +
      integerDistance (x + 100 * w) ^ 2 ≤ 5000 * w ^ 2 := by
  let z := round (x + 50 * w)
  have h₁ : integerDistance x ^ 2 ≤ (x - (z : ℝ)) ^ 2 := by
    simpa only [integerDistance, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (round_le x z) 2
  have h₂ : integerDistance (x + 100 * w) ^ 2 ≤ (x + 100 * w - (z : ℝ)) ^ 2 := by
    simpa only [integerDistance, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (round_le (x + 100 * w) z) 2
  have hm : integerDistance (x + 50 * w) ^ 2 = (x + 50 * w - (z : ℝ)) ^ 2 :=
    sq_abs _
  rw [hm]
  linarith

/-- As the distinguished coordinate goes round the circle, three samples
fifty steps apart are near an integer, a half-integer and an integer. -/
theorem distinguished (x w : ℝ) (hw : |w + 1 / 100| ≤ 1 / 1000000) :
    ∃ t : ℕ, t < 100 ∧
      integerDistance (x + t * w) ^ 2 -
        2 * integerDistance (x + (t + 50 : ℝ) * w) ^ 2 +
        integerDistance (x + (t + 100 : ℝ) * w) ^ 2 ≤ -(2 / 5) := by
  let t := ⌊100 * Int.fract x⌋₊
  have ht : (t : ℝ) ≤ 100 * Int.fract x :=
    Nat.floor_le (mul_nonneg (by norm_num) (Int.fract_nonneg _))
  have ht' : 100 * Int.fract x < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hl : (t : ℝ) < 100 := by linarith [Int.fract_lt_one x]
  refine ⟨t, by exact_mod_cast hl, ?_⟩
  have hw' := abs_le.mp hw
  have htw : |(t : ℝ) * (w + 1 / 100)| ≤ 100 / 1000000 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul hl.le hw (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have htw' := abs_le.mp htw
  have ha : |Int.fract x + t * w - 0| ≤ 1 / 50 := by
    apply abs_le.mpr
    constructor <;> linarith
  have hb : |Int.fract x + (t + 50 : ℝ) * w - (-(1 / 2))| ≤ 1 / 50 := by
    apply abs_le.mpr
    constructor <;> linarith
  have hc : |Int.fract x + (t + 100 : ℝ) * w - (-1)| ≤ 1 / 50 := by
    apply abs_le.mpr
    constructor <;> linarith
  have ha' := (squared_integerDistance_lipschitz _ _).trans ha
  have hb' := (squared_integerDistance_lipschitz _ _).trans hb
  have hc' := (squared_integerDistance_lipschitz _ _).trans hc
  have h0 : integerDistance 0 = 0 := by norm_num [integerDistance]
  have h1 : integerDistance (-1) = 0 := by norm_num [integerDistance]
  have hh : integerDistance (-(1 / 2)) = 1 / 2 := by
    norm_num [integerDistance, round_eq, show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num]
  rw [h0] at ha'
  rw [hh] at hb'
  rw [h1] at hc'
  have hshift (v : ℝ) : integerDistance (x + v) = integerDistance (Int.fract x + v) := by
    rw [show x + v = Int.fract x + v + (⌊x⌋ : ℝ) by linarith [Int.fract_add_floor x]]
    exact integerDistance_add_int _ _
  rw [hshift, hshift, hshift]
  linarith [(abs_le.mp ha').2, (abs_le.mp hb').1, (abs_le.mp hc').2]

/-- An upper bound for the contribution of all the small phases. -/
theorem small_curvature (x w : ℝ) (hw : |w| ≤ 1 / 1000000) :
    integerDistance x ^ 2 - 2 * integerDistance (x + 50 * w) ^ 2 +
      integerDistance (x + 100 * w) ^ 2 ≤ |w| := by
  apply (curvature x w).trans
  nlinarith [mul_le_mul_of_nonneg_right hw (abs_nonneg w), abs_nonneg w, sq_abs w]

theorem negative_second_difference {α : ℕ → ℝ} (hα : Summable α) {d : ℕ}
    (hd : d ∈ PhaseSet α) (a : ℕ) :
    ∃ t : ℕ, t < 100 ∧
      value α (a + t * d) - 2 * value α (a + (t + 50) * d) +
        value α (a + (t + 100) * d) ≤ -(1 / 3) := by
  obtain ⟨_, i, z, w, h, hi, hsmall, hsum⟩ := hd
  obtain ⟨t, ht, hbig⟩ := distinguished ((a : ℝ) * α i) (w i) hi
  refine ⟨t, ht, ?_⟩
  apply le_of_tendsto (((value_converges hα (a + t * d)).sub
    ((value_converges hα (a + (t + 50) * d)).const_mul (2 : ℝ))).add
      (value_converges hα (a + (t + 100) * d)))
  filter_upwards [eventually_gt_atTop i] with N hN
  have hin : i ∈ Finset.range N := Finset.mem_range.mpr hN
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  let f := fun j : ℕ =>
    integerDistance (((a + t * d : ℕ) : ℝ) * α j) ^ 2 -
    2 * integerDistance (((a + (t + 50) * d : ℕ) : ℝ) * α j) ^ 2 +
    integerDistance (((a + (t + 100) * d : ℕ) : ℝ) * α j) ^ 2
  change ∑ j ∈ Finset.range N, f j ≤ _
  have hf (j : ℕ) :
      f j = integerDistance ((a : ℝ) * α j + t * w j) ^ 2 -
        2 * integerDistance ((a : ℝ) * α j + (t + 50 : ℝ) * w j) ^ 2 +
        integerDistance ((a : ℝ) * α j + (t + 100 : ℝ) * w j) ^ 2 := by
    unfold f
    rw [phase_shift a d t _ _ _ (h j), phase_shift a d (t + 50) _ _ _ (h j),
      phase_shift a d (t + 100) _ _ _ (h j)]
    push_cast
    rfl
  have hrest : ∑ j ∈ (Finset.range N).erase i, f j ≤ 1 / 32 := by
    refine (Finset.sum_le_sum ?_).trans (hsum ((Finset.range N).erase i))
    intro j hj
    rw [hf j, add_mul (t : ℝ) 50, add_mul (t : ℝ) 100, ← add_assoc, ← add_assoc]
    exact small_curvature ((a : ℝ) * α j + t * w j) (w j) (hsmall _ (Finset.mem_erase.mp hj).1)
  rw [← Finset.add_sum_erase _ f hin, hf i]
  linarith

/-- No 200-term monochromatic progression has a difference in this phase set. -/
theorem blocks {α : ℕ → ℝ} (hα : Summable α) {d : ℕ}
    (hd : d ∈ PhaseSet α) (a : ℕ)
    (hc : ∀ j : ℕ, j < 200 → color α (a + j * d) = color α a) : False := by
  have heq (j : ℕ) (hj : j < 200) :
      ⌊10 * value α (a + j * d)⌋ = ⌊10 * value α a⌋ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      refine (equal_band hα hd _ ?_).trans (ih (by omega))
      rw [Nat.add_assoc, ← Nat.succ_mul, hc _ hj, hc _ (by omega)]
  have hband (j : ℕ) (hj : j < 200) :
      (⌊10 * value α a⌋ : ℝ) ≤ 10 * value α (a + j * d) ∧
      10 * value α (a + j * d) < (⌊10 * value α a⌋ : ℝ) + 1 := by
    rw [← heq j hj]
    exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  obtain ⟨t, ht, hneg⟩ := negative_second_difference hα hd a
  linarith [(hband t (by omega)).1, (hband (t + 50) (by omega)).2,
    (hband (t + 100) (by omega)).1]

theorem not_twoLarge {α : ℕ → ℝ} (hα : Summable α) : ¬ TwoLarge (PhaseSet α) := by
  intro h
  obtain ⟨a, d, _, _, hd, hc⟩ := h 200 (by decide) (color α)
  exact blocks hα hd a hc

/-- The exact input needed for the modulo-three construction of Corollary 4.5. -/
theorem seed (h : RecurrenceInput) : ∃ E : Set ℕ, NilBohrRecurrent E ∧ ¬ TwoLarge E := by
  obtain ⟨α, hα, hrec⟩ := h
  exact ⟨PhaseSet α, hrec, not_twoLarge hα⟩

end NilBohr.Alweiss
end
end

/-! ## NilBohr.AlweissPrefix -/

/-!
# Passing from uniform finite phase tests to a single Alweiss example

Each stage keeps the previous frequencies fixed and chooses finitely many
new ones under a prescribed geometric bound. A stage handles all test
families of bounded size and syntactic complexity, with coefficients in
a bounded box. This file proves the infinite passage including the common
choice of frequencies for uncountably many real test families.

The finite extension estimate `PrefixInput` is an explicit hypothesis.
-/

section
noncomputable section
namespace NilBohr.Alweiss

open Finset

/-- An integer bound on every real coefficient and every exponent in a test. -/
def complexity : SpecialGP → ℕ
  | .atom a k _ => max ⌈|a|⌉₊ k
  | .nest a k _ P => max ⌈|a|⌉₊ (k + complexity P)

/-- Only the indices strictly below `len` are fixed. `cut` bounds witness times. -/
structure Prefix where
  len : ℕ
  cut : ℕ
  freq : ℕ → ℝ

def Prefix.Extends (s t : Prefix) : Prop :=
  s.len < t.len ∧ s.cut ≤ t.cut ∧
  (∀ j, j < s.len → t.freq j = s.freq j) ∧
  ∀ j, s.len ≤ j → j < t.len →
    ((s.cut : ℝ) + 1) * |t.freq j| ≤ (1 / 2 : ℝ) ^ j / 1000000

theorem Prefix.Extends.trans {s t u : Prefix} (h : s.Extends t) (g : t.Extends u) :
    s.Extends u := by
  refine ⟨h.1.trans g.1, h.2.1.trans g.2.1, ?_, ?_⟩
  · intro j hj
    rw [g.2.2.1 j (hj.trans h.1), h.2.2.1 j hj]
  · intro j hs hu
    by_cases ht : j < t.len
    · rw [g.2.2.1 j ht]
      exact h.2.2.2 j hs ht
    · refine le_trans ?_ (g.2.2.2 j (le_of_not_gt ht) hu)
      exact mul_le_mul_of_nonneg_right
        (add_le_add_left (Nat.cast_le.mpr h.2.1) _) (abs_nonneg _)

/-- A single finite test, including enough slack in the sum for the tail. -/
def Prefix.Good (s : Prefix) (d : ℕ) : Prop :=
  0 < d ∧ d ≤ s.cut ∧ ∃ (i : ℕ) (z : ℕ → ℤ) (w : ℕ → ℝ), i < s.len ∧
    (∀ j, j < s.len → (d : ℝ) * s.freq j = w j + (z j : ℝ)) ∧
    |w i + 1 / 100| ≤ 1 / 1000000 ∧
    (∀ j, j < s.len → j ≠ i → |w j| ≤ 1 / 1000000) ∧
    ∑ j ∈ range s.len, |w j| ≤ 1 / 40

/-- Uniformity is only required on a bounded coefficient box. -/
def Prefix.Hits (s : Prefix) (k : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ k → ∀ P : Fin m → SpecialGP, (∀ i, complexity (P i) ≤ k) →
    ∃ d : ℕ, s.Good d ∧
      ∀ i, integerDistance ((P i).eval (d : ℝ)) < 1 / ((k : ℝ) + 1)

/-- Finite extension estimate. Only finitely many phase coordinates and a
finite interval of witness times occur in each conclusion. No infinite
frequency family or binary coloring is postulated. -/
def PrefixInput : Prop :=
  ∀ (s : Prefix) (k : ℕ), ∃ t : Prefix, s.Extends t ∧ t.Hits k

def emptyPrefix : Prefix := ⟨0, 0, fun _ => 0⟩

theorem exists_tower (h : PrefixInput) : ∃ p : ℕ → Prefix,
    p 0 = emptyPrefix ∧
    (∀ n, (p n).Extends (p (n + 1)) ∧ (p (n + 1)).Hits n) := by
  choose next hn using h
  let p : ℕ → Prefix := Nat.rec emptyPrefix (fun n s => next s n)
  exact ⟨p, rfl, fun n => hn (p n) n⟩

theorem tower_extends {p : ℕ → Prefix} (h : ∀ n, (p n).Extends (p (n + 1)))
    {a b : ℕ} (hab : a < b) : (p a).Extends (p b) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with hlt | heq
    · exact (ih hlt).trans (h b)
    · subst b
      exact h a

def diagonal (p : ℕ → Prefix) (j : ℕ) := (p (j + 1)).freq j

theorem tower_long {p : ℕ → Prefix} (h : ∀ n, (p n).Extends (p (n + 1))) (n : ℕ) :
    n ≤ (p n).len := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (h n).1)

theorem diagonal_agrees {p : ℕ → Prefix} (h : ∀ n, (p n).Extends (p (n + 1)))
    {n j : ℕ} (hj : j < (p n).len) : diagonal p j = (p n).freq j := by
  unfold diagonal
  rcases lt_trichotomy n (j + 1) with hlt | heq | hgt
  · exact (tower_extends h hlt).2.2.1 j hj
  · rw [heq]
  · exact ((tower_extends h hgt).2.2.1 j (tower_long h (j + 1))).symm

theorem diagonal_control {p : ℕ → Prefix} (h : ∀ n, (p n).Extends (p (n + 1)))
    {n j : ℕ} (hj : (p n).len ≤ j) :
    (((p n).cut : ℝ) + 1) * |diagonal p j| ≤ (1 / 2 : ℝ) ^ j / 1000000 := by
  have hlt : n < j + 1 := Nat.lt_succ_of_le ((tower_long h n).trans hj)
  exact (tower_extends h hlt).2.2.2 j hj (tower_long h (j + 1))

theorem diagonal_summable {p : ℕ → Prefix} (hp : p 0 = emptyPrefix)
    (h : ∀ n, (p n).Extends (p (n + 1))) : Summable (diagonal p) := by
  apply summable_geometric_two.of_norm_bounded
  intro j
  have hj := diagonal_control h (n := 0) (j := j) (by rw [hp]; exact Nat.zero_le _)
  rw [hp] at hj
  simp only [emptyPrefix, Nat.cast_zero, zero_add, one_mul] at hj
  rw [Real.norm_eq_abs]
  exact hj.trans (by linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j by positivity])

theorem good_persists {p : ℕ → Prefix} (h : ∀ n, (p n).Extends (p (n + 1)))
    {n d : ℕ} (hd : (p n).Good d) : d ∈ PhaseSet (diagonal p) := by
  obtain ⟨hd, hcut, i, z, w, hi, he, hbig, hsmall, hsum⟩ := hd
  let s := p n
  let u (j : ℕ) : ℝ := if j < s.len then w j else (d : ℝ) * diagonal p j
  have htail (j : ℕ) (hj : ¬ j < s.len) :
      |u j| ≤ (1 / 2 : ℝ) ^ j / 1000000 := by
    simp only [u, ite_eq_right hj, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ d from Nat.cast_nonneg _)]
    refine le_trans ?_ (diagonal_control h (n := n) (le_of_not_gt hj))
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (show (d : ℝ) ≤ (p n).cut from Nat.cast_le.mpr hcut).trans (by linarith)
  refine ⟨hd, i, fun j => if j < s.len then z j else 0, u, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j < s.len
    · simp only [u, ite_eq_left hj]
      rw [diagonal_agrees h (n := n) hj]
      exact he _ hj
    · simp [u, hj]
  · simpa only [u, ite_eq_left (show i < s.len from hi)] using hbig
  · intro j hji
    by_cases hj : j < s.len
    · simpa only [u, ite_eq_left hj] using hsmall j hj hji
    · exact (htail j hj).trans (div_le_div_of_nonneg_right
        (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num))
  · intro t
    have hp : ∑ j ∈ t.filter (fun j => j < s.len), |u j| ≤ 1 / 40 := by
      refine le_trans (b := ∑ j ∈ t.filter (fun j => j < s.len), |w j|) ?_ ?_
      · apply le_of_eq
        exact sum_congr rfl fun j hj => by rw [show u j = w j from ite_eq_left (mem_filter.mp hj).2]
      · refine le_trans ?_ hsum
        exact sum_le_sum_of_subset_of_nonneg
          (fun j hj => mem_range.mpr (mem_filter.mp hj).2) (fun _ _ _ => abs_nonneg _)
    have ht : ∑ j ∈ t.filter (fun j => ¬ j < s.len), |u j| ≤ 2 / 1000000 := by
      refine (sum_le_sum fun j hj => htail j (mem_filter.mp hj).2).trans ?_
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact (summable_geometric_two.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq
        tsum_geometric_two
    rw [← Finset.sum_filter_add_sum_filter_not t (fun j => j < s.len)]
    linarith

/-- Diagonalization from bounded finite tests. The stage for a given test
is chosen after its coefficients, the family and the error have been fixed. -/
theorem fromPrefix (h : PrefixInput) : RecurrenceInput := by
  obtain ⟨p, hp, hs⟩ := exists_tower h
  have he := fun n => (hs n).1
  refine ⟨diagonal p, diagonal_summable hp he, ?_⟩
  intro m hm P ε hε
  obtain ⟨b, hb⟩ := exists_nat_one_div_lt hε
  let k := max b (max m (univ.sup fun i => complexity (P i)))
  have hmk : m ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk (i : Fin m) : complexity (P i) ≤ k :=
    (Finset.le_sup (f := fun j => complexity (P j)) (mem_univ i)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨d, hd, htest⟩ := (hs k).2 m hm hmk P hk
  refine ⟨d, hd.1, good_persists he hd, fun i => (htest i).trans_le ?_⟩
  refine le_trans ?_ hb.le
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr (show b ≤ k from le_max_left _ _)) _)

end NilBohr.Alweiss
end
end

/-! ## NilBohr.AlweissFrequencies -/

/-!
# Extending a finite list by independent frequencies

Adjoin one frequency at a time. The old frequencies need not be independent.
For each choice of coefficients, a dependence involving the new coordinate
excludes at most one value. This still leaves choices in every small interval.
-/

section
noncomputable section
namespace NilBohr.Alweiss

open Finset

/-- In a relation modulo one, the coefficients in the new block must vanish. -/
def IndependentTail (s t : Prefix) : Prop :=
  ∀ w : ℕ → ℤ, ∀ z : ℤ, (∑ j ∈ range t.len, (w j : ℝ) * t.freq j) = (z : ℝ) →
    ∀ j, s.len ≤ j → j < t.len → w j = 0

/-- Choose a positive frequency as small as prescribed outside the rational
span of 1 and every previously chosen frequency. -/
theorem fresh_frequency (t : Prefix) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ Set.Ioo 0 ε, ∀ (w : ℕ → ℤ) (z k : ℤ),
      (∑ j ∈ range t.len, (w j : ℝ) * t.freq j) + (k : ℝ) * x = (z : ℝ) → k = 0 := by
  let bad : (Fin t.len → ℤ) × ℤ × ℤ → ℝ := fun p =>
    ((p.2.1 : ℝ) - ∑ j : Fin t.len, (p.1 j : ℝ) * t.freq j) / (p.2.2 : ℝ)
  have hsub : ¬ Set.Ioo 0 ε ⊆ Set.range bad := by
    intro h
    exact hε.not_ge (Cardinal.Real.Ioo_countable_iff.mp ((Set.countable_range bad).mono h))
  obtain ⟨x, hx, hgood⟩ := Set.not_subset.mp hsub
  refine ⟨x, hx, ?_⟩
  intro w z k he
  by_contra hk
  apply hgood
  refine ⟨(fun j : Fin t.len => w j, z, k), ?_⟩
  change ((z : ℝ) - ∑ j : Fin t.len, (w j : ℝ) * t.freq j) / (k : ℝ) = x
  rw [Fin.sum_univ_eq_sum_range (fun j => (w j : ℝ) * t.freq j)]
  exact (div_eq_iff (show (k : ℝ) ≠ 0 by exact_mod_cast hk)).mpr (by linarith)

theorem independent_step {s t : Prefix} (h : IndependentTail s t) :
    ∃ u : Prefix, t.Extends u ∧ IndependentTail s u := by
  let ε := (1 / 2 : ℝ) ^ t.len / 1000000 / ((t.cut : ℝ) + 1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨x, hx, hfresh⟩ := fresh_frequency t hε
  let u : Prefix := ⟨t.len + 1, t.cut, fun j => if j < t.len then t.freq j else x⟩
  have hagree (j : ℕ) (hj : j < t.len) : u.freq j = t.freq j := ite_eq_left hj
  have hlast : u.freq t.len = x := ite_eq_right (lt_irrefl _)
  have hlen : u.len = t.len + 1 := rfl
  refine ⟨u, ⟨Nat.lt_succ_self _, le_rfl, hagree, ?_⟩, ?_⟩
  · intro j hj hu
    have hje : j = t.len := by omega
    rw [hje, hlast, abs_of_pos hx.1, mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < (t.cut : ℝ) + 1)).mp hx.2.le
  · intro w z he j hj hu
    rw [hlen, sum_range_succ, hlast] at he
    have hsum : (∑ i ∈ range t.len, (w i : ℝ) * u.freq i) =
        ∑ i ∈ range t.len, (w i : ℝ) * t.freq i :=
      sum_congr rfl (fun i hi => by rw [hagree i (mem_range.mp hi)])
    rw [hsum] at he
    have hk := hfresh w z (w t.len) he
    by_cases hjt : j < t.len
    · rw [hk, Int.cast_zero, zero_mul, add_zero] at he
      exact h w z he j hj hjt
    · rwa [show j = t.len by omega]

/-- Arbitrarily many independent frequencies can be adjoined while observing
the same smallness bound used to preserve earlier phase witnesses. -/
theorem independent_extension (s : Prefix) (L : ℕ) :
    ∃ t : Prefix, s.Extends t ∧ s.len + L ≤ t.len ∧ IndependentTail s t := by
  induction L with
  | zero =>
    have h : IndependentTail s s := fun _ _ _ _ ha hb => (hb.not_ge ha).elim
    obtain ⟨t, hst, ht⟩ := independent_step h
    exact ⟨t, hst, hst.1.le, ht⟩
  | succ L ih =>
    obtain ⟨t, hst, hlen, ht⟩ := ih
    obtain ⟨u, htu, hu⟩ := independent_step ht
    exact ⟨u, hst.trans htu, Nat.succ_le_of_lt (hlen.trans_lt htu.1), hu⟩

end NilBohr.Alweiss
end
end

/-! ## Katznelson.TinyFrequency -/

section
noncomputable section
namespace NilBohr.Alweiss
open Finset

/-- A generator of a specified torus, as close to zero as desired. -/
theorem tiny_frequency {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ t : Prefix, t.len = N ∧ (∀ j, j < t.len → |t.freq j| < ε) ∧
      IndependentTail emptyPrefix t := by
  induction N with
  | zero =>
    exact ⟨emptyPrefix,rfl,fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ N ih =>
    obtain ⟨t,htlen,hs,hind⟩ := ih
    obtain ⟨x, hx, hfresh⟩ := fresh_frequency t hε
    let u : Prefix := ⟨t.len + 1, t.cut, fun j => if j < t.len then t.freq j else x⟩
    have hagree (j : ℕ) (hj : j < t.len) : u.freq j = t.freq j := ite_eq_left hj
    have hlast : u.freq t.len = x := ite_eq_right (lt_irrefl _)
    have hlen : u.len = t.len + 1 := rfl
    refine ⟨u, ?_, ?_, ?_⟩
    · rw [hlen,htlen]
    · intro j hj
      by_cases hjt : j < t.len
      · rw [hagree j hjt]
        exact hs j hjt
      · rw [show j = t.len by omega, hlast,abs_of_pos hx.1]
        exact hx.2
    · intro w z he j hj hu
      rw [hlen, sum_range_succ, hlast] at he
      have hsum : (∑ i ∈ range t.len, (w i : ℝ) * u.freq i) =
          ∑ i ∈ range t.len, (w i : ℝ) * t.freq i :=
        sum_congr rfl (fun i hi => by rw [hagree i (mem_range.mp hi)])
      rw [hsum] at he
      have hk := hfresh w z (w t.len) he
      by_cases hjt : j < t.len
      · rw [hk, Int.cast_zero, zero_mul, add_zero] at he
        exact hind w z he j hj hjt
      · rwa [show j = t.len by omega]

end NilBohr.Alweiss
end
end

/-! ## NilBohr.ClopenDefinitions -/

/-!
# Minimal systems and finite clopen covers

Multiple returns use a forward orbit segment, which is equivalent to a
nonempty intersection of forward images for a homeomorphism.
-/

section

namespace NilBohr

/-- Definition 1.2 for any finite number of colors. -/
def RLarge (S : Set ℕ) (r : ℕ) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ c : ℕ → Fin r,
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
      ∀ j : ℕ, j < k → c (a + j * d) = c a

/-- Every positive orbit meets every nonempty open set. -/
def ForwardMinimal {X : Type*} [TopologicalSpace X] (T : X → X) : Prop :=
  ∀ x : X, ∀ U : Set X, IsOpen U → U.Nonempty → ∃ n : ℕ, 0 < n ∧ T^[n] x ∈ U

/-- A positive common difference for a length-ℓ+1 orbit segment in U. -/
def multipleReturns {X : Type*} (T : X → X) (U : Set X) (ℓ : ℕ) : Set ℕ :=
  {d | 0 < d ∧ ∃ x : X, ∀ j : ℕ, j ≤ ℓ → T^[j * d] x ∈ U}

/-- The dynamical condition in Proposition 4.4. The covering sets need not be disjoint. -/
def ClopenRecurrence (S : Set ℕ) (r : ℕ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [Nonempty X] (T : X ≃ₜ X), ForwardMinimal T →
    ∀ U : Fin r → Set X, (∀ i, IsClopen (U i)) → (∀ x, ∃ i, x ∈ U i) →
      ∀ ℓ : ℕ, 0 < ℓ → ∃ i, (S ∩ multipleReturns T (U i) ℓ).Nonempty

end NilBohr
end

/-! ## NilBohr.ClopenCorrespondence -/

/-!
# Proposition 4.4 of Alweiss and Farhangi, arXiv:2610.16605v4

A finite clopen cover of a compact metrizable minimal system gives a coloring
along an orbit. For the converse, pass to a minimal subsystem of a two-sided
shift. An open cylinder witnessing a multiple return there also meets the
original positive orbit, recovering a progression of positive integers.
-/

section

namespace NilBohr

open Set Function

/-- Agreement of the orbit convention with the intersection of images in §4.1. -/
theorem multipleReturns_iff_image_intersection {X : Type*} [TopologicalSpace X]
    (T : X ≃ₜ X) (U : Set X) (ℓ d : ℕ) :
    d ∈ multipleReturns T U ℓ ↔
      0 < d ∧ (⋂ j ∈ Finset.range (ℓ + 1), (T : X → X)^[j*d] '' U).Nonempty := by
  constructor
  · rintro ⟨hd, x, hx⟩
    refine ⟨hd, T^[ℓ * d] x, mem_iInter₂.mpr ?_⟩
    intro j hj
    have hj' : j ≤ ℓ := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    refine ⟨T^[(ℓ - j) * d] x, hx _ (Nat.sub_le _ _), ?_⟩
    rw [← iterate_add_apply, ← Nat.add_mul, Nat.add_sub_of_le hj']
  · rintro ⟨hd, y, hy⟩
    obtain ⟨x, _, hxy⟩ := mem_iInter₂.mp hy ℓ (Finset.mem_range.mpr (Nat.lt_succ_self _))
    refine ⟨hd, x, ?_⟩
    intro j hj
    obtain ⟨z, hz, hzy⟩ := mem_iInter₂.mp hy (ℓ - j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _)))
    have heq : T^[j * d] x = z := by
      apply T.injective.iterate ((ℓ - j) * d)
      rw [← iterate_add_apply, ← Nat.add_mul, Nat.sub_add_cancel hj, hxy, hzy]
    exact heq.symm ▸ hz

namespace ClopenCorrespondence

variable {X : Type*} [TopologicalSpace X]

/-- The closure of the strictly positive orbit is nonempty and forward invariant. -/
theorem positive_orbit_invariant (T : X ≃ₜ X) (x : X) :
    MapsTo T (closure (range fun n : ℕ => T^[n + 1] x))
      (closure (range fun n : ℕ => T^[n + 1] x)) := by
  apply MapsTo.closure _ T.continuous
  rintro _ ⟨n, rfl⟩
  exact ⟨n + 1, iterate_succ_apply' T (n + 1) x⟩

/-- A compact invariant set contains a minimal closed forward-invariant subset. -/
theorem minimal_closed_subset [CompactSpace X] (T : X ≃ₜ X) (K : Set X)
    (hc : IsClosed K) (hne : K.Nonempty) (hm : MapsTo T K K) :
    ∃ M : Set X, M ⊆ K ∧ IsClosed M ∧ M.Nonempty ∧ MapsTo T M M ∧
      ∀ L : Set X, IsClosed L → L.Nonempty → MapsTo T L L → L ⊆ M → L = M := by
  let family := {L : Set X | IsClosed L ∧ L.Nonempty ∧ MapsTo T L L}
  have hchain : ∀ c ⊆ family, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ L ∈ family, ∀ B ∈ c, L ⊆ B := by
    intro c hsub hchain hne'
    let : Nonempty c := hne'.coe_sort
    refine ⟨⋂₀ c, ⟨isClosed_sInter (fun _ ht => (hsub ht).1), ?_, ?_⟩,
      fun _ ht => sInter_subset_of_mem ht⟩
    · have hdir : DirectedOn (· ⊇ ·) c := by
        intro A hA B hB
        by_cases h : A = B
        · subst B
          exact ⟨A, hA, Subset.rfl, Subset.rfl⟩
        rcases hchain hA hB h with h | h
        · exact ⟨A, hA, Subset.rfl, h⟩
        · exact ⟨B, hB, h, Subset.rfl⟩
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        hdir (fun _ ht => (hsub ht).2.1)
        (fun _ ht => (hsub ht).1.isCompact) (fun _ ht => (hsub ht).1)
    · intro x hx
      exact mem_sInter.mpr fun L hL => (hsub hL).2.2 (mem_sInter.mp hx L hL)
  obtain ⟨M, hMK, hM⟩ := zorn_superset_nonempty family hchain K ⟨hc, hne, hm⟩
  exact ⟨M, hMK, hM.prop.1, hM.prop.2.1, hM.prop.2.2,
    fun _ hL hLne hLT hLM => hM.eq_of_subset ⟨hL, hLne, hLT⟩ hLM⟩

/-- In a minimal forward-invariant set the homeomorphism restricts to a
homeomorphism onto that same set. All positive orbits are dense there. -/
theorem orbit_subsystem [CompactSpace X] (T : X ≃ₜ X) (x : X) :
    ∃ M : Set X, M ⊆ closure (range fun n : ℕ => T^[n + 1] x) ∧
      IsClosed M ∧ M.Nonempty ∧ ∃ R : M ≃ₜ M,
        Semiconj (Subtype.val : M → X) R T ∧ ForwardMinimal R := by
  obtain ⟨M, hMK, hc, hne, hm, hmin⟩ := minimal_closed_subset T _
    isClosed_closure (range_nonempty _).closure (positive_orbit_invariant T x)
  have him : T '' M = M := by
    refine hmin _ (T.isClosedMap _ hc) (hne.image T) ?_ hm.image_subset
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, hm hy, rfl⟩
  have hinv : M = T ⁻¹' M := by
    ext y
    refine ⟨fun hy => hm hy, fun hy => ?_⟩
    have hTy : T y ∈ T '' M := him.symm ▸ (show T y ∈ M from hy)
    obtain ⟨z, hz, he⟩ := hTy
    exact T.injective he ▸ hz
  let R : M ≃ₜ M := T.sets hinv
  have hsemi : Semiconj (Subtype.val : M → X) R T := fun _ => rfl
  refine ⟨M, hMK, hc, hne, R, hsemi, ?_⟩
  intro y V hV hVne
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hV
  obtain ⟨z, hz⟩ := hVne
  have horb : closure (range fun n : ℕ => T^[n+1] y.val) = M := by
    refine hmin _ isClosed_closure (range_nonempty _).closure
      (positive_orbit_invariant T y.val) (closure_minimal ?_ hc)
    rintro _ ⟨n, rfl⟩
    exact hm.iterate (n + 1) y.prop
  have hz' : z.val ∈ closure (range fun n : ℕ => T^[n+1] y.val) := horb.symm ▸ z.prop
  obtain ⟨_, hw, n, rfl⟩ := mem_closure_iff.mp hz' W hW hz
  refine ⟨n + 1, Nat.succ_pos n, ?_⟩
  change ((R^[n+1] y).val) ∈ W
  rw [hsemi.iterate_right (n + 1) y]
  exact hw

/-- Multiple recurrence in the minimal subsystem is witnessed by an actual
segment of the original orbit because finitely many open tests are open. -/
theorem orbit_cover {X : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X]
    {S : Set ℕ} {r : ℕ} (h : ClopenRecurrence S r) (T : X ≃ₜ X) (x : X)
    (U : Fin r → Set X) (hc : ∀ i, IsClopen (U i)) (hcov : ∀ y, ∃ i, y ∈ U i)
    (ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∃ i a d, 0 < a ∧ 0 < d ∧ d ∈ S ∧ ∀ j : ℕ, j ≤ ℓ → T^[a + j * d] x ∈ U i := by
  obtain ⟨M, hMK, hcM, hne, R, hsemi, hmin⟩ := orbit_subsystem T x
  let : CompactSpace M := isCompact_iff_compactSpace.mp hcM.isCompact
  let : Nonempty M := hne.coe_sort
  obtain ⟨i, d, hdS, hd, y, hy⟩ := h M R hmin
    (fun i => Subtype.val ⁻¹' U i) (fun i => (hc i).preimage continuous_subtype_val)
    (fun y => hcov y.val) ℓ hℓ
  let W := ⋂ j ∈ Finset.range (ℓ + 1), ((T : X → X)^[j*d]) ⁻¹' U i
  have hW : IsOpen W :=
    isOpen_biInter_finset fun j _ => (hc i).isOpen.preimage (T.continuous.iterate _)
  have hyW : y.val ∈ W := by
    refine mem_iInter₂.mpr fun j hj => ?_
    change T^[j * d] y.val ∈ U i
    rw [← hsemi.iterate_right (j * d) y]
    exact hy j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  obtain ⟨_, hw, n, rfl⟩ := mem_closure_iff.mp (hMK y.prop) W hW hyW
  refine ⟨i, n + 1, d, Nat.succ_pos _, hd, hdS, ?_⟩
  intro j hj
  rw [Nat.add_comm, iterate_add_apply]
  exact mem_iInter₂.mp hw j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- The two-sided shift. The negative coordinates allow invertibility. -/
def shift (r : ℕ) : (ℤ → Fin r) ≃ₜ (ℤ → Fin r) where
  toFun u z := u (z + 1)
  invFun u z := u (z - 1)
  left_inv u := by ext z; simp
  right_inv u := by ext z; simp
  continuous_toFun := continuous_pi fun z => continuous_apply (z + 1)
  continuous_invFun := continuous_pi fun z => continuous_apply (z - 1)

theorem shift_iterate {r : ℕ} (u : ℤ → Fin r) (n : ℕ) (z : ℤ) :
    (shift r)^[n] u z = u (z + n) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    change (shift r)^[n] u (z + 1) = _
    rw [ih]
    congr 1
    omega

end ClopenCorrespondence

/-- An arithmetic progression along a single orbit suffices for this implication. -/
theorem RLarge.clopenRecurrence {S : Set ℕ} {r : ℕ} (h : RLarge S r) :
    ClopenRecurrence S r := by
  intro X _ _ _ _ T _ U _ hcov ℓ hℓ
  let x : X := Classical.ofNonempty
  choose c hc using (fun n : ℕ => hcov (T^[n] x))
  obtain ⟨a, d, _, hd, hdS, hmono⟩ := h (ℓ + 1) (by omega) c
  refine ⟨c a, d, hdS, hd, T^[a] x, ?_⟩
  intro j hj
  rw [← iterate_add_apply, Nat.add_comm, ← hmono j (by omega)]
  exact hc _

/-- Use the shift orbit of the given coloring, reading only positive indices. -/
theorem ClopenRecurrence.rLarge {S : Set ℕ} {r : ℕ} (h : ClopenRecurrence S r) :
    RLarge S r := by
  intro k hk c
  let u : ℤ → Fin r := fun z => c z.toNat
  let U : Fin r → Set (ℤ → Fin r) := fun i => (fun v => v 0) ⁻¹' {i}
  have hc : ∀ i, IsClopen (U i) :=
    fun i => (isClopen_discrete ({i} : Set (Fin r))).preimage (continuous_apply (0 : ℤ))
  obtain ⟨i, a, d, ha, hd, hdS, hAP⟩ :=
    ClopenCorrespondence.orbit_cover h (ClopenCorrespondence.shift r) u U hc
      (fun v => ⟨v 0, rfl⟩) (k - 1) (by omega)
  have hall : ∀ j : ℕ, j < k → c (a + j * d) = i := by
    intro j hj
    have he := hAP j (by omega)
    change (ClopenCorrespondence.shift r)^[a + j * d] u 0 = i at he
    rw [ClopenCorrespondence.shift_iterate] at he
    simpa only [u, zero_add, Int.toNat_natCast] using he
  refine ⟨a, d, ha, hd, hdS, ?_⟩
  intro j hj
  have ha0 : c a = i := by simpa using hall 0 (by omega)
  exact (hall j hj).trans ha0.symm

/-- Proposition 4.4. The proof also covers zero or one color. -/
theorem rLarge_iff_clopenRecurrence (S : Set ℕ) (r : ℕ) :
    RLarge S r ↔ ClopenRecurrence S r :=
  ⟨RLarge.clopenRecurrence, ClopenRecurrence.rLarge⟩

/-- The binary instance used in the proof of Theorem 1.7(ii). -/
theorem twoLarge_iff_clopenRecurrence (S : Set ℕ) :
    TwoLarge S ↔ ClopenRecurrence S 2 :=
  rLarge_iff_clopenRecurrence S 2

end NilBohr
end

/-! ## NilBohr.AlweissJoining -/

/-!
# A compact abelian rotation joined to a minimal system

The return fiber is a closed subgroup. The quotient rotation is a
continuous image of the original system, with the image allowed to be a
proper subset of the quotient when the rotation vector is not minimal.
The proof does not assume that the original system is distal.
-/

section
noncomputable section
namespace NilBohr.Alweiss
open ClopenCorrespondence Set Function Topology

variable {X A : Type} [TopologicalSpace X]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]

def joint (T : X ≃ₜ X) (a : A) := T.prodCongr (Homeomorph.addRight a)

def translate (u : A) (p : X × A) := (p.1, p.2 + u)

theorem translate_cont (u : A) : Continuous (translate (X := X) u) :=
  continuous_fst.prodMk (continuous_snd.add continuous_const)

theorem joint_iterate (T : X ≃ₜ X) (a : A) (x : X) (u : A) (n : ℕ) :
    (joint T a)^[n] (x, u) = (T^[n] x, u + n • a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply', succ_nsmul, ← add_assoc]
    rfl

/-- Vertical translations preserving the entire minimal subset. -/
def stabilizer (M : Set (X × A)) : AddSubgroup A where
  carrier := {u | ∀ x y, (x,y) ∈ M ↔ (x,y+u) ∈ M}
  add_mem' := by
    intro u v hu hv x y
    rw [← add_assoc]
    exact (hu x y).trans (hv x (y + u))
  zero_mem' := fun x y => by simp
  neg_mem' := by
    intro u hu x y
    simpa only [neg_add_cancel_right] using (hu x (y + -u)).symm

variable [CompactSpace X] [T2Space X] [CompactSpace A]

/-- A minimal subset of the product projects onto the base. Its vertical
fibers are exactly the cosets of one closed subgroup. -/
theorem joint_fiber (T : X ≃ₜ X) (hT : ForwardMinimal T) (a : A) (x : X) :
    ∃ (H : AddSubgroup A) (π : X → A ⧸ H), IsClosed (H : Set A) ∧ Continuous π ∧
      (∀ y, π (T y) = π y + (a : A ⧸ H)) ∧
      ∀ b ∈ H, (x, b) ∈ closure (range fun n : ℕ => (T^[n+1] x, (n+1) • a)) := by
  let F := joint T a
  obtain ⟨M, _, hc, hne, hf, hmin⟩ := minimal_closed_subset F univ isClosed_univ
    ⟨(x,0), mem_univ _⟩ (mapsTo_univ _ _)
  have honto : ∀ y : X, ∃ u : A, (y,u) ∈ M := by
    intro y
    obtain ⟨⟨z,v⟩, hz⟩ := hne
    have hm : y ∈ Prod.fst '' M := by
      by_contra hy
      obtain ⟨n, _, hn⟩ := hT z _ (hc.isCompact.image continuous_fst).isClosed.isOpen_compl ⟨y,hy⟩
      refine hn ⟨F^[n] (z,v), hf.iterate n hz, ?_⟩
      rw [show F = joint T a from rfl, joint_iterate]
    obtain ⟨⟨_,u⟩, hu, rfl⟩ := hm
    exact ⟨u,hu⟩
  have htrans (u : A) (y : X) (v : A) (hv : (y,v) ∈ M) (hv' : (y,v+u) ∈ M) :
      ∀ z w, (z,w) ∈ M → (z,w+u) ∈ M := by
    have hEq : M ∩ (translate u ⁻¹' M) = M := by
      refine hmin _ (hc.inter (hc.preimage (translate_cont u))) ⟨(y,v),hv,hv'⟩ ?_ inter_subset_left
      rintro ⟨z,w⟩ ⟨hz, hw⟩
      refine ⟨hf hz, ?_⟩
      change (T z, w + a + u) ∈ M
      rw [add_right_comm]
      exact hf hw
    intro z w hzw
    exact (show (z,w) ∈ M ∩ (translate u ⁻¹' M) by rw [hEq]; exact hzw).2
  let H := stabilizer M
  have hdiff (y : X) (u v : A) (hu : (y,u) ∈ M) (hv : (y,v) ∈ M) : u - v ∈ H := by
    intro z w
    constructor
    · exact htrans (u - v) y v hv (by simpa using hu) z w
    · intro hw
      have hsub := htrans (v - u) y u hu (by simpa using hv) z (w + (u-v)) hw
      rwa [show w + (u - v) + (v - u) = w by abel] at hsub
  choose g hg using honto
  have hclosed : IsClosed (H : Set A) := by
    have heq : (H : Set A) = (fun b => (x, g x + b)) ⁻¹' M := by
      ext b
      constructor
      · intro hb
        exact (hb x (g x)).mp (hg x)
      · intro hb
        simpa using hdiff x (g x + b) (g x) hb (hg x)
    rw [heq]
    exact hc.preimage (continuous_const.prodMk (continuous_const.add continuous_id))
  let π (y : X) := (g y : A ⧸ H)
  have hπ (y : X) (u : A) (hu : (y,u) ∈ M) : π y = (u : A ⧸ H) :=
    QuotientAddGroup.eq_iff_sub_mem.mpr (hdiff _ _ _ (hg y) hu)
  have hcont : Continuous π := by
    let : CompactSpace M := isCompact_iff_compactSpace.mp hc.isCompact
    let p : M → X := fun z => z.val.1
    have hp : Continuous p := continuous_fst.comp continuous_subtype_val
    have hsurj : Surjective p := fun y => ⟨⟨(y,g y), hg y⟩,rfl⟩
    apply (hp.isClosedMap.isQuotientMap hp hsurj).continuous_iff.mpr
    have heq : π ∘ p = fun z : M => (z.val.2 : A ⧸ H) := funext fun z => hπ _ _ z.prop
    rw [heq]
    exact QuotientAddGroup.continuous_mk.comp (continuous_snd.comp continuous_subtype_val)
  refine ⟨H, π, hclosed, hcont, ?_, ?_⟩
  · intro y
    rw [hπ (T y) (g y + a) (hf (hg y)), QuotientAddGroup.mk_add]
  · intro b hb
    have hmem : (x,g x + b) ∈ M := (hb x _).mp (hg x)
    have hclosure : closure (range fun n : ℕ => F^[n+1] (x,g x)) = M := by
      refine hmin _ isClosed_closure (range_nonempty _).closure
        (positive_orbit_invariant _ _) (closure_minimal ?_ hc)
      rintro _ ⟨n,rfl⟩
      exact hf.iterate _ (hg x)
    have horb : (x,g x + b) ∈ closure (range fun n : ℕ => F^[n+1] (x,g x)) := by
      rwa [hclosure]
    have hmap : MapsTo (translate (-g x)) (range fun n : ℕ => F^[n+1] (x,g x))
        (range fun n : ℕ => (T^[n+1] x, (n+1) • a)) := by
      rintro _ ⟨n, rfl⟩
      refine ⟨n, ?_⟩
      dsimp only
      rw [show F = joint T a from rfl, joint_iterate]
      simp [translate, add_right_comm]
    simpa [translate, add_right_comm] using (hmap.closure (translate_cont _)) horb

end NilBohr.Alweiss
end
end

/-! ## NilBohr.ProLimits -/

/-!
# Recurrence along a tower of compact metrizable systems

The inverse-limit argument of Proposition 4.2 is independent of the choice
of the finite-stage class. A presentation identifies the given system with
all compatible sequences of points in a countable tower. Each coordinate
projection is proved to be onto. Compactness gives a cylinder inside any
open neighborhood by considering the points outside the neighborhood.

The two characterizations at finite stages are separate hypotheses in the
last theorem. The transfer of either recurrence property to and from the
inverse limit requires no such hypothesis.
-/

section

namespace NilBohr.ProLimits

open TopologicalSpace

/-- A class of dynamical systems, with its topology and action specified. -/
abbrev SystemClass := ∀ (X : Type) [TopologicalSpace X], (X ≃ₜ X) → Prop

/-- A compact metrizable system at one level of a tower. -/
structure Stage where
  X : Type
  [top : TopologicalSpace X]
  [compact : CompactSpace X]
  [metric : MetrizableSpace X]
  T : X ≃ₜ X

attribute [instance] Stage.top Stage.compact Stage.metric

/-- A realization of the inverse limit. The last two fields express bijectivity
onto the subspace of compatible sequences. The coordinate maps are continuous,
so for compact X the induced bijection to this Hausdorff space is a homeomorphism. -/
structure Presentation (K : SystemClass) {X : Type} [TopologicalSpace X] (T : X ≃ₜ X) where
  stage : ℕ → Stage
  belongs : ∀ i, K (stage i).X (stage i).T
  bond : ∀ i, (stage (i+1)).X → (stage i).X
  bondCont : ∀ i, Continuous (bond i)
  bondOnto : ∀ i, Function.Surjective (bond i)
  bondComm : ∀ i, Function.Semiconj (bond i) (stage (i+1)).T (stage i).T
  p : ∀ i, X → (stage i).X
  cont : ∀ i, Continuous (p i)
  comm : ∀ i, Function.Semiconj (p i) T (stage i).T
  compat : ∀ i x, bond i (p (i+1) x) = p i x
  separate : ∀ x y, (∀ i, p i x = p i y) → x = y
  realize : ∀ z : ∀ i, (stage i).X, (∀ i, bond i (z (i+1)) = z i) →
    ∃ x, ∀ i, p i x = z i

/-- Inverse limits of systems from K, allowing topological conjugacy. -/
def IsPro (K : SystemClass) : SystemClass := fun _ _ T => Nonempty (Presentation K T)

/-- Pointwise recurrence in every nonempty minimal member of the class. -/
def Pointwise (K : SystemClass) (S : Set ℕ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [Nonempty X] (T : X ≃ₜ X), K X T → ForwardMinimal T →
    ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U → ∃ d ∈ S, 0 < d ∧ T^[d] x ∈ U

/-- Multiple topological recurrence in every nonempty minimal member of the class. -/
def Multiple (K : SystemClass) (S : Set ℕ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [Nonempty X] (T : X ≃ₜ X), K X T → ForwardMinimal T →
    ∀ U : Set X, IsOpen U → U.Nonempty → ∀ ℓ : ℕ, 0 < ℓ →
      (S ∩ multipleReturns T U ℓ).Nonempty

variable {K : SystemClass} {S : Set ℕ} {X : Type} [TopologicalSpace X] {T : X ≃ₜ X}

/-- A constant tower presents each original system as an inverse limit. -/
theorem isPro_of_mem [CompactSpace X] [MetrizableSpace X] (hT : K X T) :
    IsPro K X T := by
  refine ⟨{
    stage := fun _ => { X := X, T := T }
    belongs := fun _ => hT
    bond := fun _ => id
    bondCont := fun _ => continuous_id
    bondOnto := fun _ => Function.surjective_id
    bondComm := fun _ _ => rfl
    p := fun _ => id
    cont := fun _ => continuous_id
    comm := fun _ _ => rfl
    compat := fun _ _ => rfl
    separate := fun _ _ h => h 0
    realize := ?_
  }⟩
  intro z hz
  refine ⟨z 0, fun i => ?_⟩
  induction i with
  | zero => rfl
  | succ i ih => exact ih.trans (hz i).symm

namespace Presentation

variable (P : Presentation K T)

/-- A prescribed coordinate extends downwards by the bonding maps and
upwards by choosing a right inverse of each surjection. -/
theorem onto (n : ℕ) : Function.Surjective (P.p n) := by
  intro y
  choose next hnext using P.bondOnto
  let down : ∀ i, i ≤ n → (P.stage i).X := fun _ h =>
    Nat.decreasingInduction (motive := fun i _ => (P.stage i).X)
      (fun k _ => P.bond k) y h
  let up : ∀ i, n ≤ i → (P.stage i).X := fun _ h =>
    Nat.leRec (motive := fun i _ => (P.stage i).X) y (fun k _ => next k) h
  let z : ∀ i, (P.stage i).X := fun i => if h : i ≤ n then down i h else up i (by omega)
  have lo (i : ℕ) (h : i ≤ n) : z i = down i h := dite_eq_left h
  have hi (i : ℕ) (h : n ≤ i) : z i = up i h := by
    rcases h.eq_or_lt with rfl | hlt
    · rw [lo _ le_rfl]
      simp [down, up]
    · exact dite_eq_right (by omega)
  have hz : ∀ i, P.bond i (z (i+1)) = z i := by
    intro i
    by_cases h : i < n
    · rw [lo _ h, lo _ h.le]
      exact (Nat.decreasingInduction_succ_left (motive := fun i _ => (P.stage i).X)
        (fun k _ => P.bond k) y h h.le).symm
    · have hn : n ≤ i := by omega
      rw [hi _ (by omega), hi _ hn]
      dsimp only [up]
      rw [Nat.leRec_succ _ _ hn, hnext]
  obtain ⟨x, hx⟩ := P.realize z hz
  refine ⟨x, ?_⟩
  rw [hx, lo _ le_rfl]
  simp [down]

/-- Minimality passes to each level of the inverse limit. -/
theorem minimal (hT : ForwardMinimal T) (i : ℕ) : ForwardMinimal (P.stage i).T := by
  intro y V hV hne
  obtain ⟨x, rfl⟩ := P.onto i y
  obtain ⟨v, hv⟩ := hne
  obtain ⟨z, rfl⟩ := P.onto i v
  obtain ⟨n, hn, hx⟩ := hT x (P.p i ⁻¹' V) (hV.preimage (P.cont i)) ⟨z, hv⟩
  refine ⟨n, hn, ?_⟩
  rw [← (P.comm i).iterate_right n x]
  exact hx

/-- In a compact limit, every neighborhood contains a one-coordinate
cylinder about its specified point. No projection of an arbitrary open
set is asserted to be open. -/
theorem cylinder [CompactSpace X] (x : X) (U : Set X) (hU : IsOpen U) (hx : x ∈ U) :
    ∃ i, ∃ V : Set (P.stage i).X, IsOpen V ∧ P.p i x ∈ V ∧ P.p i ⁻¹' V ⊆ U := by
  let W : ℕ → Set X := fun i => {y | P.p i y ≠ P.p i x}
  have hopen (i : ℕ) : IsOpen (W i) :=
    (isClosed_eq (P.cont i) continuous_const).isOpen_compl
  have hcov : Uᶜ ⊆ ⋃ i, W i := by
    intro y hy
    by_contra h
    have he : y = x := P.separate y x (fun i => by
      by_contra hne
      exact h (Set.mem_iUnion.mpr ⟨i, hne⟩))
    exact hy (he.symm ▸ hx)
  have hmono : Monotone W := by
    apply monotone_nat_of_le_succ
    intro i y hy h
    apply hy
    rw [← P.compat i y, ← P.compat i x, show P.p (i+1) y = P.p (i+1) x from h]
  obtain ⟨i, hi⟩ := hU.isClosed_compl.isCompact.elim_directed_cover W hopen hcov
    hmono.directed_le
  refine ⟨i, (P.p i '' Uᶜ)ᶜ,
    (hU.isClosed_compl.isCompact.image (P.cont i)).isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨y, hy, heq⟩
    exact hi hy heq
  · intro y hy
    by_contra hn
    exact hy ⟨y, hn, rfl⟩

end Presentation

/-- Pointwise recurrence is unchanged by passing to inverse limits. -/
theorem pointwise_iff : Pointwise (IsPro K) S ↔ Pointwise K S := by
  constructor
  · intro h X _ _ _ _ T hT
    exact h X T (isPro_of_mem hT)
  · intro h X _ _ _ _ T hP hT x U hU hx
    obtain ⟨P⟩ := hP
    obtain ⟨i, V, hV, hv, hsub⟩ := P.cylinder x U hU hx
    let : Nonempty (P.stage i).X := ⟨P.p i x⟩
    obtain ⟨d, hd, hpos, hreturn⟩ := h _ (P.stage i).T (P.belongs i)
      (P.minimal hT i) (P.p i x) V hV hv
    refine ⟨d, hd, hpos, hsub ?_⟩
    rw [Set.mem_preimage, (P.comm i).iterate_right d x]
    exact hreturn

/-- Multiple recurrence is unchanged by passing to inverse limits. -/
theorem multiple_iff : Multiple (IsPro K) S ↔ Multiple K S := by
  constructor
  · intro h X _ _ _ _ T hT
    exact h X T (isPro_of_mem hT)
  · intro h X _ _ _ _ T hP hT U hU hne ℓ hℓ
    obtain ⟨P⟩ := hP
    obtain ⟨x, hx⟩ := hne
    obtain ⟨i, V, hV, hv, hsub⟩ := P.cylinder x U hU hx
    let : Nonempty (P.stage i).X := ⟨P.p i x⟩
    obtain ⟨d, hd, hpos, y, hy⟩ := h _ (P.stage i).T (P.belongs i)
      (P.minimal hT i) V hV ⟨_, hv⟩ ℓ hℓ
    obtain ⟨z, rfl⟩ := P.onto i y
    refine ⟨d, hd, hpos, z, fun j hj => hsub ?_⟩
    rw [Set.mem_preimage, (P.comm i).iterate_right (j*d) z]
    exact hy j hj

/-- Proposition 4.2, with the two external finite-stage characterizations
exhibited as hypotheses for the selected class K. -/
theorem proposition_4_2 (hpoint : NilBohrRecurrent S ↔ Pointwise K S)
    (hmultiple : Pointwise K S ↔ Multiple K S) :
    (NilBohrRecurrent S ↔ Pointwise (IsPro K) S) ∧
    (Pointwise (IsPro K) S ↔ Multiple (IsPro K) S) :=
  ⟨hpoint.trans pointwise_iff.symm, pointwise_iff.trans (hmultiple.trans multiple_iff.symm)⟩

end NilBohr.ProLimits
end

/-! ## NilBohr.FiniteVanDerWaerden -/

/-!
# A uniform finite-interval version of van der Waerden's theorem

The existing Hales--Jewett theorem supplies a finite dimension before a coloring
is chosen. Summing the letters of its words gives the bounded arithmetic
progression required in Section 3.7 of Alweiss--Farhangi, arXiv:2610.16605v4.

Unlike an application of the infinite-coloring version of van der Waerden's
theorem, the bound here is uniform over all colorings.
-/

section

namespace NilBohr

open Finset Combinatorics
open scoped BigOperators

namespace CombinatorialLine

variable {ι : Type*} [Fintype ι] {M : ℕ}

/-- The number of variable positions of a combinatorial line. -/
def step (l : Combinatorics.Line (Fin M) ι) : ℕ :=
  (Finset.univ.filter fun i => l.idxFun i = none).card

/-- The contribution of the fixed positions to the sum of the letters. -/
def base (l : Combinatorics.Line (Fin M) ι) : ℕ :=
  ∑ i, ((l.idxFun i).map Fin.val).getD 0

/-- Nondegeneracy of the combinatorial line gives a strictly positive AP step. -/
theorem step_pos (l : Combinatorics.Line (Fin M) ι) : 0 < step l := by
  classical
  obtain ⟨i, hi⟩ := l.proper
  exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩

/-- Summing the letters maps a combinatorial line to an arithmetic progression. -/
theorem sum_eq_base_add_mul (l : Combinatorics.Line (Fin M) ι) (j : Fin M) :
    (∑ i, (l j i).val) = base l + j.val * step l := by
  classical
  have hentry (i : ι) : (l j i).val =
      ((l.idxFun i).map Fin.val).getD 0 + if l.idxFun i = none then j.val else 0 := by
    cases hi : l.idxFun i with
    | none => simp [hi]
    | some a => simp [hi]
  simp_rw [hentry]
  rw [Finset.sum_add_distrib]
  congr 1
  simp [step, Finset.sum_ite, mul_comm]

/-- Every word has sum bounded by the dimension times the largest letter. -/
theorem sum_le_card_mul_pred (v : ι → Fin M) :
    (∑ i, (v i).val) ≤ Fintype.card ι * (M - 1) := by
  calc
    (∑ i, (v i).val) ≤ ∑ _i : ι, (M - 1) := by
      apply Finset.sum_le_sum
      intro i _
      have hi := (v i).isLt
      omega
    _ = Fintype.card ι * (M - 1) := by simp

end CombinatorialLine

/-- Uniform finite van der Waerden theorem. The bound `W` is chosen before the coloring;
the progression starts at a nonnegative integer and has a strictly positive difference. -/
theorem finite_vanDerWaerden (κ : Type*) [Finite κ] (M : ℕ) (hM : 0 < M) :
    ∃ W : ℕ, 0 < W ∧ ∀ c : ℕ → κ,
      ∃ b q : ℕ, 0 < q ∧ b + (M - 1) * q < W ∧
        ∀ j < M, c (b + j * q) = c b := by
  classical
  obtain ⟨ι, inst, hι⟩ :=
    Combinatorics.Line.exists_mono_in_high_dimension (Fin M) κ
  let _ : Fintype ι := inst
  refine ⟨Fintype.card ι * (M - 1) + 1, by omega, ?_⟩
  intro c
  obtain ⟨l, color, hl⟩ := hι (fun v => c (∑ i, (v i).val))
  let b := CombinatorialLine.base l
  let q := CombinatorialLine.step l
  have hq : 0 < q := CombinatorialLine.step_pos l
  have hsum (j : Fin M) : (∑ i, (l j i).val) = b + j.val * q :=
    CombinatorialLine.sum_eq_base_add_mul l j
  have hmono : ∀ j : ℕ, j < M → c (b + j * q) = color := by
    intro j hj
    rw [← hsum ⟨j, hj⟩]
    exact hl ⟨j, hj⟩
  have hbound : b + (M - 1) * q ≤ Fintype.card ι * (M - 1) := by
    let j : Fin M := ⟨M - 1, by omega⟩
    have hb := CombinatorialLine.sum_le_card_mul_pred (l j)
    rw [hsum j] at hb
    exact hb
  refine ⟨b, q, hq, by omega, ?_⟩
  intro j hj
  have hb : c b = color := by simpa using hmono 0 hM
  exact (hmono j hj).trans hb.symm

/-- The numerical-color version used for the auxiliary box coloring in the paper. -/
theorem finite_vanDerWaerden_fin (r M : ℕ) (hM : 0 < M) :
    ∃ W : ℕ, 0 < W ∧ ∀ c : ℕ → Fin r,
      ∃ b q : ℕ, 0 < q ∧ b + (M - 1) * q < W ∧
        ∀ j < M, c (b + j * q) = c b :=
  finite_vanDerWaerden (Fin r) M hM

/-- For progressions of length at least two, both the start and the step are bounded by
the same `W`. This makes the bounded-step denominator clearing in Section 3.7 explicit. -/
theorem finite_vanDerWaerden_bounded_step (r M : ℕ) (hM : 2 ≤ M) :
    ∃ W : ℕ, 0 < W ∧ ∀ c : ℕ → Fin r,
      ∃ b q : ℕ, b < W ∧ 0 < q ∧ q < W ∧ b + (M - 1) * q < W ∧
        ∀ j < M, c (b + j * q) = c b := by
  obtain ⟨W, hW, h⟩ := finite_vanDerWaerden_fin r M (by omega)
  refine ⟨W, hW, ?_⟩
  intro c
  obtain ⟨b, q, hq, hend, hmono⟩ := h c
  have hqle : q ≤ (M - 1) * q := by
    calc
      q = 1 * q := by simp
      _ ≤ (M - 1) * q := Nat.mul_le_mul_right q (by omega)
  exact ⟨b, q, by omega, hq, by omega, hend, hmono⟩

/-- A positive-start version, for the convention that the ambient integers start at one. -/
theorem finite_vanDerWaerden_positive_start (r M : ℕ) (hM : 0 < M) :
    ∃ W : ℕ, 0 < W ∧ ∀ c : ℕ → Fin r,
      ∃ b q : ℕ, 0 < b ∧ 0 < q ∧ b + (M - 1) * q < W ∧
        ∀ j < M, c (b + j * q) = c b := by
  obtain ⟨W, hW, h⟩ := finite_vanDerWaerden_fin r M hM
  refine ⟨W + 1, by omega, ?_⟩
  intro c
  obtain ⟨b, q, hq, hend, hmono⟩ := h (fun n => c (n + 1))
  refine ⟨b + 1, q, by omega, hq, by omega, ?_⟩
  intro j hj
  simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hmono j hj

end NilBohr
end

/-! ## NilBohr.BoxProgression -/

/-!
# A uniform progression in one small box

This is the auxiliary finite-box coloring in Proposition 3.7. The finite
van der Waerden bound is chosen before the real sequence. The progression
has a positive, uniformly bounded difference, and every coordinate stays
in an interval of width `1/P` along its first `M` sampled points.
-/

section

noncomputable section

namespace NilBohr.BoxProgression

/-- A bounded scalar determines one of finitely many equal-width bins.
The extra endpoint bin allows the closed input interval `[-1/2,1/2]`. -/
def boxIndex (P : ℕ) (x : ℝ) (hx : |x| ≤ 1 / 2) : Fin (P + 1) :=
  ⟨Nat.floor ((P : ℝ) * (x + 1 / 2)), by
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_of_le
    have hhi := (abs_le.mp hx).2
    nlinarith [Nat.cast_nonneg (α := ℝ) P]⟩

theorem boxIndex_interval (P : ℕ) (hP : 0 < P) (x : ℝ) (hx : |x| ≤ 1 / 2) :
    x ∈ Set.Icc ((boxIndex P x hx).val / (P : ℝ) - 1 / 2)
      ((boxIndex P x hx).val / (P : ℝ) - 1 / 2 + 1 / P) := by
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hxlo := (abs_le.mp hx).1
  have hnonneg : 0 ≤ (P : ℝ) * (x + 1 / 2) :=
    mul_nonneg hPR.le (by linarith)
  have hlo := Nat.floor_le hnonneg
  have hhi := Nat.lt_floor_add_one ((P : ℝ) * (x + 1 / 2))
  change x ∈ Set.Icc
    ((Nat.floor ((P : ℝ) * (x + 1 / 2)) : ℝ) / P - 1 / 2)
    ((Nat.floor ((P : ℝ) * (x + 1 / 2)) : ℝ) / P - 1 / 2 + 1 / P)
  have hlo' : (Nat.floor ((P : ℝ) * (x + 1 / 2)) : ℝ) / P ≤ x + 1 / 2 := by
    apply (div_le_iff₀ hPR).mpr
    nlinarith
  have hhi' : x + 1 / 2 <
      ((Nat.floor ((P : ℝ) * (x + 1 / 2)) : ℝ) + 1) / P := by
    apply (lt_div_iff₀ hPR).mpr
    nlinarith
  rw [add_div] at hhi'
  constructor <;> linarith

/-- Uniform extraction of a bounded-step progression lying in one fine
coordinate box. The number of coordinates, `P`, and `M` determine `W`,
independently of every value of the sequence. -/
theorem finite_box_progression (ι : Type*) [Fintype ι]
    (P M : ℕ) (hP : 0 < P) (hM : 2 ≤ M) :
    ∃ W : ℕ, 0 < W ∧ ∀ R : ℕ → ι → ℝ,
      (∀ k i, |R k i| ≤ 1 / 2) →
      ∃ b q : ℕ, b < W ∧ 0 < q ∧ q < W ∧ b + (M - 1) * q < W ∧
        ∃ lo : ι → ℝ, ∀ k : ℕ, k < M → ∀ i,
          R (b + k * q) i ∈ Set.Icc (lo i) (lo i + 1 / (P : ℝ)) := by
  classical
  obtain ⟨W, hW, hmono⟩ := finite_vanDerWaerden (ι → Fin (P + 1)) M (by omega)
  refine ⟨W, hW, ?_⟩
  intro R hR
  let coloring : ℕ → ι → Fin (P + 1) := fun k i => boxIndex P (R k i) (hR k i)
  obtain ⟨b, q, hq, hend, hconstant⟩ := hmono coloring
  have hqle : q ≤ (M - 1) * q := by
    calc
      q = 1 * q := by simp
      _ ≤ (M - 1) * q := Nat.mul_le_mul_right q (by omega)
  refine ⟨b, q, by omega, hq, by omega, hend,
    (fun i => ((coloring b i).val : ℝ) / P - 1 / 2), ?_⟩
  intro k hk i
  have hindex := congrArg (fun f : ι → Fin (P + 1) => (f i).val) (hconstant k hk)
  have hb := boxIndex_interval P hP (R (b + k * q) i) (hR (b + k * q) i)
  change R (b + k * q) i ∈ Set.Icc
    (((coloring (b + k * q) i).val : ℝ) / P - 1 / 2)
    (((coloring (b + k * q) i).val : ℝ) / P - 1 / 2 + 1 / P) at hb
  simpa only [hindex] using hb

end NilBohr.BoxProgression
end
end

/-! ## NilBohr.WeightedMatrices -/

/-!
# Weighted coefficient extraction for upper triangular polynomial matrices

The cumulative weights `a` encode the paper's weights by `w(i,j)=a(j)-a(i)`.
The main identity is the multiplicativity assertion in Lemma 3.1. No
commutative approximation of matrix multiplication is made.
-/

section

noncomputable section

namespace NilBohr.WeightedMatrices

open Polynomial Matrix
open scoped BigOperators

variable {n : ℕ}

def Upper {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j, j < i → A i j = 0

def DegreeBound (a : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ[X]) : Prop :=
  ∀ i j, (A i j).natDegree ≤ a j - a i

def extract (a : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ[X]) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (A i j).coeff (a j - a i)

def dilate (a : Fin n → ℕ) (u : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => u ^ (a j - a i) * A i j

theorem weight_add (a : Fin n → ℕ) (ha : Monotone a)
    {i k j : Fin n} (hik : i ≤ k) (hkj : k ≤ j) :
    (a k - a i) + (a j - a k) = a j - a i := by
  have h₁ := ha hik
  have h₂ := ha hkj
  omega

theorem upper_mul {R : Type*} [Semiring R]
    (A B : Matrix (Fin n) (Fin n) R) (hA : Upper A) (hB : Upper B) :
    Upper (A * B) := by
  intro i j hji
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k hk
  by_cases hki : k < i
  · rw [hA i k hki, zero_mul]
  · have hjk : j < k := lt_of_lt_of_le hji (le_of_not_gt hki)
    rw [hB k j hjk, mul_zero]

theorem degreeBound_mul (a : Fin n → ℕ) (ha : Monotone a)
    (A B : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : Upper A) (hB : Upper B) (hdA : DegreeBound a A) (hdB : DegreeBound a B) :
    DegreeBound a (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  by_cases hik : i ≤ k
  · by_cases hkj : k ≤ j
    · calc
        (A i k * B k j).natDegree ≤ (A i k).natDegree + (B k j).natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ (a k - a i) + (a j - a k) := Nat.add_le_add (hdA i k) (hdB k j)
        _ = a j - a i := weight_add a ha hik hkj
    · simp [hB k j (lt_of_not_ge hkj)]
  · simp [hA i k (lt_of_not_ge hik)]

/-- Weighted leading coefficient extraction is multiplicative, including all
noncommutative cross terms of the matrix product (Lemma 3.1). -/
theorem extract_mul (a : Fin n → ℕ) (ha : Monotone a)
    (A B : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : Upper A) (hB : Upper B) (hdA : DegreeBound a A) (hdB : DegreeBound a B) :
    extract a (A * B) = extract a A * extract a B := by
  ext i j
  simp only [extract, Matrix.mul_apply, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hik : i ≤ k
  · by_cases hkj : k ≤ j
    · rw [← weight_add a ha hik hkj]
      exact Polynomial.coeff_mul_add_eq_of_natDegree_le (hdA i k) (hdB k j)
    · simp [hB k j (lt_of_not_ge hkj)]
  · simp [hA i k (lt_of_not_ge hik)]

theorem dilate_mul (a : Fin n → ℕ) (ha : Monotone a) (u : ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) (hA : Upper A) (hB : Upper B) :
    dilate a u (A * B) = dilate a u A * dilate a u B := by
  ext i j
  simp only [dilate, Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hik : i ≤ k
  · by_cases hkj : k ≤ j
    · rw [← weight_add a ha hik hkj, pow_add]
      ring
    · simp [hB k j (lt_of_not_ge hkj)]
  · simp [hA i k (lt_of_not_ge hik)]

theorem dilate_dilate (a : Fin n → ℕ) (u v : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    dilate a u (dilate a v A) = dilate a (u * v) A := by
  ext i j
  simp [dilate, mul_pow, mul_assoc]

@[simp] theorem dilate_one (a : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    dilate a 1 A = A := by
  ext i j
  simp [dilate]

theorem dilate_inv (a : Fin n → ℕ) (u : ℝ) (hu : u ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    dilate a u⁻¹ (dilate a u A) = A := by
  rw [dilate_dilate, inv_mul_cancel₀ hu, dilate_one]

/-- Affine substitution scales the coefficient of a prescribed upper degree
bound by the corresponding power of the slope, including when the true degree
is smaller. This is equation (3.5)'s scalar identity. -/
theorem coeff_comp_affine (p : ℝ[X]) (w : ℕ) (hp : p.natDegree ≤ w)
    (b q : ℝ) (hq : q ≠ 0) :
    (p.comp (C q * X + C b)).coeff w = q ^ w * p.coeff w := by
  have hlin : (C q * X + C b).natDegree = 1 := Polynomial.natDegree_linear hq
  rcases lt_or_eq_of_le hp with hlt | heq
  · have hcomp : (p.comp (C q * X + C b)).natDegree < w := by
      calc
        (p.comp (C q * X + C b)).natDegree ≤ p.natDegree *
            (C q * X + C b).natDegree := Polynomial.natDegree_comp_le
        _ = p.natDegree := by rw [hlin, mul_one]
        _ < w := hlt
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hcomp,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  · have h := p.coeff_comp_degree_mul_degree (by rw [hlin]; decide)
    rw [hlin, mul_one, Polynomial.leadingCoeff_linear hq] at h
    rw [← heq, Polynomial.coeff_natDegree]
    exact h.trans (mul_comm _ _)

def affine (A : Matrix (Fin n) (Fin n) ℝ[X]) (b q : ℝ) :
    Matrix (Fin n) (Fin n) ℝ[X] :=
  fun i j => (A i j).comp (C q * X + C b)

theorem upper_affine (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : Upper A)
    (b q : ℝ) : Upper (affine A b q) := by
  intro i j hji
  simp [affine, hA i j hji]

theorem degreeBound_affine (a : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : DegreeBound a A) (b q : ℝ) : DegreeBound a (affine A b q) := by
  intro i j
  calc
    ((A i j).comp (C q * X + C b)).natDegree ≤
        (A i j).natDegree * (C q * X + C b).natDegree := Polynomial.natDegree_comp_le
    _ ≤ (A i j).natDegree * 1 :=
      Nat.mul_le_mul_left _ Polynomial.natDegree_linear_le
    _ ≤ a j - a i := by simpa using hA i j

/-- The second identity in (3.5). -/
theorem extract_affine (a : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : DegreeBound a A) (b q : ℝ) (hq : q ≠ 0) :
    extract a (affine A b q) = dilate a q (extract a A) := by
  ext i j
  exact coeff_comp_affine (A i j) (a j - a i) (hA i j) b q hq

/-- Constant unitriangular matrices extract to the identity when off-diagonal
weights are strictly positive, as asserted in Lemma 3.1. -/
theorem extract_constant (a : Fin n → ℕ) (ha : StrictMono a)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Upper A) (hdiag : ∀ i, A i i = 1) :
    extract a (fun i j => C (A i j)) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [extract, hdiag]
  · rcases lt_or_gt_of_ne hij with hij' | hji
    · have hw : a j - a i ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (ha hij'))
      simp [extract, Polynomial.coeff_C, hw, hij]
    · simp [extract, hA i j hji, hij]

end NilBohr.WeightedMatrices
end
end

/-! ## NilBohr.FiniteDifferences -/

/-!
# Scalar finite differences for the nil-Bohr recurrence argument

This file formalizes scalar ingredients used in Section 3.4 and the polynomial-rounding
argument of Alweiss--Farhangi, arXiv:2610.16605v4. In particular, integrality is always
integrality of a real value, not integrality of all polynomial coefficients.
-/

section

namespace NilBohr

/-- A real number is integral if it is the image of an integer. -/
def IsIntegralReal (x : ℝ) : Prop := ∃ z : ℤ, (z : ℝ) = x

namespace IsIntegralReal

theorem zero : IsIntegralReal 0 := ⟨0, by norm_num⟩

theorem intCast (z : ℤ) : IsIntegralReal (z : ℝ) := ⟨z, rfl⟩

theorem add {x y : ℝ} (hx : IsIntegralReal x) (hy : IsIntegralReal y) :
    IsIntegralReal (x + y) := by
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  exact ⟨a + b, by push_cast; rfl⟩

theorem neg {x : ℝ} (hx : IsIntegralReal x) : IsIntegralReal (-x) := by
  rcases hx with ⟨a, rfl⟩
  exact ⟨-a, by push_cast; rfl⟩

theorem sub {x y : ℝ} (hx : IsIntegralReal x) (hy : IsIntegralReal y) :
    IsIntegralReal (x - y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem mul {x y : ℝ} (hx : IsIntegralReal x) (hy : IsIntegralReal y) :
    IsIntegralReal (x * y) := by
  rcases hx with ⟨a, rfl⟩
  rcases hy with ⟨b, rfl⟩
  exact ⟨a * b, by push_cast; rfl⟩

theorem zsmul {x : ℝ} (hx : IsIntegralReal x) (z : ℤ) :
    IsIntegralReal (z • x) := by
  simpa only [zsmul_eq_mul] using (intCast z).mul hx

theorem sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, IsIntegralReal (f i)) : IsIntegralReal (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- The elementary rigidity fact used in the rounding lemma. -/
theorem eq_zero_of_abs_lt_one {x : ℝ} (hx : IsIntegralReal x) (hsmall : |x| < 1) :
    x = 0 := by
  rcases hx with ⟨z, rfl⟩
  have hz : (-1 : ℝ) < (z : ℝ) ∧ (z : ℝ) < 1 := abs_lt.mp hsmall
  have hz' : (-1 : ℤ) < z ∧ z < 1 := by exact_mod_cast hz
  have : z = 0 := by omega
  simp [this]

end IsIntegralReal

/-- Integrality of the finitely many samples implies integrality of their finite difference. -/
theorem fwdDiff_iter_integral_of_samples (f : ℝ → ℝ) (h x : ℝ) (n : ℕ)
    (hf : ∀ i ≤ n, IsIntegralReal (f (x + i • h))) :
    IsIntegralReal (((fwdDiff h)^[n]) f x) := by
  rw [fwdDiff_iter_eq_sum_shift]
  apply IsIntegralReal.sum
  intro i hi
  exact (hf i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).zsmul _

/-- Explicit forward-difference recursion, with the shift outside the iterated operator. -/
theorem fwdDiff_iter_succ_apply (f : ℝ → ℝ) (h x : ℝ) (n : ℕ) :
    ((fwdDiff h)^[n + 1]) f x =
      ((fwdDiff h)^[n]) f (x + h) - ((fwdDiff h)^[n]) f x := by
  rw [Function.iterate_succ_apply']
  rfl

/-- A uniform sample bound gives the standard power-of-two bound for a finite difference. -/
theorem abs_fwdDiff_iter_le_of_samples (f : ℝ → ℝ) (h x B : ℝ) (n : ℕ)
    (hf : ∀ i ≤ n, |f (x + i • h)| ≤ B) :
    |((fwdDiff h)^[n]) f x| ≤ (2 : ℝ) ^ n * B := by
  induction n generalizing x with
  | zero => simpa using hf 0 (Nat.zero_le 0)
  | succ n ih =>
      rw [fwdDiff_iter_succ_apply]
      have hleft : |((fwdDiff h)^[n]) f (x + h)| ≤ (2 : ℝ) ^ n * B := by
        apply ih
        intro i hi
        have hs := hf (i + 1) (by omega)
        simpa only [add_nsmul, one_nsmul, add_assoc, add_left_comm, add_comm] using hs
      have hright : |((fwdDiff h)^[n]) f x| ≤ (2 : ℝ) ^ n * B :=
        ih x fun i hi => hf i (by omega)
      calc
        |((fwdDiff h)^[n]) f (x + h) - ((fwdDiff h)^[n]) f x| ≤
            |((fwdDiff h)^[n]) f (x + h)| + |((fwdDiff h)^[n]) f x| := abs_sub _ _
        _ ≤ 2 ^ n * B + 2 ^ n * B := add_le_add hleft hright
        _ = 2 ^ (n + 1) * B := by ring

/-- A positive-order finite difference is unchanged by subtracting a constant. -/
theorem fwdDiff_iter_sub_const (f : ℝ → ℝ) (h c : ℝ) (n : ℕ) (hn : 0 < n) :
    ((fwdDiff h)^[n]) (fun x => f x - c) = ((fwdDiff h)^[n]) f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
  congr 1
  funext x
  simp only [fwdDiff]
  ring

/-- Interval bounds give a power-of-two bound independently of the interval's location. -/
theorem abs_fwdDiff_iter_le_of_interval (f : ℝ → ℝ) (h x a ξ : ℝ) (n : ℕ)
    (hn : 0 < n) (hf : ∀ i ≤ n, f (x + i • h) ∈ Set.Icc a (a + ξ)) :
    |((fwdDiff h)^[n]) f x| ≤ (2 : ℝ) ^ n * ξ := by
  rw [← fwdDiff_iter_sub_const f h a n hn]
  apply abs_fwdDiff_iter_le_of_samples
  intro i hi
  obtain ⟨hlo, hhi⟩ := hf i hi
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

/-- An integral finite difference of samples in a sufficiently short interval vanishes. -/
theorem fwdDiff_iter_eq_zero_of_integral_of_interval (f : ℝ → ℝ)
    (h x a ξ : ℝ) (n : ℕ) (hn : 0 < n)
    (hint : IsIntegralReal (((fwdDiff h)^[n]) f x))
    (hf : ∀ i ≤ n, f (x + i • h) ∈ Set.Icc a (a + ξ))
    (hsmall : (2 : ℝ) ^ n * ξ < 1) :
    ((fwdDiff h)^[n]) f x = 0 := by
  apply hint.eq_zero_of_abs_lt_one
  exact lt_of_le_of_lt (abs_fwdDiff_iter_le_of_interval f h x a ξ n hn hf) hsmall

/-- A degree upper bound, including the zero polynomial, forces the next difference to vanish. -/
theorem polynomial_fwdDiff_iter_eq_zero (p : Polynomial ℝ) (d : ℕ)
    (hdeg : p.natDegree ≤ d) :
    ((fwdDiff (1 : ℝ))^[d + 1]) p.eval = 0 := by
  exact Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by omega)

/-- Iterated differences respect subtraction. -/
theorem fwdDiff_iter_sub (f g : ℝ → ℝ) (h : ℝ) (n : ℕ) :
    ((fwdDiff h)^[n]) (fun x => f x - g x) =
      fun x => ((fwdDiff h)^[n]) f x - ((fwdDiff h)^[n]) g x := by
  have heq : (fun x => f x - g x) = f + (-1 : ℝ) • g := by
    ext x
    simp [sub_eq_add_neg]
  rw [heq, fwdDiff_iter_add, fwdDiff_iter_const_smul]
  ext x
  simp [sub_eq_add_neg]

/-- The scalar rigidity step in Lemma 3.2: integral errors against a degree-`d`
polynomial make the next difference integral, and a short common interval makes it zero. -/
theorem polynomial_rounding_difference_eq_zero (p : Polynomial ℝ) (d : ℕ)
    (hdeg : p.natDegree ≤ d) (r : ℝ → ℝ) (x a ξ : ℝ)
    (herr : ∀ i ≤ d + 1, IsIntegralReal (r (x + i) - p.eval (x + i)))
    (hbox : ∀ i ≤ d + 1, r (x + i) ∈ Set.Icc a (a + ξ))
    (hsmall : (2 : ℝ) ^ (d + 1) * ξ < 1) :
    ((fwdDiff (1 : ℝ))^[d + 1]) r x = 0 := by
  have hint := fwdDiff_iter_integral_of_samples (fun y => r y - p.eval y) 1 x
    (d + 1) (by simpa using herr)
  rw [fwdDiff_iter_sub, polynomial_fwdDiff_iter_eq_zero p d hdeg] at hint
  simp only [Pi.zero_apply, sub_zero] at hint
  apply fwdDiff_iter_eq_zero_of_integral_of_interval r 1 x a ξ (d + 1)
    (by omega) hint
  · simpa using hbox
  · exact hsmall

/-- Integrality of the first degree-plus-one values forces factorial integrality of the
leading coefficient. This is equation (3.12), with the actual degree. -/
theorem factorial_mul_leadingCoeff_integral (p : Polynomial ℝ)
    (hp : ∀ i ≤ p.natDegree, IsIntegralReal (p.eval (i : ℝ))) :
    IsIntegralReal ((p.natDegree.factorial : ℝ) * p.leadingCoeff) := by
  have hint := fwdDiff_iter_integral_of_samples p.eval 1 0 p.natDegree (by
    intro i hi
    simpa using hp i hi)
  rw [Polynomial.fwdDiff_iter_degree_eq_factorial] at hint
  simpa [mul_comm] using hint

/-- The same factorial integrality statement for a prescribed degree upper bound. -/
theorem factorial_mul_coeff_integral (p : Polynomial ℝ) (d : ℕ)
    (hdeg : p.natDegree ≤ d)
    (hp : ∀ i ≤ d, IsIntegralReal (p.eval (i : ℝ))) :
    IsIntegralReal ((d.factorial : ℝ) * p.coeff d) := by
  rcases lt_or_eq_of_le hdeg with hlt | heq
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    exact IsIntegralReal.zero
  · subst d
    simpa only [Polynomial.coeff_natDegree] using factorial_mul_leadingCoeff_integral p hp

/-- An integral initial value and integral first differences propagate in both directions
along the integers. In particular, negative integer arguments are not omitted. -/
theorem integral_on_int_of_integral_fwdDiff (f : ℝ → ℝ)
    (hzero : IsIntegralReal (f 0))
    (hdiff : ∀ z : ℤ, IsIntegralReal (fwdDiff (1 : ℝ) f (z : ℝ))) :
    ∀ z : ℤ, IsIntegralReal (f (z : ℝ)) := by
  intro z
  refine Int.inductionOn' z 0 ?_ ?_ ?_
  · simpa using hzero
  · intro k _ hk
    have heq : f ((k + 1 : ℤ) : ℝ) = f (k : ℝ) + fwdDiff 1 f (k : ℝ) := by
      simp only [fwdDiff, Int.cast_add, Int.cast_one]
      ring
    rw [heq]
    exact hk.add (hdiff k)
  · intro k _ hk
    have heq : f ((k - 1 : ℤ) : ℝ) =
        f (k : ℝ) - fwdDiff 1 f ((k - 1 : ℤ) : ℝ) := by
      simp only [fwdDiff, Int.cast_sub, Int.cast_one, sub_add_cancel]
      ring
    rw [heq]
    exact hk.sub (hdiff (k - 1))

/-- Vanishing high differences and an integral initial block imply integrality on all
integers. This form does not assume that `f` itself is an ordinary polynomial. -/
theorem integral_on_int_of_vanishing_difference (f : ℝ → ℝ) (d : ℕ)
    (hvanish : ((fwdDiff (1 : ℝ))^[d + 1]) f = 0)
    (hsamples : ∀ i ≤ d, IsIntegralReal (f (i : ℝ))) :
    ∀ z : ℤ, IsIntegralReal (f (z : ℝ)) := by
  induction d generalizing f with
  | zero =>
      apply integral_on_int_of_integral_fwdDiff f (by simpa using hsamples 0 (by omega))
      intro z
      have hz := congrFun hvanish (z : ℝ)
      simp only [Nat.zero_add, Function.iterate_one, Pi.zero_apply] at hz
      rw [hz]
      exact IsIntegralReal.zero
  | succ d ih =>
      apply integral_on_int_of_integral_fwdDiff f (by simpa using hsamples 0 (by omega))
      apply ih (fwdDiff (1 : ℝ) f)
      · simpa only [Function.iterate_succ_apply] using hvanish
      · intro i hi
        have hnext := hsamples (i + 1) (by omega)
        have hcurrent := hsamples i (by omega)
        simpa only [fwdDiff, Nat.cast_add, Nat.cast_one] using hnext.sub hcurrent

/-- A real polynomial of degree at most `d` which is integral at `0,...,d` is integral
at every integer. This includes the negative integers and requires no assumption on
the integrality of its monomial coefficients. -/
theorem polynomial_integral_on_int_of_initial_samples (p : Polynomial ℝ) (d : ℕ)
    (hdeg : p.natDegree ≤ d)
    (hsamples : ∀ i ≤ d, IsIntegralReal (p.eval (i : ℝ))) :
    ∀ z : ℤ, IsIntegralReal (p.eval (z : ℝ)) := by
  exact integral_on_int_of_vanishing_difference p.eval d
    (polynomial_fwdDiff_iter_eq_zero p d hdeg) hsamples

/-- Separate the last sample in the finite-difference formula. Its coefficient is one. -/
theorem fwdDiff_iter_eq_partial_sum (f : ℝ → ℝ) (x : ℝ) (n : ℕ) :
    ((fwdDiff (1 : ℝ))^[n]) f x =
      (∑ i ∈ Finset.range n,
        ((-1 : ℤ) ^ (n - i) * n.choose i) • f (x + i)) + f (x + n) := by
  rw [fwdDiff_iter_eq_sum_shift, Finset.sum_range_succ]
  simp

/-- A finite sequence is determined by its first `d + 1` values and its vanishing
differences of order `d + 1`. This is the uniqueness step in finite interpolation. -/
theorem finite_sequence_zero_of_differences (f : ℝ → ℝ) (d M : ℕ)
    (hstart : ∀ i ≤ d, f (i : ℝ) = 0)
    (hdiff : ∀ i : ℕ, i + d + 1 < M →
      ((fwdDiff (1 : ℝ))^[d + 1]) f (i : ℝ) = 0) :
    ∀ i < M, f (i : ℝ) = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hnd : n ≤ d
      · exact hstart n hnd
      · let b := n - (d + 1)
        have hbn : b + (d + 1) = n := by dsimp [b]; omega
        have hz := hdiff b (by omega)
        rw [fwdDiff_iter_eq_partial_sum] at hz
        have hsum : (∑ i ∈ Finset.range (d + 1),
            ((-1 : ℤ) ^ (d + 1 - i) * (d + 1).choose i) • f ((b : ℝ) + i)) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hin : b + i < n := by have := Finset.mem_range.mp hi; omega
          have hfi := ih (b + i) hin (by omega)
          rw [← Nat.cast_add, hfi, smul_zero]
        rw [hsum, zero_add, ← Nat.cast_add, hbn] at hz
        exact hz

/-- Two finite sequences with the same initial block and vanishing high differences agree. -/
theorem finite_sequences_eq_of_differences (f g : ℝ → ℝ) (d M : ℕ)
    (hstart : ∀ i ≤ d, f (i : ℝ) = g (i : ℝ))
    (hf : ∀ i : ℕ, i + d + 1 < M →
      ((fwdDiff (1 : ℝ))^[d + 1]) f (i : ℝ) = 0)
    (hg : ∀ i : ℕ, i + d + 1 < M →
      ((fwdDiff (1 : ℝ))^[d + 1]) g (i : ℝ) = 0) :
    ∀ i < M, f (i : ℝ) = g (i : ℝ) := by
  have hzero := finite_sequence_zero_of_differences (fun x => f x - g x) d M
    (by intro i hi; simp [hstart i hi]) (by
      intro i hi
      rw [fwdDiff_iter_sub]
      simp only [hf i hi, hg i hi, sub_self])
  intro i hi
  exact sub_eq_zero.mp (hzero i hi)

/-- A finite block with vanishing differences of order `d + 1` agrees with an ordinary
polynomial of degree at most `d`. -/
theorem finite_polynomial_interpolation (f : ℝ → ℝ) (d M : ℕ)
    (hdiff : ∀ i : ℕ, i + d + 1 < M →
      ((fwdDiff (1 : ℝ))^[d + 1]) f (i : ℝ) = 0) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ d ∧ ∀ i < M, q.eval (i : ℝ) = f (i : ℝ) := by
  classical
  let q := Lagrange.interpolate (Finset.range (d + 1)) (fun i : ℕ => (i : ℝ))
    (fun i => f (i : ℝ))
  have hinj : Set.InjOn (fun i : ℕ => (i : ℝ)) (Finset.range (d + 1)) := by
    intro i _ j _ hij
    change (i : ℝ) = (j : ℝ) at hij
    exact_mod_cast hij
  have hdegree : q.degree ≤ (d : WithBot ℕ) := by
    simpa only [q, Finset.card_range, Nat.add_sub_cancel] using
      Lagrange.degree_interpolate_le (fun i : ℕ => f (i : ℝ)) hinj
  have hnat : q.natDegree ≤ d := Polynomial.natDegree_le_of_degree_le hdegree
  refine ⟨q, hnat, ?_⟩
  apply finite_sequences_eq_of_differences q.eval f d M
  · intro i hi
    exact Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_range.mpr (by omega))
  · intro i _
    have hz := congrFun (polynomial_fwdDiff_iter_eq_zero q d hnat) (i : ℝ)
    simpa using hz
  · exact hdiff

/-- The scalar polynomial-rounding construction: a short-interval representative sequence
modulo an ordinary polynomial has an ordinary polynomial lift, with globally integer-valued
correction and factorial-integral top coefficient. -/
theorem scalar_polynomial_rounding (p : Polynomial ℝ) (d M : ℕ)
    (hdeg : p.natDegree ≤ d) (hM : d < M) (r : ℝ → ℝ) (a ξ : ℝ)
    (herr : ∀ i < M, IsIntegralReal (r (i : ℝ) - p.eval (i : ℝ)))
    (hbox : ∀ i < M, r (i : ℝ) ∈ Set.Icc a (a + ξ))
    (hsmall : (2 : ℝ) ^ (d + 1) * ξ < 1) :
    ∃ q c : Polynomial ℝ,
      q.natDegree ≤ d ∧ c.natDegree ≤ d ∧ p + c = q ∧
      (∀ i < M, q.eval (i : ℝ) = r (i : ℝ)) ∧
      (∀ z : ℤ, IsIntegralReal (c.eval (z : ℝ))) ∧
      IsIntegralReal ((d.factorial : ℝ) * c.coeff d) := by
  have hdiff : ∀ i : ℕ, i + d + 1 < M →
      ((fwdDiff (1 : ℝ))^[d + 1]) r (i : ℝ) = 0 := by
    intro i hi
    apply polynomial_rounding_difference_eq_zero p d hdeg r (i : ℝ) a ξ
    · intro j hj
      simpa only [← Nat.cast_add] using herr (i + j) (by omega)
    · intro j hj
      simpa only [← Nat.cast_add] using hbox (i + j) (by omega)
    · exact hsmall
  obtain ⟨q, hq, hmatch⟩ := finite_polynomial_interpolation r d M hdiff
  let c := q - p
  have hc : c.natDegree ≤ d := (Polynomial.natDegree_sub_le _ _).trans (max_le hq hdeg)
  have hcinit : ∀ i ≤ d, IsIntegralReal (c.eval (i : ℝ)) := by
    intro i hi
    simpa only [c, Polynomial.eval_sub, hmatch i (by omega)] using herr i (by omega)
  refine ⟨q, c, hq, hc, ?_, hmatch,
    polynomial_integral_on_int_of_initial_samples c d hc hcinit,
    factorial_mul_coeff_integral c d hc hcinit⟩
  dsimp [c]
  ring

/-- Regression example for the distinction emphasized in Section 3.4:
`(t²-t)/2` is integer-valued at every integer, including negative integers. -/
theorem binomial_two_values_integral (z : ℤ) :
    IsIntegralReal (((z : ℝ) ^ 2 - (z : ℝ)) / 2) := by
  let p : Polynomial ℝ := (Polynomial.X ^ 2 - Polynomial.X) * Polynomial.C (1 / 2)
  have hp : p.natDegree ≤ 2 := by
    dsimp [p]
    compute_degree
  have hinit : ∀ i : ℕ, i ≤ 2 → IsIntegralReal (p.eval (i : ℝ)) := by
    intro i hi
    interval_cases i <;> norm_num [p, IsIntegralReal]
  have hz := polynomial_integral_on_int_of_initial_samples p 2 hp hinit z
  simpa [p, div_eq_mul_inv] using hz

/-- The leading coefficient in the preceding integer-valued example is not integral. -/
theorem half_not_integral : ¬ IsIntegralReal (1 / 2 : ℝ) := by
  intro h
  have hz := h.eq_zero_of_abs_lt_one (by norm_num)
  norm_num at hz

end NilBohr
end

/-! ## NilBohr.PolynomialRounding -/

/-!
# Polynomial rounding for upper unitriangular matrices

This file supplies the triangular induction in Lemma 3.2. The input includes
integer unitriangular corrections at the sampled times; the separate existence
of a chosen fundamental-domain representative is not assumed as an axiom.
-/

section

noncomputable section

namespace NilBohr.PolynomialRounding

open Polynomial Matrix WeightedMatrices
open scoped BigOperators

variable {n : ℕ}

def UnitUpper {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  Upper A ∧ ∀ i, A i i = 1

def evalMat (A : Matrix (Fin n) (Fin n) ℝ[X]) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => (A i j).eval t

def IntegralMatrix (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, IsIntegralReal (A i j)

def IntegerValued (A : Matrix (Fin n) (Fin n) ℝ[X]) : Prop :=
  ∀ z : ℤ, IntegralMatrix (evalMat A (z : ℝ))

@[simp] theorem evalMat_mul (A B : Matrix (Fin n) (Fin n) ℝ[X]) (t : ℝ) :
    evalMat (A * B) t = evalMat A t * evalMat B t := by
  ext i j
  simp [evalMat, Matrix.mul_apply, Polynomial.eval_finsetSum]

theorem unitUpper_one {R : Type*} [Semiring R] :
    UnitUpper (1 : Matrix (Fin n) (Fin n) R) := by
  constructor
  · intro i j hji
    simp [ne_of_gt hji]
  · intro i
    simp

theorem unitUpper_evalMat (A : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : UnitUpper A) (t : ℝ) : UnitUpper (evalMat A t) := by
  constructor
  · intro i j hji
    simp [evalMat, hA.1 i j hji]
  · intro i
    simp [evalMat, hA.2 i]

theorem unitUpper_mul {R : Type*} [Semiring R]
    (A B : Matrix (Fin n) (Fin n) R) (hA : UnitUpper A) (hB : UnitUpper B) :
    UnitUpper (A * B) := by
  refine ⟨upper_mul A B hA.1 hB.1, ?_⟩
  intro i
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [hA.2 i, hB.2 i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hki | hik
    · simp [hA.1 i k hki]
    · simp [hB.1 k i hik]
  · simp

theorem degreeBound_one (a : Fin n → ℕ) :
    DegreeBound a (1 : Matrix (Fin n) (Fin n) ℝ[X]) := by
  intro i j
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem integerValued_one :
    IntegerValued (1 : Matrix (Fin n) (Fin n) ℝ[X]) := by
  intro z i j
  by_cases hij : i = j
  · simpa [evalMat, Matrix.one_apply, hij] using IsIntegralReal.intCast (1 : ℤ)
  · simpa [evalMat, Matrix.one_apply, hij] using IsIntegralReal.zero

/-- All coordinates other than the current one only use later rows in a fixed
column. This is the algebraic reason the rounding induction is triangular. -/
theorem mul_entry_sub_eq (A B C : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) (i j : Fin n)
    (hmatch : ∀ k, i < k → B k j = C k j) :
    (A * B) i j - B i j = (A * C) i j - C i j := by
  have hdiff : (A * B) i j - (A * C) i j = B i j - C i j := by
    simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp [hA.2 i]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hki | hik
      · simp [hA.1 i k hki]
      · simp [hmatch k hik]
    · simp
  linarith

/-- One entry of a new row can be rounded once all later rows have been
rounded. The correction produced here is integer-valued at every integer,
not merely on the original finite sampling interval. -/
theorem round_entry (a : Fin n → ℕ) (ha : Monotone a)
    (A C : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : UnitUpper A) (hC : UnitUpper C)
    (hdA : DegreeBound a A) (hdC : DegreeBound a C)
    (M : ℕ) (Λ R : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hΛ : ∀ t < M, IntegralMatrix (Λ (t : ℝ)))
    (hprod : ∀ t < M, evalMat A (t : ℝ) * Λ (t : ℝ) = R (t : ℝ))
    (i j : Fin n) (hM : a j - a i < M) (lo ξ : ℝ)
    (hbox : ∀ t < M, R (t : ℝ) i j ∈ Set.Icc lo (lo + ξ))
    (hsmall : (2 : ℝ) ^ (a j - a i + 1) * ξ < 1)
    (hmatch : ∀ k, i < k → ∀ t < M,
      (C k j).eval (t : ℝ) = Λ (t : ℝ) k j) :
    ∃ c : ℝ[X], c.natDegree ≤ a j - a i ∧
      (∀ z : ℤ, IsIntegralReal (c.eval (z : ℝ))) ∧
      ∀ t < M, c.eval (t : ℝ) = Λ (t : ℝ) i j := by
  let p := (A * C) i j - C i j
  have hp : p.natDegree ≤ a j - a i :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (degreeBound_mul a ha A C hA.1 hC.1 hdA hdC i j) (hdC i j))
  have herror : ∀ t < M,
      R (t : ℝ) i j - p.eval (t : ℝ) = Λ (t : ℝ) i j := by
    intro t ht
    have hsplit := mul_entry_sub_eq (evalMat A (t : ℝ))
      (evalMat C (t : ℝ)) (Λ (t : ℝ)) (unitUpper_evalMat A hA _) i j
      (fun k hik => hmatch k hik t ht)
    rw [← evalMat_mul, hprod t ht] at hsplit
    simp only [evalMat] at hsplit
    simp only [p, Polynomial.eval_sub]
    linarith
  obtain ⟨q, c, _, hc, hpq, hq, hcint, _⟩ :=
    scalar_polynomial_rounding p (a j - a i) M hp hM
      (fun x => R x i j) lo ξ
      (by intro t ht; rw [herror t ht]; exact hΛ t ht i j) hbox hsmall
  refine ⟨c, hc, hcint, ?_⟩
  intro t ht
  have heval := congrArg (fun f : ℝ[X] => f.eval (t : ℝ)) hpq
  simp only [Polynomial.eval_add, hq t ht] at heval
  linarith [herror t ht]

/-- Finite integer corrections are the samples of a globally integer-valued
unitriangular polynomial matrix. The proof proceeds upwards through rows,
equivalently following the triangular dependency order of the entries. -/
theorem polynomial_correction (a : Fin n → ℕ) (ha : Monotone a)
    (A : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : UnitUpper A) (hdA : DegreeBound a A)
    (M : ℕ) (Λ R : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hunit : ∀ t < M, UnitUpper (Λ (t : ℝ)))
    (hint : ∀ t < M, IntegralMatrix (Λ (t : ℝ)))
    (hprod : ∀ t < M, evalMat A (t : ℝ) * Λ (t : ℝ) = R (t : ℝ))
    (lo : Matrix (Fin n) (Fin n) ℝ) (ξ : ℝ)
    (hM : ∀ i j, i < j → a j - a i < M)
    (hbox : ∀ i j, i < j → ∀ t < M,
      R (t : ℝ) i j ∈ Set.Icc (lo i j) (lo i j + ξ))
    (hsmall : ∀ i j, i < j → (2 : ℝ) ^ (a j - a i + 1) * ξ < 1) :
    ∃ C : Matrix (Fin n) (Fin n) ℝ[X],
      UnitUpper C ∧ DegreeBound a C ∧ IntegerValued C ∧
      ∀ t < M, evalMat C (t : ℝ) = Λ (t : ℝ) := by
  classical
  have hstage : ∀ g : ℕ, ∃ C : Matrix (Fin n) (Fin n) ℝ[X],
      UnitUpper C ∧ DegreeBound a C ∧ IntegerValued C ∧
      ∀ t < M, ∀ i j : Fin n, n ≤ i.val + g →
        (C i j).eval (t : ℝ) = Λ (t : ℝ) i j := by
    intro g
    induction g with
    | zero =>
      refine ⟨1, unitUpper_one, degreeBound_one a, integerValued_one, ?_⟩
      intro t ht i j hrow
      have hi := i.isLt
      omega
    | succ g ih =>
      obtain ⟨C, hC, hdC, hiC, hmC⟩ := ih
      have hnew : ∀ i j : Fin n, n ≤ i.val + (g + 1) → i < j →
          ∃ c : ℝ[X], c.natDegree ≤ a j - a i ∧
            (∀ z : ℤ, IsIntegralReal (c.eval (z : ℝ))) ∧
            ∀ t < M, c.eval (t : ℝ) = Λ (t : ℝ) i j := by
        intro i j hrow hij
        apply round_entry a ha A C hA hC hdA hdC M Λ R hint hprod i j
          (hM i j hij) (lo i j) ξ (hbox i j hij) (hsmall i j hij)
        intro k hik t ht
        apply hmC t ht k j
        have hik' : i.val < k.val := hik
        omega
      choose c hcdegree hcint hcsample using hnew
      let C' : Matrix (Fin n) (Fin n) ℝ[X] := fun i j =>
        if hrow : n ≤ i.val + (g + 1) then
          if hij : i < j then c i j hrow hij else C i j
        else C i j
      refine ⟨C', ?_, ?_, ?_, ?_⟩
      · constructor
        · intro i j hji
          dsimp [C']
          split_ifs with hrow hij
          · exact (lt_asymm hij hji).elim
          · exact hC.1 i j hji
          · exact hC.1 i j hji
        · intro i
          simp [C', hC.2 i]
      · intro i j
        dsimp [C']
        split_ifs with hrow hij
        · exact hcdegree i j hrow hij
        · exact hdC i j
        · exact hdC i j
      · intro z i j
        change IsIntegralReal ((C' i j).eval (z : ℝ))
        dsimp [C']
        split_ifs with hrow hij
        · exact hcint i j hrow hij z
        · exact hiC z i j
        · exact hiC z i j
      · intro t ht i j hrow
        dsimp [C']
        rw [dite_eq_left hrow]
        by_cases hij : i < j
        · rw [dite_eq_left hij]
          exact hcsample i j hrow hij t ht
        · rw [dite_eq_right hij]
          rcases lt_or_eq_of_le (le_of_not_gt hij) with hji | hji
          · simp [hC.1 i j hji, (hunit t ht).1 i j hji]
          · subst j
            simp [hC.2 i, (hunit t ht).2 i]
  obtain ⟨C, hC, hdC, hiC, hmC⟩ := hstage n
  refine ⟨C, hC, hdC, hiC, ?_⟩
  intro t ht
  ext i j
  exact hmC t ht i j (by omega)

/-- The matrix polynomial-rounding conclusion of Lemma 3.2, with sampled
integer corrections supplied explicitly. Both polynomial matrices retain
the weighted degree bounds; the correction is integer-valued on all of `ℤ`.
The last clause records the factorial denominator bound for its extracted
weighted coefficients. -/
theorem polynomial_rounding (a : Fin n → ℕ) (ha : Monotone a)
    (A : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : UnitUpper A) (hdA : DegreeBound a A)
    (M : ℕ) (Λ R : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hunit : ∀ t < M, UnitUpper (Λ (t : ℝ)))
    (hint : ∀ t < M, IntegralMatrix (Λ (t : ℝ)))
    (hprod : ∀ t < M, evalMat A (t : ℝ) * Λ (t : ℝ) = R (t : ℝ))
    (lo : Matrix (Fin n) (Fin n) ℝ) (ξ : ℝ)
    (hM : ∀ i j, i < j → a j - a i < M)
    (hbox : ∀ i j, i < j → ∀ t < M,
      R (t : ℝ) i j ∈ Set.Icc (lo i j) (lo i j + ξ))
    (hsmall : ∀ i j, i < j → (2 : ℝ) ^ (a j - a i + 1) * ξ < 1) :
    ∃ C Q : Matrix (Fin n) (Fin n) ℝ[X],
      UnitUpper C ∧ UnitUpper Q ∧ DegreeBound a C ∧ DegreeBound a Q ∧
      IntegerValued C ∧ A * C = Q ∧
      (∀ t < M, evalMat C (t : ℝ) = Λ (t : ℝ)) ∧
      (∀ t < M, evalMat Q (t : ℝ) = R (t : ℝ)) ∧
      ∀ i j, IsIntegralReal (((a j - a i).factorial : ℝ) *
        (C i j).coeff (a j - a i)) := by
  obtain ⟨C, hC, hdC, hiC, hmC⟩ :=
    polynomial_correction a ha A hA hdA M Λ R hunit hint hprod lo ξ hM hbox hsmall
  refine ⟨C, A * C, hC, unitUpper_mul A C hA hC, hdC,
    degreeBound_mul a ha A C hA.1 hC.1 hdA hdC, hiC, rfl, hmC, ?_, ?_⟩
  · intro t ht
    rw [evalMat_mul, hmC t ht, hprod t ht]
  · intro i j
    apply factorial_mul_coeff_integral (C i j) (a j - a i) (hdC i j)
    intro k hk
    simpa only [evalMat, Int.cast_natCast] using hiC (k : ℤ) i j

end NilBohr.PolynomialRounding
end
end

/-! ## NilBohr.CanonicalRepresentative -/

/-!
# Half-open-box representatives for upper unitriangular matrices

Integer unitriangular right corrections put every strict upper coordinate
in a prescribed half-open interval of length one. This is the elementary
triangular coordinate construction; no quotient-space theorem is assumed.
-/

section

noncomputable section

namespace NilBohr.CanonicalRepresentative

open Matrix WeightedMatrices PolynomialRounding
open scoped BigOperators

variable {n : ℕ}

def InUnitBox (lo A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, i < j → A i j ∈ Set.Ico (lo i j) (lo i j + 1)

theorem shifted_floor_mem_Ico (x lo : ℝ) :
    x - (⌊x - lo⌋ : ℝ) ∈ Set.Ico lo (lo + 1) := by
  constructor
  · linarith [Int.floor_le (x - lo)]
  · linarith [Int.lt_floor_add_one (x - lo)]

theorem integralMatrix_one : IntegralMatrix (1 : Matrix (Fin n) (Fin n) ℝ) := by
  intro i j
  by_cases hij : i = j
  · simpa [Matrix.one_apply, hij] using IsIntegralReal.intCast (1 : ℤ)
  · simpa [Matrix.one_apply, hij] using IsIntegralReal.zero

/-- Existence of a right integer unitriangular correction into any translated
half-open unit box. Choosing every lower endpoint to be `-1/2` gives the
centered fundamental-domain convention. -/
theorem correction_exists (A lo : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) :
    ∃ C : Matrix (Fin n) (Fin n) ℝ,
      UnitUpper C ∧ IntegralMatrix C ∧ InUnitBox lo (A * C) := by
  classical
  have hstage : ∀ g : ℕ, ∃ C : Matrix (Fin n) (Fin n) ℝ,
      UnitUpper C ∧ IntegralMatrix C ∧
      ∀ i j : Fin n, n ≤ i.val + g → i < j →
        (A * C) i j ∈ Set.Ico (lo i j) (lo i j + 1) := by
    intro g
    induction g with
    | zero =>
      refine ⟨1, unitUpper_one, integralMatrix_one, ?_⟩
      intro i j hrow hij
      have hi := i.isLt
      omega
    | succ g ih =>
      obtain ⟨C, hC, hiC, hbC⟩ := ih
      let C' : Matrix (Fin n) (Fin n) ℝ := fun i j =>
        if i.val + g + 1 = n then
          if i < j then - (⌊(A * C) i j - C i j - lo i j⌋ : ℝ) else C i j
        else C i j
      refine ⟨C', ?_, ?_, ?_⟩
      · constructor
        · intro i j hji
          simp only [C']
          split_ifs with hrow hij
          · exact (lt_asymm hij hji).elim
          · exact hC.1 i j hji
          · exact hC.1 i j hji
        · intro i
          simp [C', hC.2 i]
      · intro i j
        simp only [C']
        split_ifs with hrow hij
        · exact (IsIntegralReal.intCast _).neg
        · exact hiC i j
        · exact hiC i j
      · intro i j hrow hij
        have hmatch : ∀ k, i < k → C' k j = C k j := by
          intro k hik
          have hik' : i.val < k.val := hik
          have hk : ¬ k.val + g + 1 = n := by omega
          simp [C', hk]
        have hsplit := mul_entry_sub_eq A C' C hA i j hmatch
        by_cases hnew : i.val + g + 1 = n
        · have hc : C' i j = - (⌊(A * C) i j - C i j - lo i j⌋ : ℝ) := by
            simp [C', hnew, hij]
          rw [hc] at hsplit
          have heq : (A * C') i j =
              ((A * C) i j - C i j) -
                (⌊((A * C) i j - C i j) - lo i j⌋ : ℝ) := by linarith
          rw [heq]
          exact shifted_floor_mem_Ico _ _
        · have hc : C' i j = C i j := by simp [C', hnew]
          rw [hc] at hsplit
          have heq : (A * C') i j = (A * C) i j := by linarith
          rw [heq]
          exact hbC i j (by omega) hij
  obtain ⟨C, hC, hiC, hbC⟩ := hstage n
  exact ⟨C, hC, hiC, fun i j hij => hbC i j (by omega) hij⟩

end NilBohr.CanonicalRepresentative
end
end

/-! ## NilBohr.CanonicalRepresentatives -/

/-!
# Integer reduction of unitriangular matrices

The first theorem is the backward-substitution construction for a single
column. All bounds use the exact half-open interval [-1/2,1/2).
-/

section

noncomputable section

namespace NilBohr

open scoped BigOperators
open WeightedMatrices
open PolynomialRounding CanonicalRepresentative

theorem centered_round_bounds (x : ℝ) :
    -(1 / 2 : ℝ) ≤ x - (round x : ℝ) ∧ x - (round x : ℝ) < 1 / 2 := by
  have h₁ := round_le_add_half x
  have h₂ := sub_half_lt_round x
  constructor <;> linarith

/-- Backward substitution with integer rounding for an arbitrary affine
upper-unitriangular system. -/
theorem integer_reduce_upper (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : Upper A) (hdiag : ∀ i, A i i = 1) (b : Fin n → ℝ) :
    ∃ z : Fin n → ℤ, ∀ i : Fin n,
      -(1 / 2 : ℝ) ≤ b i + ∑ k, A i k * (z k : ℝ) ∧
      b i + ∑ k, A i k * (z k : ℝ) < 1 / 2 := by
  induction n with
  | zero =>
      exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
      let A' : Matrix (Fin n) (Fin n) ℝ := fun i j => A i.succ j.succ
      have hA' : Upper A' := by
        intro i j hji
        exact hA i.succ j.succ (by simpa using hji)
      have hdiag' : ∀ i, A' i i = 1 := fun i => hdiag i.succ
      obtain ⟨zt, hzt⟩ := ih A' hA' hdiag' (fun i => b i.succ)
      let x : ℝ := b 0 + ∑ k : Fin n, A 0 k.succ * (zt k : ℝ)
      let z : Fin (n + 1) → ℤ := Fin.cons (-round x) zt
      refine ⟨z, ?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · have heq : b 0 + ∑ k, A 0 k * (z k : ℝ) = x - (round x : ℝ) := by
          rw [Fin.sum_univ_succ]
          simp only [z, Fin.cons_zero, Fin.cons_succ, Int.cast_neg, hdiag, one_mul]
          dsimp [x]
          ring
        rw [heq]
        exact centered_round_bounds x
      · have hzero : A j.succ 0 = 0 := hA j.succ 0 (Fin.succ_pos j)
        simpa only [Fin.sum_univ_succ, z, Fin.cons_zero, Fin.cons_succ,
          hzero, zero_mul, zero_add, A'] using hzt j

theorem integralMatrix_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : IntegralMatrix A) (hB : IntegralMatrix B) : IntegralMatrix (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact IsIntegralReal.sum _ _ (fun k _ => (hA i k).mul (hB k j))

/-- An integral unitriangular matrix has an integral unitriangular right inverse.
This follows directly from reduction into [0,1), so no Lie/group theorem is
needed. -/
theorem integral_unitUpper_rightInverse {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) (hiA : IntegralMatrix A) :
    ∃ C : Matrix (Fin n) (Fin n) ℝ,
      UnitUpper C ∧ IntegralMatrix C ∧ A * C = 1 := by
  obtain ⟨C, hC, hiC, hbox⟩ := correction_exists A 0 hA
  refine ⟨C, hC, hiC, ?_⟩
  have hAC := unitUpper_mul A C hA hC
  have hiAC := integralMatrix_mul A C hiA hiC
  ext i j
  by_cases hij : i = j
  · subst j
    simpa using hAC.2 i
  · rcases lt_or_gt_of_ne hij with hij' | hji
    · have hb := hbox i j hij'
      have hlo : 0 ≤ (A * C) i j := by simpa using hb.1
      have hhi : (A * C) i j < 1 := by simpa using hb.2
      have hz : (A * C) i j = 0 :=
        (hiAC i j).eq_zero_of_abs_lt_one (by rw [abs_of_nonneg hlo]; exact hhi)
      simpa [hij] using hz
    · simpa [hij] using hAC.1 i j hji

/-- Uniqueness of the integer correction into the chosen half-open unit box.
This also proves uniqueness of the canonical representative, with no generic
quotient-space or fundamental-domain result assumed. -/
theorem canonical_correction_unique {n : ℕ}
    (A B C lo : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) (hB : UnitUpper B) (hC : UnitUpper C)
    (hiB : IntegralMatrix B) (hiC : IntegralMatrix C)
    (hbB : InUnitBox lo (A * B)) (hbC : InUnitBox lo (A * C)) : B = C := by
  have hstage : ∀ g : ℕ, ∀ i j : Fin n, n ≤ i.val + g → B i j = C i j := by
    intro g
    induction g with
    | zero =>
        intro i j hi
        have := i.isLt
        omega
    | succ g ih =>
        intro i j hi
        by_cases hij : i = j
        · subst j
          rw [hB.2 i, hC.2 i]
        · rcases lt_or_gt_of_ne hij with hij' | hji
          · have hmatch : ∀ k, i < k → B k j = C k j := by
              intro k hik
              exact ih k j (by have hval : i.val < k.val := hik; omega)
            have hsplit := mul_entry_sub_eq A B C hA i j hmatch
            have hbb := hbB i j hij'
            have hbc := hbC i j hij'
            have hsmall : |B i j - C i j| < 1 := by
              apply abs_lt.mpr
              constructor <;> linarith [hbb.1, hbb.2, hbc.1, hbc.2]
            exact sub_eq_zero.mp (((hiB i j).sub (hiC i j)).eq_zero_of_abs_lt_one hsmall)
          · rw [hB.1 i j hji, hC.1 i j hji]
  ext i j
  exact hstage n i j (by omega)

end NilBohr
end
end

/-! ## NilBohr.SizeFunction -/

/-!
# The sum-of-squares size function on the unitriangular quotient

The size is the infimum, over integer unitriangular right corrections, of
the sum of squares of strict upper entries. Finite sublevel sets will turn
this infimum into a locally finite minimum.
-/

section

noncomputable section

namespace NilBohr.SizeFunction

open Matrix WeightedMatrices PolynomialRounding CanonicalRepresentative
open scoped BigOperators Topology

variable {n : ℕ}

abbrev Lattice (n : ℕ) :=
  {C : Matrix (Fin n) (Fin n) ℝ // UnitUpper C ∧ IntegralMatrix C}

abbrev Unitriangular (n : ℕ) := {A : Matrix (Fin n) (Fin n) ℝ // UnitUpper A}

def latticeOne (n : ℕ) : Lattice n :=
  ⟨1, unitUpper_one, integralMatrix_one⟩

instance : Inhabited (Lattice n) := ⟨latticeOne n⟩

def energy (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, if i < j then (A i j) ^ 2 else 0

def size (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ⨅ C : Lattice n, energy (A * C.val)

theorem energy_nonneg (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ energy A := by
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  split_ifs <;> positivity

theorem continuous_energy : Continuous (energy (n := n)) := by
  unfold energy
  apply continuous_finsetSum
  intro i hi
  apply continuous_finsetSum
  intro j hj
  split_ifs <;> fun_prop

theorem entry_sq_le_energy (A : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) (hij : i < j) : (A i j) ^ 2 ≤ energy A := by
  have h₁ : (A i j) ^ 2 ≤ ∑ k : Fin n, if i < k then (A i k) ^ 2 else 0 := by
    have h := Finset.single_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin n))) =>
      show 0 ≤ (if i < k then (A i k) ^ 2 else 0) by split_ifs <;> positivity)
      (Finset.mem_univ j)
    simpa only [hij, ite_eq_left] using h
  apply h₁.trans
  unfold energy
  apply Finset.single_le_sum (f := fun k : Fin n =>
    ∑ l : Fin n, if k < l then (A k l) ^ 2 else 0)
  · intro k hk
    apply Finset.sum_nonneg
    intro l hl
    split_ifs <;> positivity
  · exact Finset.mem_univ i

theorem entry_abs_le_energy_add_one (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) (i j : Fin n) : |A i j| ≤ energy A + 1 := by
  rcases lt_trichotomy i j with hij | hij | hji
  · have hs := entry_sq_le_energy A i j hij
    have hsq := sq_nonneg (|A i j| - 1)
    have ha := abs_nonneg (A i j)
    have heq := sq_abs (A i j)
    nlinarith
  · subst j
    simpa [hA.2 i] using energy_nonneg A
  · simp only [hA.1 i j hji, abs_zero]
    linarith [energy_nonneg A]

theorem det_eq_one (A : Matrix (Fin n) (Fin n) ℝ) (hA : UnitUpper A) :
    A.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular hA.1]
  simp [hA.2]

theorem adjugate_mul_eq_one (A : Matrix (Fin n) (Fin n) ℝ) (hA : UnitUpper A) :
    A.adjugate * A = 1 := by
  rw [Matrix.adjugate_mul, det_eq_one A hA, one_smul]

/-- The integer points of a bounded real interval form a finite set. -/
theorem finite_integral_interval (B : ℝ) :
    Set.Finite {x : ℝ | IsIntegralReal x ∧ |x| ≤ B} := by
  obtain ⟨N, hN⟩ := exists_nat_gt B
  have hfinite : (Set.Icc (-(N : ℤ)) (N : ℤ)).Finite := Set.finite_Icc _ _
  apply (hfinite.image (fun z : ℤ => (z : ℝ))).subset
  rintro x ⟨⟨z, rfl⟩, hx⟩
  refine ⟨z, ?_, rfl⟩
  have hz : |(z : ℝ)| ≤ (N : ℝ) := hx.trans hN.le
  constructor
  · exact_mod_cast (abs_le.mp hz).1
  · exact_mod_cast (abs_le.mp hz).2

/-- Entrywise bounded integer unitriangular matrices form a finite set. -/
theorem finite_lattice_box (B : ℝ) :
    Set.Finite {C : Lattice n | ∀ i j, |C.val i j| ≤ B} := by
  have hrow : Set.Finite {f : Fin n → ℝ |
      ∀ j, IsIntegralReal (f j) ∧ |f j| ≤ B} :=
    Set.Finite.pi' (fun _ => finite_integral_interval B)
  have hmatrix : Set.Finite {C : Matrix (Fin n) (Fin n) ℝ |
      ∀ i j, IsIntegralReal (C i j) ∧ |C i j| ≤ B} :=
    Set.Finite.pi' (fun _ => hrow)
  have hpre := Set.Finite.preimage (f := fun C : Lattice n => C.val)
    Subtype.val_injective.injOn hmatrix
  apply hpre.subset
  intro C hC i j
  exact ⟨C.property.2 i j, hC i j⟩

def adjugateBudget (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, |A.adjugate i j|

theorem continuous_adjugateBudget : Continuous (adjugateBudget (n := n)) := by
  unfold adjugateBudget
  fun_prop

theorem row_sum_le_adjugateBudget (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j, |A.adjugate i j| ≤ adjugateBudget A := by
  unfold adjugateBudget
  apply Finset.single_le_sum (f := fun k : Fin n => ∑ j : Fin n, |A.adjugate k j|)
  · intro k hk
    exact Finset.sum_nonneg (fun j hj => abs_nonneg _)
  · exact Finset.mem_univ i

/-- A low-energy correction is entrywise bounded by the adjugate of the
original matrix. This gives a finite set of candidates uniformly on bounded
sets of matrices and adjugates. -/
theorem correction_entry_bound (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) (C : Lattice n) (B K : ℝ)
    (henergy : energy (A * C.val) ≤ B) (hadj : adjugateBudget A ≤ K)
    (i j : Fin n) : |C.val i j| ≤ K * (B + 1) := by
  have hB : 0 ≤ B := (energy_nonneg _).trans henergy
  have hAC : UnitUpper (A * C.val) := unitUpper_mul A C.val hA C.property.1
  have hcancel : A.adjugate * (A * C.val) = C.val := by
    rw [← Matrix.mul_assoc, adjugate_mul_eq_one A hA, Matrix.one_mul]
  calc
    |C.val i j| = |∑ k, A.adjugate i k * (A * C.val) k j| := by
      rw [← Matrix.mul_apply, hcancel]
    _ ≤ ∑ k, |A.adjugate i k * (A * C.val) k j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k, |A.adjugate i k| * |(A * C.val) k j| := by simp only [abs_mul]
    _ ≤ ∑ k, |A.adjugate i k| * (B + 1) := by
      apply Finset.sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (entry_abs_le_energy_add_one _ hAC k j).trans (by linarith)
    _ = (∑ k, |A.adjugate i k|) * (B + 1) := (Finset.sum_mul _ _ _).symm
    _ ≤ K * (B + 1) := mul_le_mul_of_nonneg_right
      ((row_sum_le_adjugateBudget A i).trans hadj) (by linarith)

theorem finite_energy_sublevel (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) (B : ℝ) :
    Set.Finite {C : Lattice n | energy (A * C.val) ≤ B} := by
  apply (finite_lattice_box (adjugateBudget A * (B + 1))).subset
  intro C hC i j
  exact correction_entry_bound A hA C B (adjugateBudget A) hC le_rfl i j

theorem energy_range_bddBelow (A : Matrix (Fin n) (Fin n) ℝ) :
    BddBelow (Set.range (fun C : Lattice n => energy (A * C.val))) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨C, rfl⟩
  exact energy_nonneg _

theorem size_le (A : Matrix (Fin n) (Fin n) ℝ) (C : Lattice n) :
    size A ≤ energy (A * C.val) := ciInf_le (energy_range_bddBelow A) C

theorem size_nonneg (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ size A :=
  le_ciInf (fun _C => energy_nonneg _)

/-- The defining infimum is attained. The finite-sublevel argument does not
use any unproved lattice compactness or quotient theorem. -/
theorem exists_minimizer (A : Matrix (Fin n) (Fin n) ℝ) (hA : UnitUpper A) :
    ∃ C : Lattice n, size A = energy (A * C.val) := by
  classical
  let S := {C : Lattice n | energy (A * C.val) ≤ energy A}
  have hS : S.Finite := finite_energy_sublevel A hA (energy A)
  have hSne : S.Nonempty := by
    refine ⟨latticeOne n, ?_⟩
    change energy (A * (1 : Matrix (Fin n) (Fin n) ℝ)) ≤ energy A
    simp
  obtain ⟨C, hC, hmin⟩ := Set.exists_min_image S
    (fun D : Lattice n => energy (A * D.val)) hS hSne
  refine ⟨C, le_antisymm (size_le A C) ?_⟩
  apply le_ciInf
  intro D
  by_cases hD : energy (A * D.val) ≤ energy A
  · exact hmin D hD
  · exact hC.trans (le_of_not_ge hD)

theorem exists_minimizer_in_box (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) (B K : ℝ)
    (henergy : energy A ≤ B) (hadj : adjugateBudget A ≤ K) :
    ∃ C : Lattice n, (∀ i j, |C.val i j| ≤ K * (B + 1)) ∧
      size A = energy (A * C.val) := by
  obtain ⟨C, hC⟩ := exists_minimizer A hA
  refine ⟨C, ?_, hC⟩
  apply correction_entry_bound A hA C B K _ hadj
  rw [← hC]
  exact (size_le A (latticeOne n)).trans (by simpa [latticeOne] using henergy)

/-- One finite set of lattice corrections contains a minimizer at every
point of a compact set of unitriangular matrices. -/
theorem finite_selection_on_compact (K : Set (Matrix (Fin n) (Fin n) ℝ))
    (hK : IsCompact K) (hunit : ∀ A ∈ K, UnitUpper A) :
    ∃ s : Finset (Lattice n), ∀ A ∈ K,
      ∃ C ∈ s, size A = energy (A * C.val) := by
  classical
  obtain ⟨B, hB⟩ := hK.bddAbove_image continuous_energy.continuousOn
  obtain ⟨T, hT⟩ := hK.bddAbove_image continuous_adjugateBudget.continuousOn
  let S := {C : Lattice n | ∀ i j, |C.val i j| ≤ T * (B + 1)}
  have hS : S.Finite := finite_lattice_box _
  refine ⟨hS.toFinset, ?_⟩
  intro A hA
  obtain ⟨C, hC, heq⟩ := exists_minimizer_in_box A (hunit A hA) B T
    (hB (Set.mem_image_of_mem energy hA))
    (hT (Set.mem_image_of_mem adjugateBudget hA))
  exact ⟨C, hS.mem_toFinset.mpr hC, heq⟩

/-- Whenever one finite set contains a minimizer, the size equals the usual
finite minimum over that set. -/
theorem size_eq_finset_inf (A : Matrix (Fin n) (Fin n) ℝ)
    (s : Finset (Lattice n)) (hs : s.Nonempty)
    (hselect : ∃ C ∈ s, size A = energy (A * C.val)) :
    size A = s.inf' hs (fun C => energy (A * C.val)) := by
  apply le_antisymm
  · exact Finset.le_inf' hs _ (fun C hC => size_le A C)
  · obtain ⟨C, hC, heq⟩ := hselect
    rw [heq]
    exact Finset.inf'_le _ hC

/-- The size function is continuous along every continuous family of
unitriangular matrices. Locally, an explicit bound on the adjugate and on
the identity-correction energy leaves only finitely many candidates. -/
theorem continuous_size_comp {X : Type*} [TopologicalSpace X]
    (A : X → Matrix (Fin n) (Fin n) ℝ) (hA : Continuous A)
    (hunit : ∀ x, UnitUpper (A x)) : Continuous (fun x => size (A x)) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x
  let B := energy (A x) + 1
  let K := adjugateBudget (A x) + 1
  let S := {C : Lattice n | ∀ i j, |C.val i j| ≤ K * (B + 1)}
  have hS : S.Finite := finite_lattice_box _
  let s := hS.toFinset
  have hselect : ∀ y, energy (A y) ≤ B → adjugateBudget (A y) ≤ K →
      ∃ C ∈ s, size (A y) = energy (A y * C.val) := by
    intro y hyE hyK
    obtain ⟨C, hC, heq⟩ := exists_minimizer_in_box (A y) (hunit y) B K hyE hyK
    exact ⟨C, hS.mem_toFinset.mpr hC, heq⟩
  have hs : s.Nonempty := by
    obtain ⟨C, hC, _⟩ := hselect x (by dsimp [B]; linarith) (by dsimp [K]; linarith)
    exact ⟨C, hC⟩
  have hbounds : ∀ᶠ y in 𝓝 x, energy (A y) ≤ B ∧ adjugateBudget (A y) ≤ K := by
    apply Filter.Eventually.and
    · exact (continuous_energy.comp hA).continuousAt.eventually_le_const
        (by dsimp [B]; linarith)
    · exact (continuous_adjugateBudget.comp hA).continuousAt.eventually_le_const
        (by dsimp [K]; linarith)
  have hlocal : (fun y => size (A y)) =ᶠ[𝓝 x]
      (fun y => s.inf' hs (fun C => energy (A y * C.val))) := by
    filter_upwards [hbounds] with y hy
    exact size_eq_finset_inf (A y) s hs (hselect y hy.1 hy.2)
  have hcont : Continuous (fun y => s.inf' hs (fun C => energy (A y * C.val))) := by
    apply Continuous.finset_inf'_apply hs
    intro C hC
    exact continuous_energy.comp (hA.matrix_mul continuous_const)
  exact hcont.continuousAt.congr_of_eventuallyEq hlocal

theorem continuous_size : Continuous (fun A : Unitriangular n => size A.val) :=
  continuous_size_comp Subtype.val continuous_subtype_val (fun A => A.property)

theorem size_le_size_mul (A : Matrix (Fin n) (Fin n) ℝ) (B : Lattice n) :
    size A ≤ size (A * B.val) := by
  apply le_ciInf
  intro C
  let BC : Lattice n := ⟨B.val * C.val,
    unitUpper_mul _ _ B.property.1 C.property.1,
    integralMatrix_mul _ _ B.property.2 C.property.2⟩
  simpa only [BC, Matrix.mul_assoc] using size_le A BC

/-- Right multiplication by an integral unitriangular matrix does not change
the size. Thus the function genuinely descends to the right lattice quotient. -/
theorem size_mul_lattice (A : Matrix (Fin n) (Fin n) ℝ) (B : Lattice n) :
    size (A * B.val) = size A := by
  apply le_antisymm _ (size_le_size_mul A B)
  obtain ⟨C, hC, hiC, hBC⟩ :=
    integral_unitUpper_rightInverse B.val B.property.1 B.property.2
  calc
    size (A * B.val) ≤ size ((A * B.val) * C) :=
      size_le_size_mul (A * B.val) ⟨C, hC, hiC⟩
    _ = size A := by rw [Matrix.mul_assoc, hBC, Matrix.mul_one]

/-- A dimension-only upper bound, obtained from the centered canonical
representative. The bound counts all `n²` slots, so is deliberately slightly
weaker than counting only the strict upper slots. -/
theorem size_le_dimension_bound (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) : size A ≤ (n : ℝ) ^ 2 / 4 := by
  obtain ⟨C, hC, hiC, hbC⟩ :=
    correction_exists A (fun _ _ => -(1 / 2 : ℝ)) hA
  calc
    size A ≤ energy (A * C) := size_le A ⟨C, hC, hiC⟩
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 / 4 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      by_cases hij : i < j
      · simp only [ite_eq_left hij]
        have hb := hbC i j hij
        change -(1 / 2 : ℝ) ≤ (A * C) i j ∧
          (A * C) i j < -(1 / 2 : ℝ) + 1 at hb
        nlinarith [sq_nonneg ((A * C) i j + 1 / 2),
          mul_nonneg (show 0 ≤ (A * C) i j + 1 / 2 by linarith)
            (show 0 ≤ 1 / 2 - (A * C) i j by linarith)]
      · simp [hij]
    _ = (n : ℝ) ^ 2 / 4 := by simp; ring

/-- The ambient double sum is exactly the sum over strict upper coordinates. -/
theorem energy_eq_sum_strictUpper (A : Matrix (Fin n) (Fin n) ℝ) :
    energy A = ∑ ij : {ij : Fin n × Fin n // ij.1 < ij.2},
      (A ij.val.1 ij.val.2) ^ 2 := by
  classical
  unfold energy
  rw [← Fintype.sum_prod_type (fun ij : Fin n × Fin n =>
    if ij.1 < ij.2 then (A ij.1 ij.2) ^ 2 else 0)]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

/-- The exact upper bound `ν / 4` from the paper, where `ν` is the
number of strict upper-triangular coordinates, not the number of matrix slots. -/
theorem size_le_strictUpper_dimension_bound (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : UnitUpper A) :
    size A ≤ (Fintype.card {ij : Fin n × Fin n // ij.1 < ij.2} : ℝ) / 4 := by
  classical
  obtain ⟨C, hC, hiC, hbC⟩ :=
    correction_exists A (fun _ _ => -(1 / 2 : ℝ)) hA
  calc
    size A ≤ energy (A * C) := size_le A ⟨C, hC, hiC⟩
    _ = ∑ ij : {ij : Fin n × Fin n // ij.1 < ij.2},
        ((A * C) ij.val.1 ij.val.2) ^ 2 := energy_eq_sum_strictUpper _
    _ ≤ ∑ _ij : {ij : Fin n × Fin n // ij.1 < ij.2}, (1 / 4 : ℝ) := by
      apply Finset.sum_le_sum
      intro ij hij
      have hb := hbC ij.val.1 ij.val.2 ij.property
      change -(1 / 2 : ℝ) ≤ (A * C) ij.val.1 ij.val.2 ∧
        (A * C) ij.val.1 ij.val.2 < -(1 / 2 : ℝ) + 1 at hb
      nlinarith [mul_nonneg
        (show 0 ≤ (A * C) ij.val.1 ij.val.2 + 1 / 2 by linarith)
        (show 0 ≤ 1 / 2 - (A * C) ij.val.1 ij.val.2 by linarith)]
    _ = (Fintype.card {ij : Fin n × Fin n // ij.1 < ij.2} : ℝ) / 4 := by
      simp [div_eq_mul_inv]

end NilBohr.SizeFunction
end
end

/-! ## NilBohr.Interpolation -/

/-!
# Polynomial interpolation estimates

Scalar interpolation estimates used in Lemma 3.6 of Alweiss--Farhangi,
arXiv:2610.16605v4. The top-coefficient estimate keeps the explicit constant
`2^w * w^w / w!` appearing in the paper.
-/

section

namespace NilBohr

open Polynomial

/-- The order-`d` unit-step difference of a polynomial of degree at most `d`.
The statement includes polynomials whose actual degree is smaller than `d`. -/
theorem polynomial_fwdDiff_iter_eq_coeff (p : Polynomial ℝ) (d : ℕ)
    (hdeg : p.natDegree ≤ d) (x : ℝ) :
    ((fwdDiff (1 : ℝ))^[d]) p.eval x = (d.factorial : ℝ) * p.coeff d := by
  rcases lt_or_eq_of_le hdeg with hlt | heq
  · rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hlt,
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    simp
  · subst d
    rw [Polynomial.fwdDiff_iter_degree_eq_factorial]
    simp [Polynomial.coeff_natDegree, mul_comm]

/-- Scaling the input does not increase a polynomial's degree. -/
theorem natDegree_comp_C_mul_X_le (p : Polynomial ℝ) (h : ℝ) :
    (p.comp (C h * X)).natDegree ≤ p.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp only [Polynomial.comp_C_mul_X_coeff,
    Polynomial.coeff_eq_zero_of_natDegree_lt hn, zero_mul]

/-- Arbitrary-step finite differences at zero extract the top coefficient. -/
theorem polynomial_fwdDiff_iter_eq_coeff_step (p : Polynomial ℝ) (d : ℕ)
    (hdeg : p.natDegree ≤ d) (h : ℝ) :
    ((fwdDiff h)^[d]) p.eval 0 = (d.factorial : ℝ) * h ^ d * p.coeff d := by
  let q : Polynomial ℝ := p.comp (C h * X)
  have hq : q.natDegree ≤ d := (natDegree_comp_C_mul_X_le p h).trans hdeg
  have hscale : ((fwdDiff h)^[d]) p.eval 0 =
      ((fwdDiff (1 : ℝ))^[d]) q.eval 0 := by
    rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
    apply Finset.sum_congr rfl
    intro i hi
    apply congrArg (fun y : ℝ => ((-1 : ℤ) ^ (d - i) * d.choose i) • y)
    simp only [zero_add, nsmul_eq_mul, mul_one, q, Polynomial.eval_comp,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [mul_comm h (i : ℝ)]
  rw [hscale, polynomial_fwdDiff_iter_eq_coeff q d hq 0]
  simp [q, Polynomial.comp_C_mul_X_coeff]
  ring

/-- The factorial-scaled top coefficient is bounded using `d+1` equally spaced samples. -/
theorem abs_coeff_mul_factorial_mul_pow_le_of_samples
    (p : Polynomial ℝ) (d : ℕ) (hdeg : p.natDegree ≤ d) (h B : ℝ)
    (hh : 0 ≤ h) (hsamples : ∀ i ≤ d, |p.eval (i * h)| ≤ B) :
    (d.factorial : ℝ) * h ^ d * |p.coeff d| ≤ 2 ^ d * B := by
  have hbound := abs_fwdDiff_iter_le_of_samples p.eval h 0 B d (by
    intro i hi
    simpa only [zero_add, nsmul_eq_mul] using hsamples i hi)
  rw [polynomial_fwdDiff_iter_eq_coeff_step p d hdeg h] at hbound
  simpa only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (d.factorial : ℝ) by positivity),
    abs_of_nonneg (pow_nonneg hh d)] using hbound

/-- Lemma 3.6(ii): an explicit bound for the top coefficient from a bound on
the real interval `[0,J]`. All degree, positivity and endpoint hypotheses
are explicit. -/
theorem abs_coeff_le_of_bounded_interval
    (p : Polynomial ℝ) (w : ℕ) (hdeg : p.natDegree ≤ w) (hw : 0 < w)
    (J B : ℝ) (hJ : 0 < J)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) J, |p.eval t| ≤ B) :
    |p.coeff w| ≤ ((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) *
      B / J ^ w := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hs : 0 < J / (w : ℝ) := div_pos hJ hwR
  have hfac : (0 : ℝ) < (w.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos w
  have hest := abs_coeff_mul_factorial_mul_pow_le_of_samples p w hdeg
    (J / (w : ℝ)) B hs.le (by
      intro i hi
      apply hbound
      constructor
      · positivity
      · have hiR : (i : ℝ) ≤ (w : ℝ) := by exact_mod_cast hi
        calc
          (i : ℝ) * (J / (w : ℝ)) ≤ (w : ℝ) * (J / (w : ℝ)) :=
            mul_le_mul_of_nonneg_right hiR hs.le
          _ = J := by field_simp [hwR.ne'])
  have hden : 0 < (w.factorial : ℝ) * (J / (w : ℝ)) ^ w :=
    mul_pos hfac (pow_pos hs w)
  have hquot : |p.coeff w| ≤ (2 : ℝ) ^ w * B /
      ((w.factorial : ℝ) * (J / (w : ℝ)) ^ w) := by
    apply (le_div_iff₀ hden).2
    nlinarith [hest]
  calc
    |p.coeff w| ≤ (2 : ℝ) ^ w * B /
        ((w.factorial : ℝ) * (J / (w : ℝ)) ^ w) := hquot
    _ = ((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) * B / J ^ w := by
      rw [div_pow]
      field_simp [hJ.ne', hwR.ne', hfac.ne']

/-- Lagrange interpolation at the fixed integer nodes `0,...,D`, evaluated at a real point. -/
theorem eval_eq_sum_lagrange_integer_nodes (p : Polynomial ℝ) (D : ℕ)
    (hdeg : p.natDegree ≤ D) (u : ℝ) :
    p.eval u = ∑ j ∈ Finset.range (D + 1), p.eval (j : ℝ) *
      (Lagrange.basis (Finset.range (D + 1)) (fun n : ℕ => (n : ℝ)) j).eval u := by
  have hinj : Set.InjOn (fun n : ℕ => (n : ℝ)) (↑(Finset.range (D + 1))) := by
    intro i hi j hj hij
    change (i : ℝ) = (j : ℝ) at hij
    exact_mod_cast hij
  have hd : p.degree < ((Finset.range (D + 1)).card : WithBot ℕ) := by
    simp only [Finset.card_range]
    exact p.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hdeg)
  have hp := Lagrange.eq_interpolate hinj hd
  have he := congrArg (fun q : Polynomial ℝ => q.eval u) hp
  simpa only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C] using he

/-- Fixed-node Lagrange interpolation bounds oscillation near zero uniformly over
all degree-`D` polynomials whose integer-node values are bounded by `1/2`. -/
theorem exists_near_zero_uniform_eval_sub_lt (D : ℕ) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ δ > (0 : ℝ), ∀ (p : Polynomial ℝ), p.natDegree ≤ D →
      (∀ j ≤ D, |p.eval (j : ℝ)| ≤ 1 / 2) →
      ∀ u : ℝ, |u| < δ → |p.eval u - p.eval 0| < ρ := by
  let b : ℕ → Polynomial ℝ :=
    fun j => Lagrange.basis (Finset.range (D + 1)) (fun n : ℕ => (n : ℝ)) j
  let S : ℝ → ℝ := fun u => ∑ j ∈ Finset.range (D + 1), |(b j).eval u - (b j).eval 0|
  have hc : Continuous S := by
    apply continuous_finsetSum
    intro j hj
    exact ((b j).continuous.sub continuous_const).abs
  have hc0 : ContinuousAt S 0 := hc.continuousAt
  have hS0 : S 0 = 0 := by simp [S]
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hc0 (2 * ρ) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro p hdeg hnode u hu
  have hSu : S u < 2 * ρ := by
    have hh := hnear (by simpa [Real.dist_eq] using hu)
    rw [Real.dist_eq, hS0, sub_zero] at hh
    exact (le_abs_self (S u)).trans_lt hh
  have heq : p.eval u - p.eval 0 =
      ∑ j ∈ Finset.range (D + 1), p.eval (j : ℝ) * ((b j).eval u - (b j).eval 0) := by
    rw [eval_eq_sum_lagrange_integer_nodes p D hdeg u,
      eval_eq_sum_lagrange_integer_nodes p D hdeg 0, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [b]
    ring
  have hsum : |p.eval u - p.eval 0| ≤ (1 / 2 : ℝ) * S u := by
    rw [heq]
    calc
      |∑ j ∈ Finset.range (D + 1), p.eval (j : ℝ) * ((b j).eval u - (b j).eval 0)| ≤
          ∑ j ∈ Finset.range (D + 1), |p.eval (j : ℝ) * ((b j).eval u - (b j).eval 0)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (D + 1), (1 / 2 : ℝ) * |(b j).eval u - (b j).eval 0| := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hnode j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
          (abs_nonneg _)
      _ = (1 / 2 : ℝ) * S u := by rw [Finset.mul_sum]
  linarith

/-- Lemma 3.6(i): bounded consecutive integer samples force uniformly small
displacement on any prescribed initial real interval. The sample count depends
only on the degree bound, the interval and the requested displacement. -/
theorem exists_samples_force_initial_flatness (D : ℕ) (T ρ : ℝ) (hρ : 0 < ρ) :
    ∃ M : ℕ, D + 2 ≤ M ∧ ∀ p : Polynomial ℝ, p.natDegree ≤ D →
      (∀ n : ℕ, n < M → |p.eval (n : ℝ)| ≤ 1 / 2) →
      ∀ t ∈ Set.Icc (0 : ℝ) T, |p.eval t - p.eval 0| < ρ := by
  obtain ⟨δ, hδ, hflat⟩ := exists_near_zero_uniform_eval_sub_lt D ρ hρ
  obtain ⟨H, hH⟩ := exists_nat_gt (max 1 (T / δ))
  have hHone : (1 : ℝ) < H := lt_of_le_of_lt (le_max_left _ _) hH
  have hHpos : (0 : ℝ) < H := lt_trans zero_lt_one hHone
  have hscale : T < (H : ℝ) * δ := by
    exact (div_lt_iff₀ hδ).mp (lt_of_le_of_lt (le_max_right _ _) hH)
  refine ⟨max (D + 2) (D * H + 1), le_max_left _ _, ?_⟩
  intro p hdeg hnode t ht
  let q : Polynomial ℝ := p.comp (C (H : ℝ) * X)
  have hq : q.natDegree ≤ D := (natDegree_comp_C_mul_X_le p (H : ℝ)).trans hdeg
  have hqnode : ∀ j ≤ D, |q.eval (j : ℝ)| ≤ 1 / 2 := by
    intro j hj
    have hjH : j * H < max (D + 2) (D * H + 1) :=
      lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.mul_le_mul_right H hj)) (le_max_right _ _)
    simpa [q, Polynomial.eval_comp, Nat.cast_mul, mul_comm] using hnode (j * H) hjH
  have hu : |t / (H : ℝ)| < δ := by
    rw [abs_of_nonneg (div_nonneg ht.1 hHpos.le)]
    apply (div_lt_iff₀ hHpos).mpr
    nlinarith [ht.2, hscale]
  have hf := hflat q hq hqnode (t / (H : ℝ)) hu
  simpa [q, Polynomial.eval_comp, hHpos.ne', mul_div_cancel₀] using hf

/-- A bound on the unit interval bounds every polynomial coefficient by one
constant depending only on the degree bound. This is the coefficient-boundedness
ingredient in the compactness argument preceding Lemma 3.5. -/
theorem exists_uniform_coeff_bound_on_unit_interval (D : ℕ) :
    ∃ C > (0 : ℝ), ∀ (p : Polynomial ℝ), p.natDegree ≤ D →
      ∀ B : ℝ, (∀ t ∈ Set.Icc (0 : ℝ) 1, |p.eval t| ≤ B) →
      ∀ j : ℕ, |p.coeff j| ≤ C * B := by
  let nodes : ℕ → ℝ := fun i => (i : ℝ) / (D + 1 : ℕ)
  let b : ℕ → Polynomial ℝ := Lagrange.basis (Finset.range (D + 1)) nodes
  let c : ℕ → ℝ := fun j => ∑ i ∈ Finset.range (D + 1), |(b i).coeff j|
  let C : ℝ := 1 + ∑ j ∈ Finset.range (D + 1), c j
  have hc : ∀ j, 0 ≤ c j := by
    intro j
    exact Finset.sum_nonneg fun i hi => abs_nonneg _
  have hC : 0 < C := by
    have hs : 0 ≤ ∑ j ∈ Finset.range (D + 1), c j := Finset.sum_nonneg fun j hj => hc j
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro p hdeg B hbound j
  have hB : 0 ≤ B := (abs_nonneg (p.eval 0)).trans (hbound 0 (by simp))
  by_cases hj : j ≤ D
  · have hD : (0 : ℝ) < (D + 1 : ℕ) := by positivity
    have hinj : Set.InjOn nodes (↑(Finset.range (D + 1))) := by
      intro i hi k hk hik
      dsimp [nodes] at hik
      have heq : (i : ℝ) = (k : ℝ) := (div_left_inj' hD.ne').mp hik
      exact_mod_cast heq
    have hd : p.degree < ((Finset.range (D + 1)).card : WithBot ℕ) := by
      simp only [Finset.card_range]
      exact p.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hdeg)
    have hpoly := Lagrange.eq_interpolate hinj hd
    have hcoeff : p.coeff j = ∑ i ∈ Finset.range (D + 1), p.eval (nodes i) * (b i).coeff j := by
      have he := congrArg (fun q : Polynomial ℝ => q.coeff j) hpoly
      simpa only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul] using he
    have hnode : ∀ i ∈ Finset.range (D + 1), |p.eval (nodes i)| ≤ B := by
      intro i hi
      apply hbound
      have hiR : (i : ℝ) ≤ (D + 1 : ℕ) := by exact_mod_cast (Nat.le_of_lt (Finset.mem_range.mp hi))
      dsimp [nodes]
      constructor
      · positivity
      · exact (div_le_one hD).mpr hiR
    have hsmall : |p.coeff j| ≤ B * c j := by
      rw [hcoeff]
      calc
        |∑ i ∈ Finset.range (D + 1), p.eval (nodes i) * (b i).coeff j| ≤
            ∑ i ∈ Finset.range (D + 1), |p.eval (nodes i) * (b i).coeff j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range (D + 1), B * |(b i).coeff j| := by
          apply Finset.sum_le_sum
          intro i hi
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hnode i hi) (abs_nonneg _)
        _ = B * c j := by rw [Finset.mul_sum]
    have hjmem : j ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have hcC : c j ≤ C := by
      have hs := Finset.single_le_sum (fun k hk => hc k) hjmem
      dsimp [C]
      linarith
    exact hsmall.trans (by nlinarith)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (Nat.lt_of_not_ge hj)),
      abs_zero]
    exact mul_nonneg hC.le hB

end NilBohr
end

/-! ## NilBohr.CoefficientCompactness -/

/-!
# Compactness of normalized polynomial-curve families

The coefficient-space compactness assertion in Section 3.6 of
Alweiss--Farhangi, arXiv:2610.16605v4. A curve has a finite collection
of coordinates, each an ordinary polynomial of degree at most `D`.
The coordinates are represented by their coefficient arrays, so the
ambient space is an explicit finite-dimensional real vector space.
-/

section

noncomputable section

namespace NilBohr

open Polynomial

variable {ι : Type*} [Fintype ι]

/-- The scalar polynomial represented by a length-`D+1` coefficient vector. -/
def coefficientPolynomial (D : ℕ) (a : Fin (D + 1) → ℝ) : Polynomial ℝ := by
  classical
  exact Polynomial.ofFn (D + 1) a

/-- Evaluation of a polynomial curve with finitely many real coordinates. -/
def coefficientCurve (D : ℕ) (a : ι → Fin (D + 1) → ℝ) (t : ℝ) : ι → ℝ :=
  fun i => ∑ j : Fin (D + 1), a i j * t ^ (j : ℕ)

theorem coefficientPolynomial_natDegree_le (D : ℕ) (a : Fin (D + 1) → ℝ) :
    (coefficientPolynomial D a).natDegree ≤ D := by
  classical
  exact Nat.le_of_lt_succ (Polynomial.ofFn_natDegree_lt (by omega) a)

@[simp]
theorem coefficientPolynomial_coeff (D : ℕ) (a : Fin (D + 1) → ℝ) (j : Fin (D + 1)) :
    (coefficientPolynomial D a).coeff (j : ℕ) = a j := by
  classical
  exact Polynomial.ofFn_coeff_eq_val_of_lt a j.isLt

theorem coefficientPolynomial_eval (D : ℕ) (a : Fin (D + 1) → ℝ) (t : ℝ) :
    (coefficientPolynomial D a).eval t = ∑ j : Fin (D + 1), a j * t ^ (j : ℕ) := by
  classical
  simp only [coefficientPolynomial, Polynomial.ofFn_eq_sum_monomial,
    Polynomial.eval_finsetSum, Polynomial.eval_monomial]

omit [Fintype ι] in
/-- Joint continuity in all polynomial coefficients and the real time. -/
theorem continuous_coefficientCurve (D : ℕ) :
    Continuous (fun z : (ι → Fin (D + 1) → ℝ) × ℝ => coefficientCurve D z.1 z.2) := by
  apply continuous_pi
  intro i
  change Continuous (fun z : (ι → Fin (D + 1) → ℝ) × ℝ =>
    ∑ j : Fin (D + 1), z.1 i j * z.2 ^ (j : ℕ))
  apply continuous_finsetSum
  intro j hj
  have hi : Continuous (fun z : (ι → Fin (D + 1) → ℝ) × ℝ => z.1 i) :=
    (continuous_apply i).comp continuous_fst
  have hij : Continuous (fun z : (ι → Fin (D + 1) → ℝ) × ℝ => z.1 i j) :=
    (continuous_apply j).comp hi
  exact hij.mul (continuous_snd.pow (j : ℕ))

omit [Fintype ι] in
theorem continuous_coefficientCurve_at (D : ℕ) (t : ℝ) :
    Continuous (fun a : ι → Fin (D + 1) → ℝ => coefficientCurve D a t) :=
  (continuous_coefficientCurve (ι := ι) D).comp (continuous_id.prodMk continuous_const)

/-- The normalized family `K` from (3.16), in concrete coefficient coordinates. -/
def normalizedPolynomialCurves (D : ℕ) (ρ : ℝ) : Set (ι → Fin (D + 1) → ℝ) :=
  {a | (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖coefficientCurve D a t‖ ≤ 1) ∧
    ‖coefficientCurve D a 1 - coefficientCurve D a 0‖ = ρ}

theorem isClosed_normalizedPolynomialCurves (D : ℕ) (ρ : ℝ) :
    IsClosed (normalizedPolynomialCurves (ι := ι) D ρ) := by
  have hbound : IsClosed {a : ι → Fin (D + 1) → ℝ |
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖coefficientCurve D a t‖ ≤ 1} := by
    have hclosed : IsClosed (⋂ (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1),
        {a : ι → Fin (D + 1) → ℝ | ‖coefficientCurve D a t‖ ≤ 1}) :=
      isClosed_iInter fun t => isClosed_iInter fun ht =>
        isClosed_le (continuous_coefficientCurve_at (ι := ι) D t).norm continuous_const
    simpa only [Set.ofPred_forall] using hclosed
  have hendpoint : IsClosed {a : ι → Fin (D + 1) → ℝ |
      ‖coefficientCurve D a 1 - coefficientCurve D a 0‖ = ρ} :=
    isClosed_eq ((continuous_coefficientCurve_at (ι := ι) D 1).sub
      (continuous_coefficientCurve_at (ι := ι) D 0)).norm continuous_const
  exact hbound.inter hendpoint

/-- The concrete normalized polynomial family is compact. This includes the
paper's matrix curves after indexing their off-diagonal coordinates by `ι`. -/
theorem isCompact_normalizedPolynomialCurves (D : ℕ) (ρ : ℝ) :
    IsCompact (normalizedPolynomialCurves (ι := ι) D ρ) := by
  classical
  obtain ⟨C, hC, hcoeff⟩ := exists_uniform_coeff_bound_on_unit_interval D
  apply (isCompact_closedBall (0 : ι → Fin (D + 1) → ℝ) C).of_isClosed_subset
    (isClosed_normalizedPolynomialCurves D ρ)
  intro a ha
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg hC.le).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg hC.le).mpr
  intro j
  have hpbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(coefficientPolynomial D (a i)).eval t| ≤ (1 : ℝ) := by
    intro t ht
    rw [coefficientPolynomial_eval]
    have hi := norm_le_pi_norm (coefficientCurve D a t) i
    have hall := ha.1 t ht
    simpa only [coefficientCurve, Real.norm_eq_abs] using hi.trans hall
  have hh := hcoeff (coefficientPolynomial D (a i))
    (coefficientPolynomial_natDegree_le D (a i)) 1 hpbound (j : ℕ)
  simpa only [coefficientPolynomial_coeff, mul_one, Real.norm_eq_abs] using hh

end NilBohr
end
end

/-! ## NilBohr.PolynomialOscillation -/

/-!
# Nonconstancy of finite polynomial selections

This file isolates the finite-root argument in Lemma 3.4 of
Alweiss--Farhangi, arXiv:2610.16605v4. A function selecting at each point
one of finitely many nonconstant polynomials cannot be constant on a
nondegenerate interval. In the paper the selecting function is a
finite minimum of squared-coordinate polynomials.
-/

section

namespace NilBohr

open Polynomial

/-- A finite sum of squares of real polynomials is nonconstant whenever at
least one summand is nonconstant. The proof extracts the coefficient at twice
the largest coordinate degree, so no cancellation of the top degree is hidden. -/
theorem natDegree_sum_squares_pos {ι : Type*} (s : Finset ι)
    (p : ι → Polynomial ℝ) (h : ∃ i ∈ s, 0 < (p i).natDegree) :
    0 < (∑ i ∈ s, (p i) ^ 2).natDegree := by
  classical
  obtain ⟨i, hi, hiPos⟩ := h
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun k => (p k).natDegree) ⟨i, hi⟩
  have hD : 0 < (p j).natDegree := hiPos.trans_le (hmax i hi)
  have hpj : p j ≠ 0 := by
    intro hzero
    simp only [hzero, Polynomial.natDegree_zero] at hD
    exact (lt_irrefl 0) hD
  have htop : (p j).coeff (p j).natDegree ≠ 0 := by
    rw [Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hpj
  have hcoeff : (∑ k ∈ s, (p k) ^ 2).coeff ((p j).natDegree + (p j).natDegree) =
      ∑ k ∈ s, ((p k).coeff (p j).natDegree) ^ 2 := by
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro k hk
    rw [pow_two, Polynomial.coeff_mul_add_eq_of_natDegree_le (hmax k hk) (hmax k hk),
      pow_two]
  have hpos : 0 < (∑ k ∈ s, (p k) ^ 2).coeff ((p j).natDegree + (p j).natDegree) := by
    rw [hcoeff]
    apply Finset.sum_pos' (fun k hk => sq_nonneg _)
    exact ⟨j, hj, sq_pos_of_ne_zero htop⟩
  exact (Nat.add_pos_left hD _).trans_le (Polynomial.le_natDegree_of_ne_zero hpos.ne')

/-- A level set of a nonconstant real polynomial is finite. -/
theorem finite_polynomial_level_set (p : Polynomial ℝ) (hp : 0 < p.natDegree) (c : ℝ) :
    Set.Finite {t : ℝ | p.eval t = c} := by
  have hne : p - C c ≠ 0 := by
    intro heq
    have hpC : p = C c := sub_eq_zero.mp heq
    rw [hpC, Polynomial.natDegree_C] at hp
    exact (lt_irrefl 0) hp
  simpa only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
    using Polynomial.finite_setOfPred_isRoot hne

/-- Finitely many nonconstant polynomials cannot cover an interval with one
prescribed level set. The witnessing point lies in the open interval. -/
theorem exists_avoiding_finite_polynomial_levels {ι : Type*} (s : Finset ι)
    (p : ι → Polynomial ℝ) (hp : ∀ i ∈ s, 0 < (p i).natDegree)
    (a b c : ℝ) (hab : a < b) :
    ∃ t ∈ Set.Ioo a b, ∀ i ∈ s, (p i).eval t ≠ c := by
  classical
  let bad : Set ℝ := ⋃ i ∈ (↑s : Set ι), {t : ℝ | (p i).eval t = c}
  have hbad : bad.Finite := by
    apply s.finite_toSet.biUnion
    intro i hi
    exact finite_polynomial_level_set (p i) (hp i hi) c
  obtain ⟨t, ht, hnot⟩ := (Set.Ioo_infinite hab).exists_notMem_finite hbad
  refine ⟨t, ht, ?_⟩
  intro i hi heq
  apply hnot
  simp only [bad, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_coe]
  exact ⟨i, hi, heq⟩

/-- The abstract finite-minimum nonconstancy argument of Lemma 3.4.
No regularity of the selecting function is needed. -/
theorem finite_polynomial_selection_not_constant {ι : Type*} (s : Finset ι)
    (p : ι → Polynomial ℝ) (hp : ∀ i ∈ s, 0 < (p i).natDegree)
    (a b : ℝ) (hab : a < b) (F : ℝ → ℝ)
    (hselect : ∀ t ∈ Set.Icc a b, ∃ i ∈ s, F t = (p i).eval t) :
    ¬ ∃ c : ℝ, ∀ t ∈ Set.Icc a b, F t = c := by
  rintro ⟨c, hc⟩
  obtain ⟨t, ht, havoid⟩ := exists_avoiding_finite_polynomial_levels s p hp a b c hab
  have ht' : t ∈ Set.Icc a b := ⟨ht.1.le, ht.2.le⟩
  obtain ⟨i, hi, heq⟩ := hselect t ht'
  exact havoid i hi (heq.symm.trans (hc t ht'))

/-- The compactness mechanism behind the uniform oscillation bound (3.17).
Continuity in the family parameter, and nonconstancy of each member, give one
positive oscillation lower bound for the entire compact family. The assumptions
are explicit: applying this to the paper's family still requires constructing
that family and proving its compactness. -/
theorem compact_family_uniform_oscillation {X : Type*} [TopologicalSpace X]
    (K : Set X) (hK : IsCompact K) (f : X → ℝ → ℝ)
    (hcont : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (fun x => f x t))
    (hvar : ∀ x ∈ K, ∃ u ∈ Set.Icc (0 : ℝ) 1,
      ∃ v ∈ Set.Icc (0 : ℝ) 1, f x u ≠ f x v) :
    ∃ η > (0 : ℝ), ∀ x ∈ K, ∃ u ∈ Set.Icc (0 : ℝ) 1,
      ∃ v ∈ Set.Icc (0 : ℝ) 1, η ≤ |f x u - f x v| := by
  classical
  let U : ℕ → Set X := fun n =>
    ⋃ (u : ℝ) (_ : u ∈ Set.Icc (0 : ℝ) 1),
    ⋃ (v : ℝ) (_ : v ∈ Set.Icc (0 : ℝ) 1),
      {x : X | 1 / (n + 1 : ℝ) < |f x u - f x v|}
  have hUopen : ∀ n, IsOpen (U n) := by
    intro n
    apply isOpen_iUnion
    intro u
    apply isOpen_iUnion
    intro hu
    apply isOpen_iUnion
    intro v
    apply isOpen_iUnion
    intro hv
    exact isOpen_lt continuous_const ((hcont u hu).sub (hcont v hv)).abs
  have hcover : K ⊆ ⋃ n, U n := by
    intro x hx
    obtain ⟨u, hu, v, hv, hne⟩ := hvar x hx
    have hpos : 0 < |f x u - f x v| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    simp only [U, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨n, u, hu, v, hv, hn⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hUopen hcover
  let N : ℕ := s.sup id
  refine ⟨1 / (N + 1 : ℝ), by positivity, ?_⟩
  intro x hx
  have hxU := hs hx
  simp only [U, Set.mem_iUnion, Set.mem_ofPred_eq] at hxU
  obtain ⟨n, hn, u, hu, v, hv, hlt⟩ := hxU
  refine ⟨u, hu, v, hv, ?_⟩
  have hnN : n ≤ N := Finset.le_sup (f := id) hn
  have hnR : (n : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnN 1
  exact (one_div_le_one_div_of_le (by positivity) hnR).trans hlt.le

end NilBohr
end

/-! ## NilBohr.MatrixPolynomialOscillation -/

/-!
# Polynomial energy and unitriangular coordinates

The sum of squares in the lattice-minimum size function cannot be constant
along a nonconstant polynomial unitriangular curve, even after multiplication
by any fixed unitriangular matrix. This supplies the algebraic part of
Lemma 3.4 and the coordinate chart needed for the normalized compact family.
-/

section

noncomputable section

namespace NilBohr.MatrixPolynomialOscillation

open Polynomial Matrix WeightedMatrices PolynomialRounding
open scoped BigOperators

variable {n : ℕ}

/-- Coordinates strictly above the diagonal. -/
abbrev OffDiagonal (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

/-- The standard affine coordinate chart of the unitriangular group. -/
def coordinateMatrix {R : Type*} [Zero R] [One R]
    (x : OffDiagonal n → R) : Matrix (Fin n) (Fin n) R :=
  fun i j => if h : i < j then x ⟨(i, j), h⟩ else if i = j then 1 else 0

theorem unitUpper_coordinateMatrix {R : Type*} [Zero R] [One R]
    (x : OffDiagonal n → R) : UnitUpper (coordinateMatrix x) := by
  constructor
  · intro i j hji
    simp [coordinateMatrix, not_lt_of_ge hji.le, ne_of_gt hji]
  · intro i
    simp [coordinateMatrix]

theorem coordinateMatrix_injective {R : Type*} [Zero R] [One R] :
    Function.Injective (coordinateMatrix (n := n) (R := R)) := by
  intro x y h
  funext ij
  have he := congrArg (fun A : Matrix (Fin n) (Fin n) R => A ij.val.1 ij.val.2) h
  simpa only [coordinateMatrix, dite_eq_left ij.property] using he

theorem continuous_coordinateMatrix :
    Continuous (coordinateMatrix (n := n) (R := ℝ)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases hij : i < j
  · simpa only [coordinateMatrix, dite_eq_left hij] using
      (continuous_apply (⟨(i, j), hij⟩ : OffDiagonal n))
  · simp only [coordinateMatrix, dite_eq_right hij]
    exact continuous_const

/-- Right multiplication by a unitriangular matrix is injective. The proof
uses only triangular back-substitution, not a chosen inverse. -/
theorem mul_right_injective_unitUpper {R : Type*} [Ring R]
    (C : Matrix (Fin n) (Fin n) R) (hC : UnitUpper C) :
    Function.Injective (fun A : Matrix (Fin n) (Fin n) R => A * C) := by
  have hzero : ∀ A : Matrix (Fin n) (Fin n) R, A * C = 0 → A = 0 := by
    intro A hA
    have hentry : ∀ m : ℕ, ∀ j : Fin n, j.val = m → ∀ i, A i j = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro j hj i
        have hm := congrArg (fun B : Matrix (Fin n) (Fin n) R => B i j) hA
        rw [Matrix.mul_apply, Finset.sum_eq_single j] at hm
        · simpa only [hC.2 j, mul_one, Matrix.zero_apply] using hm
        · intro k hk hkj
          by_cases hlt : k < j
          · rw [ih k.val (by have hk : k.val < j.val := hlt; omega) k rfl i, zero_mul]
          · have hjk : j < k := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hkj)
            rw [hC.1 k j hjk, mul_zero]
        · simp
    ext i j
    exact hentry j.val j rfl i
  intro A B h
  change A * C = B * C at h
  have hz : (A - B) * C = 0 := by rw [sub_mul, h, sub_self]
  exact sub_eq_zero.mp (hzero (A - B) hz)

def constantMatrix (C : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ[X] := fun i j => Polynomial.C (C i j)

theorem unitUpper_constantMatrix (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : UnitUpper C) : UnitUpper (constantMatrix C) := by
  constructor
  · intro i j hji
    simp [constantMatrix, hC.1 i j hji]
  · intro i
    simp [constantMatrix, hC.2 i]

@[simp] theorem evalMat_constantMatrix (C : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    evalMat (constantMatrix C) t = C := by
  ext i j
  simp [constantMatrix, evalMat]

/-- Some strictly upper entry stays nonconstant after every fixed
unitriangular right translation of a nonconstant polynomial curve. -/
theorem exists_pos_natDegree_mul_constant
    (Q : Matrix (Fin n) (Fin n) ℝ[X]) (hQ : UnitUpper Q)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : UnitUpper C)
    (u v : ℝ) (huv : evalMat Q u ≠ evalMat Q v) :
    ∃ i j : Fin n, i < j ∧ 0 < ((Q * constantMatrix C) i j).natDegree := by
  by_contra! h
  apply huv
  apply mul_right_injective_unitUpper C hC
  change evalMat Q u * C = evalMat Q v * C
  suffices heq : evalMat (Q * constantMatrix C) u = evalMat (Q * constantMatrix C) v by
    simpa only [evalMat_mul, evalMat_constantMatrix] using heq
  have hprod := unitUpper_mul Q (constantMatrix C) hQ (unitUpper_constantMatrix C hC)
  ext i j
  by_cases hij : i < j
  · have hp := Polynomial.eq_C_of_natDegree_le_zero (h i j hij)
    change ((Q * constantMatrix C) i j).eval u = ((Q * constantMatrix C) i j).eval v
    rw [hp]
    simp only [Polynomial.eval_C]
  · rcases lt_or_eq_of_le (le_of_not_gt hij) with hji | hji
    · simp [evalMat, hprod.1 i j hji]
    · subst j
      simp [evalMat, hprod.2 i]

/-- The polynomial whose values are the squared strictly-upper coordinate
norms used by the size function. -/
def energyPolynomial (Q : Matrix (Fin n) (Fin n) ℝ[X]) : ℝ[X] :=
  ∑ i, ∑ j, if i < j then (Q i j) ^ 2 else 0

theorem energyPolynomial_natDegree_pos
    (Q : Matrix (Fin n) (Fin n) ℝ[X])
    (hQ : ∃ i j : Fin n, i < j ∧ 0 < (Q i j).natDegree) :
    0 < (energyPolynomial Q).natDegree := by
  classical
  let p : Fin n × Fin n → ℝ[X] := fun ij => if ij.1 < ij.2 then Q ij.1 ij.2 else 0
  have hp : ∃ ij ∈ (Finset.univ : Finset (Fin n × Fin n)), 0 < (p ij).natDegree := by
    obtain ⟨i, j, hij, hdeg⟩ := hQ
    exact ⟨(i, j), Finset.mem_univ _, by simpa [p, hij] using hdeg⟩
  have hid : energyPolynomial Q = ∑ ij : Fin n × Fin n, (p ij) ^ 2 := by
    simp only [energyPolynomial, Fintype.sum_prod_type, p]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> simp
  rw [hid]
  exact natDegree_sum_squares_pos Finset.univ p hp

theorem translated_energyPolynomial_natDegree_pos
    (Q : Matrix (Fin n) (Fin n) ℝ[X]) (hQ : UnitUpper Q)
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : UnitUpper C)
    (u v : ℝ) (huv : evalMat Q u ≠ evalMat Q v) :
    0 < (energyPolynomial (Q * constantMatrix C)).natDegree :=
  energyPolynomial_natDegree_pos _ (exists_pos_natDegree_mul_constant Q hQ C hC u v huv)

theorem eval_energyPolynomial (Q : Matrix (Fin n) (Fin n) ℝ[X]) (t : ℝ) :
    (energyPolynomial Q).eval t =
      ∑ i, ∑ j, if i < j then (evalMat Q t i j) ^ 2 else 0 := by
  simp only [energyPolynomial, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs <;> simp [evalMat]

/-- Polynomial matrices associated to the coefficient chart. -/
def coefficientMatrix (D : ℕ) (a : OffDiagonal n → Fin (D + 1) → ℝ) :
    Matrix (Fin n) (Fin n) ℝ[X] :=
  coordinateMatrix (fun ij => coefficientPolynomial D (a ij))

theorem evalMat_coefficientMatrix (D : ℕ) (a : OffDiagonal n → Fin (D + 1) → ℝ)
    (t : ℝ) :
    evalMat (coefficientMatrix D a) t = coordinateMatrix (coefficientCurve D a t) := by
  ext i j
  simp only [coefficientMatrix, evalMat, coordinateMatrix]
  split_ifs <;> simp [coefficientCurve, coefficientPolynomial_eval]

theorem normalized_coefficientMatrix_endpoints_distinct (D : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (a : OffDiagonal n → Fin (D + 1) → ℝ)
    (ha : a ∈ normalizedPolynomialCurves D ρ) :
    evalMat (coefficientMatrix D a) 0 ≠ evalMat (coefficientMatrix D a) 1 := by
  intro heq
  rw [evalMat_coefficientMatrix, evalMat_coefficientMatrix] at heq
  have heq' := coordinateMatrix_injective heq
  have hnorm := ha.2
  rw [heq', sub_self, norm_zero] at hnorm
  linarith

/-- A finite selection of translated energy polynomials cannot stay
constant on any nondegenerate real interval. Continuity of the selection
is not needed for this purely algebraic assertion. -/
theorem finite_energy_selection_varies
    (Q : Matrix (Fin n) (Fin n) ℝ[X]) (hQ : UnitUpper Q)
    (u v : ℝ) (huv : evalMat Q u ≠ evalMat Q v)
    (S : Finset (Matrix (Fin n) (Fin n) ℝ)) (hS : ∀ C ∈ S, UnitUpper C)
    (a b : ℝ) (hab : a < b) (F : ℝ → ℝ)
    (hselect : ∀ t ∈ Set.Icc a b, ∃ C ∈ S,
      F t = ∑ i, ∑ j, if i < j then ((evalMat Q t * C) i j) ^ 2 else 0) :
    ∃ s ∈ Set.Icc a b, ∃ t ∈ Set.Icc a b, F s ≠ F t := by
  have hpos : ∀ C ∈ S, 0 < (energyPolynomial (Q * constantMatrix C)).natDegree := by
    intro C hC
    exact translated_energyPolynomial_natDegree_pos Q hQ C (hS C hC) u v huv
  have hsel : ∀ t ∈ Set.Icc a b, ∃ C ∈ S,
      F t = (energyPolynomial (Q * constantMatrix C)).eval t := by
    intro t ht
    obtain ⟨C, hC, heq⟩ := hselect t ht
    refine ⟨C, hC, ?_⟩
    simpa only [eval_energyPolynomial, evalMat_mul, evalMat_constantMatrix] using heq
  have hn := finite_polynomial_selection_not_constant S
    (fun C => energyPolynomial (Q * constantMatrix C)) hpos a b hab F hsel
  by_contra! h
  apply hn
  refine ⟨F a, ?_⟩
  intro t ht
  exact (h a ⟨le_rfl, hab.le⟩ t ht).symm

/-- In the normalized coefficient family, the positive endpoint displacement
supplies the nonconstant-curve hypothesis in `finite_energy_selection_varies`. -/
theorem normalized_finite_energy_selection_varies
    (D : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (a : OffDiagonal n → Fin (D + 1) → ℝ)
    (ha : a ∈ normalizedPolynomialCurves D ρ)
    (S : Finset (Matrix (Fin n) (Fin n) ℝ)) (hS : ∀ C ∈ S, UnitUpper C)
    (F : (OffDiagonal n → ℝ) → ℝ)
    (hselect : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ C ∈ S,
      F (coefficientCurve D a t) =
        ∑ i, ∑ j, if i < j then
          ((coordinateMatrix (coefficientCurve D a t) * C) i j) ^ 2 else 0) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      F (coefficientCurve D a u) ≠ F (coefficientCurve D a v) := by
  apply finite_energy_selection_varies (coefficientMatrix D a)
    (unitUpper_coordinateMatrix _) 0 1
    (normalized_coefficientMatrix_endpoints_distinct D ρ hρ a ha)
    S hS 0 1 zero_lt_one (fun t => F (coefficientCurve D a t))
  simpa only [evalMat_coefficientMatrix] using hselect

end NilBohr.MatrixPolynomialOscillation
end
end

/-! ## NilBohr.UniformSampling -/

/-!
# Real-parameter meshes and shell sampling

Analytic ingredients in Lemma 3.5 of Alweiss--Farhangi,
arXiv:2610.16605v4. The mesh parameter is a positive real number, not
an integer. The shell argument keeps a strict margin from boundaries.
-/

section

namespace NilBohr

/-- A point within a quarter-shell of its midpoint has the expected shell index. -/
theorem floor_eq_of_near_shell_midpoint (h y : ℝ) (hh : 0 < h) (z : ℤ)
    (hy : |y - ((z : ℝ) + 1 / 2) * h| < h / 4) :
    Int.floor (y / h) = z := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hy
  apply Int.floor_eq_iff.mpr
  constructor
  · apply (le_div_iff₀ hh).mpr
    nlinarith
  · apply (div_lt_iff₀ hh).mpr
    nlinarith

/-- The lower integer mesh approximates every point of `[0,1]`, including
the right endpoint, for an arbitrary positive real mesh parameter. -/
theorem floor_mesh_approximation (T u : ℝ) (hT : 0 < T)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    let j := Nat.floor (T * u)
    j ≤ Nat.floor T ∧ (j : ℝ) / T ∈ Set.Icc (0 : ℝ) 1 ∧
      |(j : ℝ) / T - u| < 1 / T := by
  let j := Nat.floor (T * u)
  have hjlo : (j : ℝ) ≤ T * u := Nat.floor_le (mul_nonneg hT.le hu.1)
  have hjhi : T * u < (j : ℝ) + 1 := Nat.lt_floor_add_one (T * u)
  have hju : (j : ℝ) / T ≤ u := (div_le_iff₀ hT).mpr (by nlinarith)
  refine ⟨Nat.floor_mono (by nlinarith [hu.2]), ⟨by positivity, hju.trans hu.2⟩, ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hju)]
  calc
    u - (j : ℝ) / T = (T * u - (j : ℝ)) / T := by
      field_simp
    _ < 1 / T := div_lt_div_of_pos_right (by linarith) hT

/-- Uniform continuity on a compact family gives a single mesh threshold
which samples every shell midpoint available in that family. The conclusion
uses exact consecutive integer shell indices, which in particular covers
all residue colors modulo `r`. -/
theorem compact_family_samples_shell_midpoints {X : Type*} [PseudoMetricSpace X]
    (K : Set X) (hK : IsCompact K) (f : X → ℝ → ℝ)
    (hcont : ContinuousOn (fun z : X × ℝ => f z.1 z.2)
      (K ×ˢ Set.Icc (0 : ℝ) 1))
    (r : ℕ) (h : ℝ) (hh : 0 < h)
    (hmid : ∀ x ∈ K, ∃ z : ℤ, ∀ s : ℕ, s < r →
      ∃ u ∈ Set.Icc (0 : ℝ) 1, f x u = ((z : ℝ) + s + 1 / 2) * h) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ x ∈ K, ∀ T : ℝ, T₀ ≤ T →
      ∃ z : ℤ, ∀ s : ℕ, s < r → ∃ j : ℕ, j ≤ Nat.floor T ∧
        Int.floor (f x ((j : ℝ) / T) / h) = z + s := by
  have huc := (hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp huc (h / 4) (by positivity)
  refine ⟨max 1 (1 / δ + 1), le_max_left _ _, ?_⟩
  intro x hx T hTlarge
  have hTone : 1 ≤ T := (le_max_left _ _).trans hTlarge
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one hTone
  have hTδ : 1 / δ < T := by
    have := (le_max_right 1 (1 / δ + 1)).trans hTlarge
    linarith
  have hmesh : 1 / T < δ := by
    apply (div_lt_iff₀ hT).mpr
    have hmul := (div_lt_iff₀ hδ).mp hTδ
    nlinarith
  obtain ⟨z, hz⟩ := hmid x hx
  refine ⟨z, ?_⟩
  intro s hs
  obtain ⟨u, hu, hvalue⟩ := hz s hs
  let j := Nat.floor (T * u)
  obtain ⟨hj, hju, hdist⟩ := floor_mesh_approximation T u hT hu
  refine ⟨j, hj, ?_⟩
  have hnear : |f x ((j : ℝ) / T) - f x u| < h / 4 := by
    have hh' := hclose (x, (j : ℝ) / T) ⟨hx, hju⟩ (x, u) ⟨hx, hu⟩
      (by
        simp only [Prod.dist_eq, dist_self, Real.dist_eq]
        rw [max_eq_right (abs_nonneg ((j : ℝ) / T - u))]
        exact hdist.trans hmesh)
    simpa only [Real.dist_eq] using hh'
  apply floor_eq_of_near_shell_midpoint h (f x ((j : ℝ) / T)) hh (z + s)
  simpa only [hvalue, Int.cast_add, Int.cast_natCast] using hnear

/-- Sufficient oscillation forces a continuous curve to pass through midpoints
of `r` consecutive shells. -/
theorem shell_midpoints_of_oscillation (f : ℝ → ℝ)
    (hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (r : ℕ) (hr : 1 ≤ r) (h : ℝ) (hh : 0 < h)
    (hvar : ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      20 * r * h ≤ |f u - f v|) :
    ∃ z : ℤ, ∀ s : ℕ, s < r → ∃ t ∈ Set.Icc (0 : ℝ) 1,
      f t = ((z : ℝ) + s + 1 / 2) * h := by
  obtain ⟨u, hu, v, hv, huv⟩ := hvar
  have hordered : ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1,
      20 * r * h ≤ f b - f a := by
    rcases le_total (f u) (f v) with hle | hle
    · refine ⟨u, hu, v, hv, ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at huv
      linarith
    · exact ⟨v, hv, u, hu, by simpa only [abs_of_nonneg (sub_nonneg.mpr hle)] using huv⟩
  obtain ⟨a, ha, b, hb, hwidth⟩ := hordered
  let z : ℤ := Int.floor (f a / h) + 1
  have hz : (z : ℝ) = (Int.floor (f a / h) : ℝ) + 1 := by simp [z]
  have hfloor : (Int.floor (f a / h) : ℝ) * h ≤ f a :=
    (le_div_iff₀ hh).mp (Int.floor_le (f a / h))
  have hnext : f a < ((Int.floor (f a / h) : ℝ) + 1) * h :=
    (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (f a / h))
  refine ⟨z, ?_⟩
  intro s hs
  have hsR : (s : ℝ) ≤ r := by exact_mod_cast hs.le
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hlower : f a ≤ ((z : ℝ) + s + 1 / 2) * h := by
    rw [hz]
    have hpos := mul_nonneg (show (0 : ℝ) ≤ s + 1 / 2 by positivity) hh.le
    nlinarith
  have hupper : ((z : ℝ) + s + 1 / 2) * h ≤ f b := by
    rw [hz]
    have hsr := mul_le_mul_of_nonneg_right (show (s : ℝ) + 3 / 2 ≤ r + 2 by linarith) hh.le
    have hrr := mul_le_mul_of_nonneg_right (show (r : ℝ) + 2 ≤ 20 * r by linarith) hh.le
    nlinarith
  exact isPreconnected_Icc.intermediate_value ha hb hcont ⟨hlower, hupper⟩

/-- Abstract form of the analytic part of Lemma 3.5: every sufficiently fine
real-parameter mesh of every curve in the compact family hits `r` consecutive
shell indices. -/
theorem compact_family_uniform_shell_sampling {X : Type*} [PseudoMetricSpace X]
    (K : Set X) (hK : IsCompact K) (f : X → ℝ → ℝ)
    (hcont : ContinuousOn (fun z : X × ℝ => f z.1 z.2)
      (K ×ˢ Set.Icc (0 : ℝ) 1))
    (r : ℕ) (hr : 1 ≤ r) (h : ℝ) (hh : 0 < h)
    (hvar : ∀ x ∈ K, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      20 * r * h ≤ |f x u - f x v|) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ x ∈ K, ∀ T : ℝ, T₀ ≤ T →
      ∃ z : ℤ, ∀ s : ℕ, s < r → ∃ j : ℕ, j ≤ Nat.floor T ∧
        Int.floor (f x ((j : ℝ) / T) / h) = z + s := by
  apply compact_family_samples_shell_midpoints K hK f hcont r h hh
  intro x hx
  have hg : Continuous (fun t : ℝ => (x, t)) := continuous_const.prodMk continuous_id
  have hfx : ContinuousOn (f x) (Set.Icc (0 : ℝ) 1) :=
    hcont.comp hg.continuousOn (fun t ht => ⟨hx, ht⟩)
  exact shell_midpoints_of_oscillation (f x) hfx r hr h hh (hvar x hx)

/-- Any consecutive block of `r` integer shell indices contains every residue
class modulo `r`. -/
theorem consecutive_shell_indices_cover_residues (z : ℤ) (r : ℕ) (hr : 0 < r)
    (c : ℕ) (hc : c < r) :
    ∃ s : ℕ, s < r ∧ (z + s) % (r : ℤ) = (c : ℤ) := by
  let s : ℕ := (((c : ℤ) - z) % (r : ℤ)).toNat
  have hrZ : (0 : ℤ) < r := by exact_mod_cast hr
  have hnonneg : 0 ≤ ((c : ℤ) - z) % (r : ℤ) := Int.emod_nonneg _ hrZ.ne'
  have hs : s < r := (Int.toNat_lt_of_ne_zero hr.ne').mpr (Int.emod_lt_of_pos _ hrZ)
  have hcast : (s : ℤ) = ((c : ℤ) - z) % (r : ℤ) := Int.toNat_of_nonneg hnonneg
  refine ⟨s, hs, ?_⟩
  rw [hcast, Int.add_emod_emod, add_sub_cancel, Int.emod_eq_of_lt]
  · exact Int.natCast_nonneg c
  · exact_mod_cast hc

/-- Full abstract all-color sampling statement of Lemma 3.5. The actual
polynomial family and the actual size function remain parameters, with
compactness, continuity, and the oscillation bound required explicitly. -/
theorem compact_family_uniform_all_color_sampling {X : Type*} [PseudoMetricSpace X]
    (K : Set X) (hK : IsCompact K) (f : X → ℝ → ℝ)
    (hcont : ContinuousOn (fun z : X × ℝ => f z.1 z.2)
      (K ×ˢ Set.Icc (0 : ℝ) 1))
    (r : ℕ) (hr : 1 ≤ r) (h : ℝ) (hh : 0 < h)
    (hvar : ∀ x ∈ K, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      20 * r * h ≤ |f x u - f x v|) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ x ∈ K, ∀ T : ℝ, T₀ ≤ T →
      ∀ c : ℕ, c < r → ∃ j : ℕ, j ≤ Nat.floor T ∧
        Int.floor (f x ((j : ℝ) / T) / h) % (r : ℤ) = (c : ℤ) := by
  obtain ⟨T₀, hT₀, hsample⟩ := compact_family_uniform_shell_sampling K hK f hcont r hr h hh hvar
  refine ⟨T₀, hT₀, ?_⟩
  intro x hx T hT c hc
  obtain ⟨z, hz⟩ := hsample x hx T hT
  obtain ⟨s, hs, hcolor⟩ := consecutive_shell_indices_cover_residues z r (by omega) c hc
  obtain ⟨j, hj, hindex⟩ := hz s hs
  exact ⟨j, hj, by rw [hindex]; exact hcolor⟩

end NilBohr
end

/-! ## NilBohr.FirstExit -/

/-!
# The real first-exit argument

The scalar topological step of Proposition 3.7 in Alweiss--Farhangi,
arXiv:2610.16605v4. First exit is taken at a real time, not rounded to
an integer. The sampling hypothesis is isolated explicitly from the
topological deduction.
-/

section

namespace NilBohr

/-- A continuous function which reaches a level above its initial value has
a first real crossing, and stays below that level up to the crossing. -/
theorem exists_first_real_crossing (f : ℝ → ℝ) (hf : Continuous f)
    (ρ J : ℝ) (hstart : f 0 < ρ)
    (hcross : ∃ u ∈ Set.Icc (0 : ℝ) J, ρ ≤ f u) :
    ∃ T ∈ Set.Icc (0 : ℝ) J, f T = ρ ∧
      ∀ u ∈ Set.Icc (0 : ℝ) T, f u ≤ ρ := by
  classical
  let A : Set ℝ := Set.Icc 0 J ∩ {t : ℝ | f t = ρ}
  have hAcompact : IsCompact A :=
    isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  have hAnonempty : A.Nonempty := by
    obtain ⟨u, hu, hfu⟩ := hcross
    have hroot := intermediate_value_Icc hu.1 hf.continuousOn ⟨hstart.le, hfu⟩
    obtain ⟨t, ht, hft⟩ := hroot
    exact ⟨t, ⟨⟨ht.1, ht.2.trans hu.2⟩, hft⟩⟩
  obtain ⟨T, hT, hmin⟩ := hAcompact.exists_isMinOn hAnonempty continuousOn_id
  refine ⟨T, hT.1, hT.2, ?_⟩
  intro u hu
  by_contra hbad
  have hfu : ρ < f u := lt_of_not_ge hbad
  have hroot := intermediate_value_Icc hu.1 hf.continuousOn ⟨hstart.le, hfu.le⟩
  obtain ⟨v, hv, hfv⟩ := hroot
  have hvA : v ∈ A := ⟨⟨hv.1, hv.2.trans (hu.2.trans hT.1.2)⟩, hfv⟩
  have hTv : T ≤ v := hmin hvA
  have huT : u = T := le_antisymm hu.2 (hTv.trans hv.2)
  rw [huT, hT.2] at hfu
  exact (lt_irrefl ρ) hfu

/-- A strict initial bound forces every first crossing to occur after the
prescribed initial time. -/
theorem first_real_crossing_after_initial_interval (f : ℝ → ℝ) (hf : Continuous f)
    (ρ J T₀ : ℝ) (hstart : f 0 < ρ)
    (hinitial : ∀ t ∈ Set.Icc (0 : ℝ) T₀, f t < ρ)
    (hcross : ∃ u ∈ Set.Icc (0 : ℝ) J, ρ ≤ f u) :
    ∃ T ∈ Set.Icc (0 : ℝ) J, T₀ < T ∧ f T = ρ ∧
      ∀ u ∈ Set.Icc (0 : ℝ) T, f u ≤ ρ := by
  obtain ⟨T, hT, hlevel, hbefore⟩ := exists_first_real_crossing f hf ρ J hstart hcross
  refine ⟨T, hT, ?_, hlevel, hbefore⟩
  by_contra hbad
  have hsmall := hinitial T ⟨hT.1, le_of_not_gt hbad⟩
  rw [hlevel] at hsmall
  exact (lt_irrefl ρ) hsmall

/-- The omitted-color contradiction using a first *real* crossing. The
sampling hypothesis need only hold for curves stopped exactly at the first
crossing, and its sample range is explicitly `0,...,floor(T)`. -/
theorem no_real_excursion_of_omitted_color {Color : Type*}
    (f : ℝ → ℝ) (hf : Continuous f) (ρ J T₀ : ℝ)
    (hstart : f 0 < ρ)
    (hinitial : ∀ t ∈ Set.Icc (0 : ℝ) T₀, f t < ρ)
    (color : ℕ → Color) (omitted : Color)
    (hsample : ∀ T ∈ Set.Icc (0 : ℝ) J, T₀ < T → f T = ρ →
      (∀ u ∈ Set.Icc (0 : ℝ) T, f u ≤ ρ) →
      ∃ j : ℕ, j ≤ Nat.floor T ∧ color j = omitted)
    (homit : ∀ j : ℕ, j ≤ Nat.floor J → color j ≠ omitted) :
    ∀ t ∈ Set.Icc (0 : ℝ) J, f t < ρ := by
  intro t ht
  by_contra hbad
  have hcross : ∃ u ∈ Set.Icc (0 : ℝ) J, ρ ≤ f u := ⟨t, ht, le_of_not_gt hbad⟩
  obtain ⟨T, hT, hlarge, hlevel, hbefore⟩ :=
    first_real_crossing_after_initial_interval f hf ρ J T₀ hstart hinitial hcross
  obtain ⟨j, hj, hcolor⟩ := hsample T hT hlarge hlevel hbefore
  exact homit j (hj.trans (Nat.floor_mono hT.2)) hcolor

end NilBohr
end

/-! ## NilBohr.NormalizedColoring -/

/-!
# Shell coloring and confinement of polynomial curves

This file connects the concrete compact coefficient family, uniform
all-color sampling, initial flatness, and the real first-exit argument.
The size function `F` is an explicit parameter: its continuity and
nonconstancy on normalized curves remain hypotheses, rather than being
assumed silently or encoded as axioms.
-/

section

noncomputable section

namespace NilBohr

variable {ι : Type*} [Fintype ι]

/-- Rescaling real time in coefficient coordinates. -/
def rescaleCoefficients (D : ℕ) (a : ι → Fin (D + 1) → ℝ) (T : ℝ) :
    ι → Fin (D + 1) → ℝ := fun i j => a i j * T ^ (j : ℕ)

omit [Fintype ι] in
theorem coefficientCurve_rescale (D : ℕ) (a : ι → Fin (D + 1) → ℝ) (T u : ℝ) :
    coefficientCurve D (rescaleCoefficients D a T) u = coefficientCurve D a (T * u) := by
  ext i
  simp only [coefficientCurve, rescaleCoefficients, mul_pow, mul_assoc]

omit [Fintype ι] in
theorem continuous_coefficientCurve_time (D : ℕ) (a : ι → Fin (D + 1) → ℝ) :
    Continuous (coefficientCurve D a) :=
  (continuous_coefficientCurve D).comp (continuous_const.prodMk continuous_id)

/-- A curve stopped at an escape radius at most `1/2`, starting in the
half-unit ball and staying within that radius, rescales into the concrete
normalized compact family. -/
theorem rescale_mem_normalizedPolynomialCurves (D : ℕ)
    (a : ι → Fin (D + 1) → ℝ) (ρ T : ℝ) (hT : 0 ≤ T) (hρ : ρ ≤ 1 / 2)
    (hstart : ‖coefficientCurve D a 0‖ ≤ 1 / 2)
    (hlevel : ‖coefficientCurve D a T - coefficientCurve D a 0‖ = ρ)
    (hbefore : ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖coefficientCurve D a t - coefficientCurve D a 0‖ ≤ ρ) :
    rescaleCoefficients D a T ∈ normalizedPolynomialCurves D ρ := by
  constructor
  · intro u hu
    rw [coefficientCurve_rescale]
    have hTu : T * u ∈ Set.Icc (0 : ℝ) T :=
      ⟨mul_nonneg hT hu.1, by nlinarith [hu.2]⟩
    calc
      ‖coefficientCurve D a (T * u)‖ ≤
          ‖coefficientCurve D a (T * u) - coefficientCurve D a 0‖ +
            ‖coefficientCurve D a 0‖ := norm_le_norm_sub_add _ _
      _ ≤ ρ + 1 / 2 := add_le_add (hbefore (T * u) hTu) hstart
      _ ≤ 1 := by linarith
  · simpa only [coefficientCurve_rescale, mul_one, mul_zero] using hlevel

/-- Existence of one uniform shell width and mesh threshold for the concrete
normalized coefficient family. `F` is required to be continuous and to
separate two points on every curve in that family. -/
theorem normalized_family_uniform_sampling (D : ℕ) (ρ : ℝ)
    (F : (ι → ℝ) → ℝ) (hF : Continuous F)
    (hvar : ∀ a ∈ normalizedPolynomialCurves (ι := ι) D ρ,
      ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
        F (coefficientCurve D a u) ≠ F (coefficientCurve D a v))
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ h > (0 : ℝ), ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ a ∈ normalizedPolynomialCurves (ι := ι) D ρ,
        ∀ T : ℝ, T₀ ≤ T → ∀ c : ℕ, c < r →
          ∃ j : ℕ, j ≤ Nat.floor T ∧
            Int.floor (F (coefficientCurve D a ((j : ℝ) / T)) / h) % (r : ℤ) = c := by
  let K := normalizedPolynomialCurves (ι := ι) D ρ
  let f := fun (a : ι → Fin (D + 1) → ℝ) (t : ℝ) => F (coefficientCurve D a t)
  have hK : IsCompact K := isCompact_normalizedPolynomialCurves D ρ
  have hparam : ∀ t ∈ Set.Icc (0 : ℝ) 1, Continuous (fun a => f a t) := by
    intro t ht
    exact hF.comp (continuous_coefficientCurve_at D t)
  obtain ⟨η, hη, hosc⟩ := compact_family_uniform_oscillation K hK f hparam hvar
  let h : ℝ := η / (20 * r)
  have hrR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hh : 0 < h := div_pos hη (by positivity)
  have hwidth : (20 : ℝ) * r * h = η := by
    dsimp [h]
    field_simp
  have hcont : Continuous (fun z : (ι → Fin (D + 1) → ℝ) × ℝ => f z.1 z.2) :=
    hF.comp (continuous_coefficientCurve D)
  have hosc' : ∀ a ∈ K, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      20 * r * h ≤ |f a u - f a v| := by
    simpa only [hwidth] using hosc
  obtain ⟨T₀, hT₀, hsamp⟩ :=
    compact_family_uniform_all_color_sampling K hK f hcont.continuousOn r hr h hh hosc'
  exact ⟨h, hh, T₀, hT₀, hsamp⟩

/-- The initial-flatness estimate applied simultaneously to every coordinate
of a polynomial curve. -/
theorem coefficientCurve_initial_flatness (D : ℕ) (T₀ ρ : ℝ) (hρ : 0 < ρ) :
    ∃ M : ℕ, D + 2 ≤ M ∧ ∀ a : ι → Fin (D + 1) → ℝ,
      (∀ n : ℕ, n < M → ‖coefficientCurve D a n‖ ≤ 1 / 2) →
      ∀ t ∈ Set.Icc (0 : ℝ) T₀,
        ‖coefficientCurve D a t - coefficientCurve D a 0‖ < ρ := by
  obtain ⟨M, hM, hflat⟩ := exists_samples_force_initial_flatness D T₀ ρ hρ
  refine ⟨M, hM, ?_⟩
  intro a ha t ht
  apply (pi_norm_lt_iff hρ).mpr
  intro i
  have hsamples : ∀ n : ℕ, n < M → |(coefficientPolynomial D (a i)).eval (n : ℝ)| ≤ 1 / 2 := by
    intro n hn
    have hcoord := (norm_le_pi_norm (coefficientCurve D a n) i).trans (ha n hn)
    simpa only [coefficientPolynomial_eval, coefficientCurve, Real.norm_eq_abs] using hcoord
  have hh := hflat (coefficientPolynomial D (a i))
    (coefficientPolynomial_natDegree_le D (a i)) hsamples t ht
  simpa only [Pi.sub_apply, coefficientCurve, Real.norm_eq_abs, coefficientPolynomial_eval] using hh

/-- The analytic confinement mechanism of Proposition 3.7, now on concrete
polynomial coefficient arrays. One omitted shell color prevents any real
excursion, provided the fixed number of initial samples are canonical-size.
Continuity and polynomial-curve nonconstancy of `F` are still explicit
mathematical hypotheses, not axioms. -/
theorem polynomial_curve_confinement_from_omitted_color
    (D : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2)
    (F : (ι → ℝ) → ℝ) (hF : Continuous F)
    (hvar : ∀ a ∈ normalizedPolynomialCurves (ι := ι) D ρ,
      ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
        F (coefficientCurve D a u) ≠ F (coefficientCurve D a v))
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ h > (0 : ℝ), ∃ M : ℕ, D + 2 ≤ M ∧
      ∀ a : ι → Fin (D + 1) → ℝ, ∀ J : ℝ,
        (∀ n : ℕ, n < M → ‖coefficientCurve D a n‖ ≤ 1 / 2) →
        ∀ c : ℕ, c < r →
          (∀ j : ℕ, j ≤ Nat.floor J →
            Int.floor (F (coefficientCurve D a j) / h) % (r : ℤ) ≠ c) →
          ∀ t ∈ Set.Icc (0 : ℝ) J, ‖coefficientCurve D a t‖ ≤ 1 / 2 + ρ := by
  obtain ⟨h, hh, T₀, hT₀, hsamp⟩ := normalized_family_uniform_sampling D ρ F hF hvar r hr
  obtain ⟨M, hM, hflat⟩ := coefficientCurve_initial_flatness (ι := ι) D T₀ ρ hρ
  refine ⟨h, hh, M, hM, ?_⟩
  intro a J hsamples c hc homit
  let displacement : ℝ → ℝ := fun t => ‖coefficientCurve D a t - coefficientCurve D a 0‖
  have hdiscont : Continuous displacement :=
    ((continuous_coefficientCurve_time D a).sub continuous_const).norm
  have hstart : ‖coefficientCurve D a 0‖ ≤ 1 / 2 := by
    simpa only [Nat.cast_zero] using hsamples 0 (by omega)
  have hzero : displacement 0 < ρ := by simpa [displacement] using hρ
  have hinitial : ∀ t ∈ Set.Icc (0 : ℝ) T₀, displacement t < ρ := hflat a hsamples
  have hsmall : ∀ t ∈ Set.Icc (0 : ℝ) J, displacement t < ρ := by
    apply no_real_excursion_of_omitted_color displacement hdiscont ρ J T₀ hzero hinitial
      (fun j => Int.floor (F (coefficientCurve D a j) / h) % (r : ℤ)) (c : ℤ) ?_ homit
    intro T hTJ hlarge hlevel hbefore
    have hT : 0 < T := lt_of_lt_of_le zero_lt_one (hT₀.trans hlarge.le)
    have hmem := rescale_mem_normalizedPolynomialCurves D a ρ T hT.le hρhalf hstart hlevel hbefore
    obtain ⟨j, hj, hcolor⟩ := hsamp (rescaleCoefficients D a T) hmem T hlarge.le c hc
    refine ⟨j, hj, ?_⟩
    simpa only [coefficientCurve_rescale, mul_div_cancel₀ _ hT.ne'] using hcolor
  intro t ht
  calc
    ‖coefficientCurve D a t‖ ≤ displacement t + ‖coefficientCurve D a 0‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ 1 / 2 + ρ := by linarith [hsmall t ht]

end NilBohr
end
end

/-! ## NilBohr.ActualSizeColoring -/

/-!
# The actual lattice-size shell coloring

This file instantiates the abstract analytic confinement mechanism with the
actual lattice-minimum size function, with no remaining continuity or
oscillation hypotheses. It also changes between polynomial matrices and
their finite coefficient arrays.
-/

section

noncomputable section

namespace NilBohr.ActualSizeColoring

open Polynomial Matrix WeightedMatrices PolynomialRounding
open MatrixPolynomialOscillation SizeFunction
open scoped BigOperators

variable {n : ℕ}

/-- The actual size function in strictly-upper coordinates. -/
def coordinateSize (x : OffDiagonal n → ℝ) : ℝ := size (coordinateMatrix x)

theorem continuous_coordinateSize : Continuous (coordinateSize (n := n)) :=
  continuous_size_comp coordinateMatrix continuous_coordinateMatrix unitUpper_coordinateMatrix

/-- Lemma 3.4 for every normalized polynomial curve. Finite lattice
candidates are obtained from compactness of the actual curve image. -/
theorem normalized_coordinateSize_varies (D : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (a : OffDiagonal n → Fin (D + 1) → ℝ)
    (ha : a ∈ normalizedPolynomialCurves D ρ) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      coordinateSize (coefficientCurve D a u) ≠ coordinateSize (coefficientCurve D a v) := by
  classical
  let curve : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t => coordinateMatrix (coefficientCurve D a t)
  let K := curve '' Set.Icc (0 : ℝ) 1
  have hcurve : Continuous curve :=
    continuous_coordinateMatrix.comp (continuous_coefficientCurve_time D a)
  have hK : IsCompact K := isCompact_Icc.image hcurve
  have hunit : ∀ A ∈ K, UnitUpper A := by
    rintro _ ⟨t, ht, rfl⟩
    exact unitUpper_coordinateMatrix _
  obtain ⟨S, hS⟩ := finite_selection_on_compact K hK hunit
  let T := S.image (fun C : Lattice n => C.val)
  apply normalized_finite_energy_selection_varies D ρ hρ a ha T ?_ coordinateSize ?_
  · intro C hC
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hC
    exact C.property.1
  · intro t ht
    obtain ⟨C, hC, heq⟩ := hS (curve t) (Set.mem_image_of_mem curve ht)
    refine ⟨C.val, Finset.mem_image.mpr ⟨C, hC, rfl⟩, ?_⟩
    exact heq

/-- The actual lattice-size shell coloring has uniform confinement for
degree-bounded polynomial curves. This theorem has no abstract hypotheses
on the size function: continuity and nonconstancy are proved above. -/
theorem actual_size_curve_confinement (D : ℕ) (ρ : ℝ)
    (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2) (r : ℕ) (hr : 1 ≤ r) :
    ∃ h > (0 : ℝ), ∃ M : ℕ, D + 2 ≤ M ∧
      ∀ a : OffDiagonal n → Fin (D + 1) → ℝ, ∀ J : ℝ,
        (∀ k : ℕ, k < M → ‖coefficientCurve D a k‖ ≤ 1 / 2) →
        ∀ c : ℕ, c < r →
          (∀ j : ℕ, j ≤ Nat.floor J →
            Int.floor (coordinateSize (coefficientCurve D a j) / h) % (r : ℤ) ≠ c) →
          ∀ t ∈ Set.Icc (0 : ℝ) J, ‖coefficientCurve D a t‖ ≤ 1 / 2 + ρ :=
  polynomial_curve_confinement_from_omitted_color D ρ hρ hρhalf coordinateSize
    continuous_coordinateSize (normalized_coordinateSize_varies D ρ hρ) r hr

/-- Read the strictly-upper coordinates of a matrix. -/
def matrixCoordinates {R : Type*} (A : Matrix (Fin n) (Fin n) R) : OffDiagonal n → R :=
  fun ij => A ij.val.1 ij.val.2

theorem coordinateMatrix_matrixCoordinates {R : Type*} [Zero R] [One R]
    (A : Matrix (Fin n) (Fin n) R) (hA : UnitUpper A) :
    coordinateMatrix (matrixCoordinates A) = A := by
  ext i j
  by_cases hij : i < j
  · simp [coordinateMatrix, matrixCoordinates, hij]
  · rcases lt_or_eq_of_le (le_of_not_gt hij) with hji | hji
    · simp [coordinateMatrix, hij, ne_of_gt hji, hA.1 i j hji]
    · subst j
      simp [coordinateMatrix, hA.2 i]

theorem coefficientPolynomial_of_coeff (D : ℕ) (p : ℝ[X]) (hp : p.natDegree ≤ D) :
    coefficientPolynomial D (fun j => p.coeff (j : ℕ)) = p := by
  classical
  ext j
  by_cases hj : j < D + 1
  · simp only [coefficientPolynomial, Polynomial.ofFn_coeff_eq_val_of_lt _ hj]
  · rw [coefficientPolynomial, Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

def matrixCoefficients (D : ℕ) (Q : Matrix (Fin n) (Fin n) ℝ[X]) :
    OffDiagonal n → Fin (D + 1) → ℝ := fun ij j => (Q ij.val.1 ij.val.2).coeff j

theorem coefficientCurve_matrixCoefficients (D : ℕ)
    (Q : Matrix (Fin n) (Fin n) ℝ[X])
    (hdeg : ∀ i j, i < j → (Q i j).natDegree ≤ D) (t : ℝ) :
    coefficientCurve D (matrixCoefficients D Q) t = matrixCoordinates (evalMat Q t) := by
  funext ij
  have hp := coefficientPolynomial_of_coeff D (Q ij.val.1 ij.val.2)
    (hdeg ij.val.1 ij.val.2 ij.property)
  have he := congrArg (fun p : ℝ[X] => p.eval t) hp
  simpa only [coefficientPolynomial_eval, coefficientCurve, matrixCoefficients,
    matrixCoordinates, evalMat] using he

theorem coordinateSize_matrixCoefficients (D : ℕ)
    (Q : Matrix (Fin n) (Fin n) ℝ[X]) (hQ : UnitUpper Q)
    (hdeg : ∀ i j, i < j → (Q i j).natDegree ≤ D) (t : ℝ) :
    coordinateSize (coefficientCurve D (matrixCoefficients D Q) t) = size (evalMat Q t) := by
  rw [coefficientCurve_matrixCoefficients D Q hdeg t, coordinateSize,
    coordinateMatrix_matrixCoordinates _ (unitUpper_evalMat Q hQ t)]

/-- Matrix version of the confinement step in Proposition 3.7. A fixed
initial block of half-unit representatives and one omitted shell color
force all strictly-upper entries into `[-3/4,3/4]` on the entire real interval. -/
theorem actual_size_polynomial_matrix_confinement (D : ℕ) (r : ℕ) (hr : 1 ≤ r) :
    ∃ h > (0 : ℝ), ∃ M : ℕ, D + 2 ≤ M ∧
      ∀ Q : Matrix (Fin n) (Fin n) ℝ[X], UnitUpper Q →
        (∀ i j, i < j → (Q i j).natDegree ≤ D) → ∀ J : ℝ,
        (∀ k : ℕ, k < M → ∀ i j, i < j → |evalMat Q k i j| ≤ 1 / 2) →
        ∀ c : ℕ, c < r →
          (∀ j : ℕ, j ≤ Nat.floor J →
            Int.floor (size (evalMat Q j) / h) % (r : ℤ) ≠ c) →
          ∀ t ∈ Set.Icc (0 : ℝ) J, ∀ i j, i < j → |evalMat Q t i j| ≤ 3 / 4 := by
  obtain ⟨h, hh, M, hM, hconf⟩ :=
    actual_size_curve_confinement (n := n) D (1 / 4) (by norm_num) (by norm_num) r hr
  refine ⟨h, hh, M, hM, ?_⟩
  intro Q hQ hdeg J hsamples c hc homit t ht i j hij
  have hsamples' : ∀ k : ℕ, k < M →
      ‖coefficientCurve D (matrixCoefficients D Q) k‖ ≤ 1 / 2 := by
    intro k hk
    rw [coefficientCurve_matrixCoefficients D Q hdeg]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).mpr
    intro ij
    exact hsamples k hk ij.val.1 ij.val.2 ij.property
  have homit' : ∀ j : ℕ, j ≤ Nat.floor J →
      Int.floor (coordinateSize (coefficientCurve D (matrixCoefficients D Q) j) / h) %
        (r : ℤ) ≠ c := by
    simpa only [coordinateSize_matrixCoefficients D Q hQ hdeg] using homit
  have hbound := hconf (matrixCoefficients D Q) J hsamples' c hc homit' t ht
  rw [coefficientCurve_matrixCoefficients D Q hdeg] at hbound
  have hcoord := (norm_le_pi_norm (matrixCoordinates (evalMat Q t))
    (⟨(i, j), hij⟩ : OffDiagonal n)).trans hbound
  norm_num [matrixCoordinates, Real.norm_eq_abs] at hcoord ⊢
  exact hcoord

/-- The same actual shell coloring simultaneously bounds every prescribed
positive leading degree by `O(J⁻ʷ)`. A degree smaller than `w` is allowed,
in which case the extracted coefficient is zero. -/
theorem actual_size_polynomial_matrix_coefficient_bound (D : ℕ) (r : ℕ) (hr : 1 ≤ r) :
    ∃ h > (0 : ℝ), ∃ M : ℕ, D + 2 ≤ M ∧
      ∀ Q : Matrix (Fin n) (Fin n) ℝ[X], UnitUpper Q →
        (∀ i j, i < j → (Q i j).natDegree ≤ D) → ∀ J : ℝ, 0 < J →
        (∀ k : ℕ, k < M → ∀ i j, i < j → |evalMat Q k i j| ≤ 1 / 2) →
        ∀ c : ℕ, c < r →
          (∀ j : ℕ, j ≤ Nat.floor J →
            Int.floor (size (evalMat Q j) / h) % (r : ℤ) ≠ c) →
          ∀ i j, i < j → ∀ w : ℕ, 0 < w → (Q i j).natDegree ≤ w →
            |(Q i j).coeff w| ≤
              ((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) * (3 / 4) / J ^ w := by
  obtain ⟨h, hh, M, hM, hconf⟩ := actual_size_polynomial_matrix_confinement (n := n) D r hr
  refine ⟨h, hh, M, hM, ?_⟩
  intro Q hQ hdeg J hJ hsamples c hc homit i j hij w hw hdegw
  apply abs_coeff_le_of_bounded_interval (Q i j) w hdegw hw J (3 / 4) hJ
  intro t ht
  exact hconf Q hQ hdeg J hsamples c hc homit t ht i j hij

end NilBohr.ActualSizeColoring
end
end

/-! ## NilBohr.BoundedStepRounding -/

/-!
# Bounded-step polynomial rounding

The auxiliary box coloring is applied to centered canonical representatives,
then the polynomial-rounding lemma lifts the finite integer corrections to
one integer-valued polynomial matrix. All bounds are chosen before the
coefficients of the original polynomial matrix.
-/

section

noncomputable section

namespace NilBohr.BoundedStepRounding

open Polynomial Matrix WeightedMatrices PolynomialRounding
open CanonicalRepresentative MatrixPolynomialOscillation ActualSizeColoring
open BoxProgression SizeFunction
open scoped BigOperators

variable {n : ℕ}

theorem unitUpper_affine (A : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : UnitUpper A) (b q : ℝ) : UnitUpper (affine A b q) := by
  refine ⟨upper_affine A hA.1 b q, ?_⟩
  intro i
  simp [affine, hA.2 i]

theorem evalMat_affine (A : Matrix (Fin n) (Fin n) ℝ[X]) (b q t : ℝ) :
    evalMat (affine A b q) t = evalMat A (b + q * t) := by
  ext i j
  simp only [evalMat, affine, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [add_comm]

/-- Uniform bounded-step extraction and polynomial rounding. The resulting
lift is initially canonical-size; the correction is integer-valued on all
integers, allowing lattice-size invariance on the entire later interval. -/
theorem bounded_step_polynomial_rounding (D M : ℕ) (hM : D + 2 ≤ M) :
    ∃ W : ℕ, 0 < W ∧
      ∀ a : Fin n → ℕ, Monotone a → (∀ i j, i < j → a j - a i ≤ D) →
      ∀ A : Matrix (Fin n) (Fin n) ℝ[X], UnitUpper A → DegreeBound a A →
        ∃ b q : ℕ, b < W ∧ 0 < q ∧ q < W ∧ b + (M - 1) * q < W ∧
          ∃ C Q : Matrix (Fin n) (Fin n) ℝ[X],
            UnitUpper C ∧ UnitUpper Q ∧ DegreeBound a C ∧ DegreeBound a Q ∧
            IntegerValued C ∧ affine A (b : ℝ) (q : ℝ) * C = Q ∧
            (∀ k : ℕ, k < M → ∀ i j, i < j → |evalMat Q k i j| ≤ 1 / 2) ∧
            (∀ z : ℤ, size (evalMat Q z) = size (evalMat A ((b : ℝ) + q * z))) ∧
            ∀ i j, IsIntegralReal (((a j - a i).factorial : ℝ) *
              (C i j).coeff (a j - a i)) := by
  classical
  let P : ℕ := 2 ^ (D + 2)
  have hP : 0 < P := by positivity
  obtain ⟨W, hW, hextract⟩ := finite_box_progression (OffDiagonal n) P M hP (by omega)
  refine ⟨W, hW, ?_⟩
  intro a ha hD A hA hdA
  have hrepresentatives : ∀ t : ℝ, ∃ C : Matrix (Fin n) (Fin n) ℝ,
      UnitUpper C ∧ IntegralMatrix C ∧
        InUnitBox (fun _ _ => -(1 / 2 : ℝ)) (evalMat A t * C) := by
    intro t
    exact correction_exists _ _ (unitUpper_evalMat A hA t)
  choose Γ hΓunit hΓint hΓbox using hrepresentatives
  let R : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => evalMat A t * Γ t
  have hR : ∀ t : ℝ, ∀ i j, i < j → |R t i j| ≤ 1 / 2 := by
    intro t i j hij
    have hb := hΓbox t i j hij
    change -(1 / 2 : ℝ) ≤ R t i j ∧ R t i j < -(1 / 2 : ℝ) + 1 at hb
    exact abs_le.mpr ⟨hb.1, by linarith [hb.2]⟩
  obtain ⟨b, q, hb, hq, hqW, hend, lo, hbox⟩ :=
    hextract (fun k => matrixCoordinates (R k))
      (fun k ij => hR k ij.val.1 ij.val.2 ij.property)
  let A' := affine A (b : ℝ) (q : ℝ)
  let Γ' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => Γ ((b : ℝ) + q * t)
  let R' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => R ((b : ℝ) + q * t)
  let lower : Matrix (Fin n) (Fin n) ℝ :=
    fun i j => if hij : i < j then lo ⟨(i, j), hij⟩ else 0
  have hprod : ∀ k < M, evalMat A' (k : ℝ) * Γ' (k : ℝ) = R' (k : ℝ) := by
    intro k hk
    dsimp [A', Γ', R', R]
    rw [evalMat_affine]
  have hsmall : ∀ i j, i < j →
      (2 : ℝ) ^ (a j - a i + 1) * (1 / (P : ℝ)) < 1 := by
    intro i j hij
    rw [mul_one_div, div_lt_one (by exact_mod_cast hP)]
    simp only [P, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_lt_pow_right₀ (by norm_num) (by have := hD i j hij; omega)
  have hbox' : ∀ i j, i < j → ∀ k < M,
      R' (k : ℝ) i j ∈ Set.Icc (lower i j) (lower i j + 1 / (P : ℝ)) := by
    intro i j hij k hk
    have hb := hbox k hk (⟨(i, j), hij⟩ : OffDiagonal n)
    simpa only [R', lower, dite_eq_left hij, matrixCoordinates,
      Nat.cast_add, Nat.cast_mul, mul_comm (q : ℝ) (k : ℝ)] using hb
  obtain ⟨C, Q, hC, hQ, hdC, hdQ, hiC, hCQ, hmC, hmQ, hfac⟩ :=
    polynomial_rounding a ha A' (unitUpper_affine A hA _ _)
      (degreeBound_affine a A hdA _ _) M Γ' R'
      (fun k hk => hΓunit _) (fun k hk => hΓint _) hprod lower (1 / (P : ℝ))
      (by intro i j hij; have := hD i j hij; omega) hbox' hsmall
  refine ⟨b, q, hb, hq, hqW, hend, C, Q, hC, hQ, hdC, hdQ, hiC, hCQ, ?_, ?_, hfac⟩
  · intro k hk i j hij
    rw [hmQ k hk]
    exact hR _ i j hij
  · intro z
    rw [← hCQ, evalMat_mul]
    let hlat : Lattice n := ⟨evalMat C z, unitUpper_evalMat C hC z, hiC z⟩
    rw [show evalMat C (z : ℝ) = hlat.val from rfl, size_mul_lattice]
    dsimp only [A']
    rw [evalMat_affine]

end NilBohr.BoundedStepRounding
end
end

/-! ## NilBohr.LeadingCoefficientControl -/

/-!
# Denominator clearing and leading-coefficient control

The algebraic and coefficient-estimate part of Proposition 3.7. The polynomial
rounding factorization and the real-interval bound are explicit hypotheses;
the shell-coloring and first-exit arguments producing them are not assumed
silently. Factorial divisibility gives an actual integral matrix, not merely
an integer-valued polynomial whose monomial coefficients might be rational.
-/

section

noncomputable section

namespace NilBohr.LeadingCoefficientControl

open Polynomial Matrix WeightedMatrices PolynomialRounding

variable {n : ℕ}

theorem upper_extract (a : Fin n → ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : Upper A) : Upper (extract a A) := by
  intro i j hji
  simp [extract, hA i j hji]

theorem upper_dilate (a : Fin n → ℕ) (u : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Upper A) : Upper (dilate a u A) := by
  intro i j hji
  simp [dilate, hA i j hji]

theorem unitUpper_extract (a : Fin n → ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : UnitUpper A) :
    UnitUpper (extract a A) := by
  refine ⟨upper_extract a A hA.1, ?_⟩
  intro i
  simp [extract, hA.2 i]

theorem unitUpper_dilate (a : Fin n → ℕ) (u : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : UnitUpper A) :
    UnitUpper (dilate a u A) := by
  refine ⟨upper_dilate a u A hA.1, ?_⟩
  intro i
  simp [dilate, hA.2 i]

theorem unitUpper_affine (A : Matrix (Fin n) (Fin n) ℝ[X])
    (hA : UnitUpper A) (b q : ℝ) : UnitUpper (affine A b q) := by
  refine ⟨upper_affine A hA.1 b q, ?_⟩
  intro i
  simp [affine, hA.2 i]

/-- Clearing denominators of an integer-valued polynomial's prescribed
top-degree coefficient. The degree-zero case is included. -/
theorem scaled_coeff_integral (p : Polynomial ℝ) (w D z : ℕ)
    (hdeg : p.natDegree ≤ w) (hwD : w ≤ D) (hz : D.factorial ∣ z)
    (hp : ∀ i ≤ w, IsIntegralReal (p.eval (i : ℝ))) :
    IsIntegralReal ((z : ℝ) ^ w * p.coeff w) := by
  have hc := factorial_mul_coeff_integral p w hdeg hp
  by_cases hw : w = 0
  · simpa [hw] using hc
  · have hfac : w.factorial ∣ z :=
      (Nat.factorial_dvd_factorial hwD).trans hz
    have hpower : w.factorial ∣ z ^ w :=
      hfac.trans (dvd_pow_self z hw)
    obtain ⟨u, hu⟩ := hpower
    have hreal : (z : ℝ) ^ w = (w.factorial : ℝ) * (u : ℝ) := by
      exact_mod_cast hu
    have hi := (IsIntegralReal.intCast (u : ℤ)).mul hc
    simp only [Int.cast_natCast] at hi
    convert hi using 1
    rw [hreal]
    ring

/-- The matrix `δ_z τ(C)` is integral once `D!` divides `z`. -/
theorem dilate_extract_integral (a : Fin n → ℕ)
    (C : Matrix (Fin n) (Fin n) ℝ[X]) (hdeg : DegreeBound a C)
    (hC : IntegerValued C) (D z : ℕ)
    (hweights : ∀ i j, a j - a i ≤ D) (hz : D.factorial ∣ z) :
    IntegralMatrix (dilate a (z : ℝ) (extract a C)) := by
  intro i j
  apply scaled_coeff_integral (C i j) (a j - a i) D z (hdeg i j) (hweights i j) hz
  intro k hk
  simpa only [evalMat, Int.cast_natCast] using hC (k : ℤ) i j

/-- Exact equation (3.30) followed by dilation: no noncommutative cross
term is discarded. The slope and the clearing factor combine to `z*q`. -/
theorem extracted_factorization (a : Fin n → ℕ) (ha : Monotone a)
    (p C Q : Matrix (Fin n) (Fin n) ℝ[X])
    (hp : Upper p) (hC : Upper C)
    (hdegp : DegreeBound a p) (hdegC : DegreeBound a C)
    (b q z : ℝ) (hq : q ≠ 0) (hfactor : affine p b q * C = Q) :
    dilate a (z * q) (extract a p) * dilate a z (extract a C) =
      dilate a z (extract a Q) := by
  have he := congrArg (extract a) hfactor
  rw [extract_mul a ha (affine p b q) C (upper_affine p hp b q) hC
    (degreeBound_affine a p hdegp b q) hdegC,
    extract_affine a p hdegp b q hq] at he
  have hd := congrArg (dilate a z) he
  rw [dilate_mul a ha z _ _
    (upper_dilate a q _ (upper_extract a p hp)) (upper_extract a C hC),
    dilate_dilate] at hd
  exact hd

/-- The explicit weight-dependent coordinate bound after coefficient
extraction and dilation. This is the estimate preceding (3.25). -/
theorem dilated_coeff_bound (a : Fin n → ℕ) (ha : StrictMono a)
    (Q : Matrix (Fin n) (Fin n) ℝ[X]) (hdegQ : DegreeBound a Q)
    (J B z : ℝ) (hJ : 0 < J) (hz : 0 ≤ z)
    (hbound : ∀ i j, i < j → ∀ t ∈ Set.Icc (0 : ℝ) J, |(Q i j).eval t| ≤ B)
    (i j : Fin n) (hij : i < j) :
    |dilate a z (extract a Q) i j| ≤
      ((2 : ℝ) ^ (a j - a i) * ((a j - a i : ℕ) : ℝ) ^ (a j - a i) /
        ((a j - a i).factorial : ℝ)) * B * (z / J) ^ (a j - a i) := by
  let w := a j - a i
  have hw : 0 < w := Nat.sub_pos_of_lt (ha hij)
  have hc := abs_coeff_le_of_bounded_interval (Q i j) w (hdegQ i j) hw
    J B hJ (hbound i j hij)
  change |z ^ w * (Q i j).coeff w| ≤ _
  rw [abs_mul, abs_of_nonneg (pow_nonneg hz w)]
  calc
    z ^ w * |(Q i j).coeff w| ≤ z ^ w *
        (((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) * B / J ^ w) :=
      mul_le_mul_of_nonneg_left hc (pow_nonneg hz w)
    _ = _ := by rw [div_pow]; ring

/-- The final algebraic portion of Proposition 3.7, conditional on precisely
the factorization and real-interval confinement obtained earlier in its proof. -/
theorem leading_coefficient_control (a : Fin n → ℕ) (ha : StrictMono a)
    (p C Q : Matrix (Fin n) (Fin n) ℝ[X])
    (hp : UnitUpper p) (hC : UnitUpper C)
    (hdegp : DegreeBound a p) (hdegC : DegreeBound a C) (hint : IntegerValued C)
    (D z : ℕ) (hweights : ∀ i j, a j - a i ≤ D) (hz : D.factorial ∣ z)
    (b q J B : ℝ) (hq : q ≠ 0) (hJ : 0 < J)
    (hfactor : affine p b q * C = Q)
    (hbound : ∀ i j, i < j → ∀ t ∈ Set.Icc (0 : ℝ) J, |(Q i j).eval t| ≤ B) :
    ∃ γ E : Matrix (Fin n) (Fin n) ℝ,
      UnitUpper γ ∧ IntegralMatrix γ ∧ UnitUpper E ∧
      dilate a ((z : ℝ) * q) (extract a p) * γ = E ∧
      ∀ i j, i < j → |E i j| ≤
        ((2 : ℝ) ^ (a j - a i) * ((a j - a i : ℕ) : ℝ) ^ (a j - a i) /
          ((a j - a i).factorial : ℝ)) * B * ((z : ℝ) / J) ^ (a j - a i) := by
  have hQ : UnitUpper Q := by
    rw [← hfactor]
    exact unitUpper_mul _ _ (unitUpper_affine p hp b q) hC
  have hdegQ : DegreeBound a Q := by
    rw [← hfactor]
    exact degreeBound_mul a ha.monotone _ _ (upper_affine p hp.1 b q) hC.1
      (degreeBound_affine a p hdegp b q) hdegC
  refine ⟨dilate a (z : ℝ) (extract a C), dilate a (z : ℝ) (extract a Q),
    unitUpper_dilate a _ _ (unitUpper_extract a C hC),
    dilate_extract_integral a C hdegC hint D z hweights hz,
    unitUpper_dilate a _ _ (unitUpper_extract a Q hQ), ?_, ?_⟩
  · exact extracted_factorization a ha.monotone p C Q hp.1 hC.1
      hdegp hdegC b q (z : ℝ) hq hfactor
  · exact dilated_coeff_bound a ha Q hdegQ J B (z : ℝ) hJ (Nat.cast_nonneg z) hbound

end NilBohr.LeadingCoefficientControl
end
end

/-! ## NilBohr.UniformMatrixApproximation -/

/-!
# Uniform matrix approximation from an omitted shell color

The uniform parameters are chosen before the weights and polynomial
coefficients. The first theorem assembles bounded-step rounding, actual
lattice-size invariance, and the full real-interval coefficient estimate.
-/

section

noncomputable section

namespace NilBohr.UniformMatrixApproximation

open Polynomial Matrix WeightedMatrices PolynomialRounding
open ActualSizeColoring BoundedStepRounding SizeFunction
open scoped BigOperators

variable {n : ℕ}

/-- Every integer sample in the fixed rescaled interval maps back into the
original `k`-term interval, uniformly over the bounded start and step. -/
theorem bounded_affine_sample_lt (W k b q j : ℕ) (hW : 0 < W)
    (hk : 2 * W + 1 ≤ k) (hb : b < W) (hq : q < W)
    (hj : j ≤ Nat.floor (((k : ℝ) - 1) / (2 * W))) : b + q * j < k := by
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hkR : 2 * (W : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have hbR : (b : ℝ) ≤ W := by exact_mod_cast hb.le
  have hqR : (q : ℝ) ≤ W := by exact_mod_cast hq.le
  have hJ : 0 ≤ ((k : ℝ) - 1) / (2 * W) :=
    div_nonneg (by linarith) (by positivity)
  have hjR : (j : ℝ) ≤ ((k : ℝ) - 1) / (2 * W) :=
    (show (j : ℝ) ≤ Nat.floor (((k : ℝ) - 1) / (2 * W)) by exact_mod_cast hj).trans
      (Nat.floor_le hJ)
  have hidentity : (W : ℝ) * (((k : ℝ) - 1) / (2 * W)) = ((k : ℝ) - 1) / 2 := by
    field_simp
  have hbound : (b : ℝ) + q * j ≤ (W : ℝ) + W * (((k : ℝ) - 1) / (2 * W)) :=
    add_le_add hbR (mul_le_mul hqR hjR (Nat.cast_nonneg j) hWR.le)
  rw [hidentity] at hbound
  have hfinal : (b : ℝ) + q * j < k := by linarith
  exact_mod_cast hfinal

/-- The uniform analytic and rounding conclusion underlying Proposition 3.7.
The shell width and bounded-step constant are independent of all polynomial
coefficients and of the weight pattern (apart from its common bound `D`).
No abstract size-function or compact-family hypotheses remain. -/
theorem uniform_rounded_coefficient_bound (D r : ℕ) (hr : 1 ≤ r) :
    ∃ h > (0 : ℝ), ∃ W : ℕ, 0 < W ∧
      ∀ a : Fin n → ℕ, StrictMono a → (∀ i j, i < j → a j - a i ≤ D) →
      ∀ A : Matrix (Fin n) (Fin n) ℝ[X], UnitUpper A → DegreeBound a A →
      ∀ k : ℕ, 2 * W + 1 ≤ k → ∀ c : ℕ, c < r →
      (∀ j : ℕ, j < k → Int.floor (size (evalMat A j) / h) % (r : ℤ) ≠ c) →
      ∃ b q : ℕ, b < W ∧ 0 < q ∧ q < W ∧
        ∃ C Q : Matrix (Fin n) (Fin n) ℝ[X],
          UnitUpper C ∧ UnitUpper Q ∧ DegreeBound a C ∧ DegreeBound a Q ∧
          IntegerValued C ∧ affine A (b : ℝ) (q : ℝ) * C = Q ∧
          ∀ i j, i < j →
            |extract a Q i j| ≤
              ((2 : ℝ) ^ (a j - a i) * ((a j - a i : ℕ) : ℝ) ^ (a j - a i) /
                  ((a j - a i).factorial : ℝ)) * (3 / 4) /
                (((k : ℝ) - 1) / (2 * W)) ^ (a j - a i) := by
  obtain ⟨h, hh, M, hM, hcoeff⟩ :=
    actual_size_polynomial_matrix_coefficient_bound (n := n) D r hr
  obtain ⟨W, hW, hround⟩ := bounded_step_polynomial_rounding (n := n) D M hM
  refine ⟨h, hh, W, hW, ?_⟩
  intro a ha hD A hA hdA k hk c hc homit
  obtain ⟨b, q, hb, hq, hqW, _, C, Q, hC, hQ, hdC, hdQ, hiC, hprod,
      hsamples, hsize, _⟩ := hround a ha.monotone hD A hA hdA
  refine ⟨b, q, hb, hq, hqW, C, Q, hC, hQ, hdC, hdQ, hiC, hprod, ?_⟩
  let J : ℝ := ((k : ℝ) - 1) / (2 * W)
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hkR : 2 * (W : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have hJ : 0 < J := by dsimp [J]; apply div_pos <;> linarith
  have hQdeg : ∀ i j, i < j → (Q i j).natDegree ≤ D := by
    intro i j hij
    exact (hdQ i j).trans (hD i j hij)
  have homitQ : ∀ j : ℕ, j ≤ Nat.floor J →
      Int.floor (size (evalMat Q j) / h) % (r : ℤ) ≠ c := by
    intro j hj
    have hindex := bounded_affine_sample_lt W k b q j hW hk hb hqW hj
    have heq : size (evalMat Q (j : ℝ)) = size (evalMat A ((b + q * j : ℕ) : ℝ)) := by
      simpa only [Int.cast_natCast, Nat.cast_add, Nat.cast_mul] using hsize (j : ℤ)
    rw [heq]
    exact homit (b + q * j) hindex
  intro i j hij
  exact hcoeff Q hQ hQdeg J hJ hsamples c hc homitQ i j hij (a j - a i)
    (Nat.sub_pos_of_lt (ha hij)) (hdQ i j)

/-- Conversion of the real-interval estimate into a `k⁻ʷ` estimate after
any nonnegative bounded dilation. The loss `4W` accounts for both the
bounded step and the `k-1` endpoint convention. -/
theorem dilated_decay_bound (W k z L w : ℕ) (hW : 0 < W)
    (hk : 2 * W + 1 ≤ k) (hz : z ≤ L) (x B : ℝ) (hB : 0 ≤ B)
    (hx : |x| ≤ B / (((k : ℝ) - 1) / (2 * W)) ^ w) :
    |(z : ℝ) ^ w * x| ≤ B * (4 * L * W) ^ w / (k : ℝ) ^ w := by
  have hWR : (0 : ℝ) < W := by exact_mod_cast hW
  have hkR : 2 * (W : ℝ) + 1 ≤ k := by exact_mod_cast hk
  have hk2 : (2 : ℝ) ≤ k := by
    have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW
    linarith
  have hkpos : (0 : ℝ) < k := by linarith
  let J : ℝ := ((k : ℝ) - 1) / (2 * W)
  have hJ : 0 < J := by dsimp [J]; apply div_pos <;> linarith
  have hidentity : (2 * (W : ℝ)) * J = (k : ℝ) - 1 := by
    dsimp [J]
    field_simp
  have hratio : (z : ℝ) / J ≤ (4 * L * W) / (k : ℝ) := by
    calc
      (z : ℝ) / J ≤ (L : ℝ) / J :=
        div_le_div_of_nonneg_right (by exact_mod_cast hz) hJ.le
      _ ≤ (4 * L * W) / (k : ℝ) := by
        apply (div_le_div_iff₀ hJ hkpos).mpr
        have htwice : (k : ℝ) ≤ 2 * ((k : ℝ) - 1) := by linarith
        have hmul := mul_le_mul_of_nonneg_left htwice (Nat.cast_nonneg (α := ℝ) L)
        have hscaled := congrArg (fun y : ℝ => (2 * L) * y) hidentity
        nlinarith
  rw [abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg z) w)]
  calc
    (z : ℝ) ^ w * |x| ≤ (z : ℝ) ^ w * (B / J ^ w) :=
      mul_le_mul_of_nonneg_left hx (pow_nonneg (Nat.cast_nonneg z) w)
    _ = B * ((z : ℝ) / J) ^ w := by
      conv_rhs => rw [div_pow]
      ring
    _ ≤ B * ((4 * L * W) / (k : ℝ)) ^ w :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg z) hJ.le) hratio w) hB
    _ = B * (4 * L * W) ^ w / (k : ℝ) ^ w := by rw [div_pow]; ring

/-- A common factor clears all factorial denominators for every positive
step below `W`. The quotient factor is also bounded by the common factor. -/
theorem common_clearing_factor (D W q : ℕ) (hq : 0 < q) (hqW : q < W) :
    ∃ z : ℕ, D.factorial ∣ z ∧ z * q = D.factorial * W.factorial ∧
      z ≤ D.factorial * W.factorial := by
  obtain ⟨t, ht⟩ := Nat.dvd_factorial hq hqW.le
  let z := D.factorial * t
  have hz : z * q = D.factorial * W.factorial := by
    rw [ht]
    dsimp [z]
    ring
  refine ⟨z, dvd_mul_right _ _, hz, ?_⟩
  calc
    z = z * 1 := by simp
    _ ≤ z * q := Nat.mul_le_mul_left z (by omega)
    _ = D.factorial * W.factorial := hz

/-- Proposition 3.7's uniform matrix coefficient conclusion, with one
natural dilation factor and one shell width chosen before the weight
pattern, polynomial coefficients, and interval length. The correction is
an actual integral unitriangular matrix. -/
theorem uniform_matrix_approximation (D r : ℕ) (hr : 1 ≤ r) :
    ∃ L : ℕ, 0 < L ∧ ∃ h > (0 : ℝ), ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∃ B : ℕ → ℝ, (∀ w, 0 < B w) ∧
      ∀ a : Fin n → ℕ, StrictMono a → (∀ i j, i < j → a j - a i ≤ D) →
      ∀ A : Matrix (Fin n) (Fin n) ℝ[X], UnitUpper A → DegreeBound a A →
      ∀ k : ℕ, k₀ ≤ k → ∀ c : ℕ, c < r →
      (∀ j : ℕ, j < k → Int.floor (size (evalMat A j) / h) % (r : ℤ) ≠ c) →
      ∃ γ E : Matrix (Fin n) (Fin n) ℝ,
        UnitUpper γ ∧ IntegralMatrix γ ∧ UnitUpper E ∧
        dilate a (L : ℝ) (extract a A) * γ = E ∧
        ∀ i j, i < j → |E i j| ≤ B (a j - a i) / (k : ℝ) ^ (a j - a i) := by
  obtain ⟨h, hh, W, hW, huniform⟩ := uniform_rounded_coefficient_bound (n := n) D r hr
  let L := D.factorial * W.factorial
  let B : ℕ → ℝ := fun w =>
    (((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) * (3 / 4)) *
      (4 * L * W) ^ w + 1
  refine ⟨L, by dsimp [L]; positivity, h, hh, 2 * W + 1, by omega, B, ?_, ?_⟩
  · intro w
    dsimp [B]
    positivity
  intro a ha hD A hA hdA k hk c hc homit
  obtain ⟨b, q, hb, hq, hqW, C, Q, hC, hQ, hdC, hdQ, hiC, hprod, hcoeff⟩ :=
    huniform a ha hD A hA hdA k hk c hc homit
  obtain ⟨z, hzdiv, hzq, hzle⟩ := common_clearing_factor D W q hq hqW
  have hzqR : (z : ℝ) * (q : ℝ) = (L : ℝ) := by exact_mod_cast hzq
  have hDall : ∀ i j, a j - a i ≤ D := by
    intro i j
    by_cases hij : i < j
    · exact hD i j hij
    · have hji := ha.monotone (le_of_not_gt hij)
      omega
  let γ := dilate a (z : ℝ) (extract a C)
  let E := dilate a (z : ℝ) (extract a Q)
  refine ⟨γ, E,
    LeadingCoefficientControl.unitUpper_dilate a _ _
      (LeadingCoefficientControl.unitUpper_extract a C hC),
    LeadingCoefficientControl.dilate_extract_integral a C hdC hiC D z hDall hzdiv,
    LeadingCoefficientControl.unitUpper_dilate a _ _
      (LeadingCoefficientControl.unitUpper_extract a Q hQ), ?_, ?_⟩
  · have heq := LeadingCoefficientControl.extracted_factorization a ha.monotone
      A C Q hA.1 hC.1 hdA hdC (b : ℝ) (q : ℝ) (z : ℝ)
      (by exact_mod_cast (Nat.ne_of_gt hq)) hprod
    simpa only [hzqR] using heq
  · intro i j hij
    let w := a j - a i
    let B₀ : ℝ := ((2 : ℝ) ^ w * (w : ℝ) ^ w / (w.factorial : ℝ)) * (3 / 4)
    have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
    have hdecay := dilated_decay_bound W k z L w hW hk hzle (extract a Q i j)
      B₀ hB₀ (hcoeff i j hij)
    change |(z : ℝ) ^ w * extract a Q i j| ≤ B w / (k : ℝ) ^ w
    calc
      |(z : ℝ) ^ w * extract a Q i j| ≤ B₀ * (4 * L * W) ^ w / (k : ℝ) ^ w := hdecay
      _ ≤ B w / (k : ℝ) ^ w := by
        apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg k) w)
        dsimp [B, B₀]
        linarith

/-- A single positive constant can replace the weight-dependent constants
because all positive weights are bounded by the fixed parameter `D`. -/
theorem uniform_matrix_approximation_common_constant (D r : ℕ) (hr : 1 ≤ r) :
    ∃ L : ℕ, 0 < L ∧ ∃ h > (0 : ℝ), ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∃ B : ℝ, 0 < B ∧
      ∀ a : Fin n → ℕ, StrictMono a → (∀ i j, i < j → a j - a i ≤ D) →
      ∀ A : Matrix (Fin n) (Fin n) ℝ[X], UnitUpper A → DegreeBound a A →
      ∀ k : ℕ, k₀ ≤ k → ∀ c : ℕ, c < r →
      (∀ j : ℕ, j < k → Int.floor (size (evalMat A j) / h) % (r : ℤ) ≠ c) →
      ∃ γ E : Matrix (Fin n) (Fin n) ℝ,
        UnitUpper γ ∧ IntegralMatrix γ ∧ UnitUpper E ∧
        dilate a (L : ℝ) (extract a A) * γ = E ∧
        ∀ i j, i < j → |E i j| ≤ B / (k : ℝ) ^ (a j - a i) := by
  obtain ⟨L, hL, h, hh, k₀, hk₀, B, hB, happrox⟩ :=
    uniform_matrix_approximation (n := n) D r hr
  let B' := 1 + ∑ w ∈ Finset.range (D + 1), B w
  have hsum : 0 ≤ ∑ w ∈ Finset.range (D + 1), B w :=
    Finset.sum_nonneg (fun w hw => (hB w).le)
  refine ⟨L, hL, h, hh, k₀, hk₀, B', by dsimp [B']; linarith, ?_⟩
  intro a ha hD A hA hdA k hk c hc homit
  obtain ⟨γ, E, hγ, hiγ, hE, heq, hbound⟩ := happrox a ha hD A hA hdA k hk c hc homit
  refine ⟨γ, E, hγ, hiγ, hE, heq, ?_⟩
  intro i j hij
  apply (hbound i j hij).trans
  apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg k) _)
  have hmem : a j - a i ∈ Finset.range (D + 1) := Finset.mem_range.mpr (by have := hD i j hij; omega)
  have hle : B (a j - a i) ≤ ∑ w ∈ Finset.range (D + 1), B w :=
    Finset.single_le_sum (fun w hw => (hB w).le) hmem
  dsimp [B']
  linarith

end NilBohr.UniformMatrixApproximation
end
end

/-! ## NilBohr.MatrixOrbitColoring -/

/-!
# A finite coloring for matrix polynomial orbits

Predilation removes the fixed denominator-clearing factor from Proposition
3.7. The resulting finite coloring controls the weighted leading matrix at
the common difference of every omitted-color arithmetic progression.
-/

section

noncomputable section

namespace NilBohr.MatrixOrbitColoring

open Polynomial Matrix WeightedMatrices PolynomialRounding
open SizeFunction BoundedStepRounding UniformMatrixApproximation

variable {n : ℕ}

/-- The shell residue is an actual element of the finite color set. -/
def shellColor (r : ℕ) (hr : 0 < r) (h : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : Fin r :=
  ⟨(Int.floor (size A / h) % (r : ℤ)).toNat,
    (Int.toNat_lt_of_ne_zero hr.ne').mpr
      (Int.emod_lt_of_pos _ (by exact_mod_cast hr))⟩

theorem shellColor_cast_val (r : ℕ) (hr : 0 < r) (h : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ((shellColor r hr h A).val : ℤ) = Int.floor (size A / h) % (r : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hr.ne'))

theorem shellColor_ne_iff (r : ℕ) (hr : 0 < r) (h : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin r) :
    shellColor r hr h A ≠ c ↔ Int.floor (size A / h) % (r : ℤ) ≠ (c.val : ℤ) := by
  constructor
  · intro hne heq
    apply hne
    apply Fin.ext
    have hh := (shellColor_cast_val r hr h A).trans heq
    exact_mod_cast hh
  · intro hne heq
    apply hne
    rw [← shellColor_cast_val r hr h A, heq]

/-- The shell coloring is unchanged by any right integral unitriangular
correction, which is exactly the well-definedness needed on right cosets. -/
theorem shellColor_mul_lattice (r : ℕ) (hr : 0 < r) (h : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Lattice n) :
    shellColor r hr h (A * C.val) = shellColor r hr h A := by
  apply Fin.ext
  simp only [shellColor, size_mul_lattice]

/-- Weighted dilation of a polynomial matrix, with the scalar represented
as a constant polynomial in every entry. -/
def dilatePolynomial (a : Fin n → ℕ) (u : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) : Matrix (Fin n) (Fin n) ℝ[X] :=
  fun i j => Polynomial.C (u ^ (a j - a i)) * A i j

theorem unitUpper_dilatePolynomial (a : Fin n → ℕ) (u : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : UnitUpper A) :
    UnitUpper (dilatePolynomial a u A) := by
  constructor
  · intro i j hji
    simp [dilatePolynomial, hA.1 i j hji]
  · intro i
    simp [dilatePolynomial, hA.2 i]

theorem degreeBound_dilatePolynomial (a : Fin n → ℕ) (u : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : DegreeBound a A) :
    DegreeBound a (dilatePolynomial a u A) := by
  intro i j
  calc
    (Polynomial.C (u ^ (a j - a i)) * A i j).natDegree ≤
        (Polynomial.C (u ^ (a j - a i))).natDegree + (A i j).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ a j - a i := by simpa only [Polynomial.natDegree_C, zero_add] using hA i j

theorem extract_dilatePolynomial (a : Fin n → ℕ) (u : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) :
    extract a (dilatePolynomial a u A) = dilate a u (extract a A) := by
  ext i j
  simp only [extract, dilatePolynomial, dilate, Polynomial.coeff_C_mul]

theorem evalMat_dilatePolynomial (a : Fin n → ℕ) (u : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (t : ℝ) :
    evalMat (dilatePolynomial a u A) t = dilate a u (evalMat A t) := by
  ext i j
  simp [evalMat, dilatePolynomial, dilate]

/-- Arithmetic-progression form of the uniform matrix coloring theorem.
The final leading matrix is dilated only by the common difference `d`;
the fixed denominator-clearing factor has been absorbed into the coloring.
All constants precede the weights and polynomial coefficients. -/
theorem matrix_polynomial_orbit_coloring (D r : ℕ) (hr : 1 ≤ r) :
    ∃ B > (0 : ℝ), ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ a : Fin n → ℕ, StrictMono a → (∀ i j, i < j → a j - a i ≤ D) →
      ∀ A : Matrix (Fin n) (Fin n) ℝ[X], UnitUpper A → DegreeBound a A →
      ∃ coloring : ℕ → Fin r,
      ∀ α d k : ℕ, 0 < d → k₀ ≤ k → OmitsColor coloring α d k →
      ∃ γ E : Matrix (Fin n) (Fin n) ℝ,
        UnitUpper γ ∧ IntegralMatrix γ ∧ UnitUpper E ∧
        dilate a (d : ℝ) (extract a A) * γ = E ∧
        ∀ i j, i < j → |E i j| ≤ B / (k : ℝ) ^ (a j - a i) := by
  obtain ⟨L, hL, h, hh, k₀, hk₀, B, hB, happrox⟩ :=
    uniform_matrix_approximation_common_constant (n := n) D r hr
  refine ⟨B, hB, k₀, hk₀, ?_⟩
  intro a ha hD A hA hdA
  have hrpos : 0 < r := by omega
  let A' := dilatePolynomial a (L : ℝ)⁻¹ A
  have hA' : UnitUpper A' := unitUpper_dilatePolynomial a _ A hA
  have hdA' : DegreeBound a A' := degreeBound_dilatePolynomial a _ A hdA
  let coloring : ℕ → Fin r := fun t => shellColor r hrpos h (evalMat A' (t : ℝ))
  refine ⟨coloring, ?_⟩
  intro α d k hd hk homit
  obtain ⟨c, hc⟩ := homit
  let P := affine A' (α : ℝ) (d : ℝ)
  have hP : UnitUpper P := unitUpper_affine A' hA' _ _
  have hdP : DegreeBound a P := degreeBound_affine a A' hdA' _ _
  have hresidue : ∀ j : ℕ, j < k →
      Int.floor (size (evalMat P j) / h) % (r : ℤ) ≠ (c.val : ℤ) := by
    intro j hj
    have hne := (shellColor_ne_iff r hrpos h (evalMat A' ((α + j * d : ℕ) : ℝ)) c).mp (hc j hj)
    simpa only [P, evalMat_affine, Nat.cast_add, Nat.cast_mul,
      mul_comm (d : ℝ) (j : ℝ)] using hne
  obtain ⟨γ, E, hγ, hiγ, hE, heq, hbound⟩ :=
    happrox a ha hD P hP hdP k hk c.val c.isLt hresidue
  refine ⟨γ, E, hγ, hiγ, hE, ?_, hbound⟩
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hLR : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hscale : (L : ℝ) * (d : ℝ) * (L : ℝ)⁻¹ = d := by field_simp
  have hextract : dilate a (L : ℝ) (extract a P) = dilate a (d : ℝ) (extract a A) := by
    dsimp only [P]
    rw [extract_affine a A' hdA' _ _ hdR]
    dsimp only [A']
    rw [extract_dilatePolynomial, dilate_dilate, dilate_dilate, hscale]
  rwa [hextract] at heq

end NilBohr.MatrixOrbitColoring
end
end

/-! ## NilBohr.LastColumn -/

/-!
# The scalar induction in last-column decoding (Lemma 3.8)

The terminal virtual integer correction is -1, so that the last recurrence
`e = z - x * (-1)` is exactly `e = x + z`.  This formulation isolates the
downward induction from the separate matrix-entry multiplication identity.
-/

section

noncomputable section

namespace NilBohr.LastColumn

/-- Nested nearest-integer multiplication, with a virtual terminal value 1. -/
def nested : List ℝ → ℝ
  | [] => 1
  | x :: xs => x * (round (nested xs) : ℝ)

@[simp] theorem nested_nil : nested [] = 1 := rfl

@[simp] theorem nested_singleton (x : ℝ) : nested [x] = x := by
  simp [nested]

/-- A centered residual identifies the integer correction uniquely. -/
theorem correction_unique (x e : ℝ) (z : ℤ)
    (he : e = x + (z : ℝ))
    (hlower : -(1 / 2 : ℝ) ≤ e) (hupper : e < 1 / 2) :
    z = -round x := by
  have hr : round x = -z := by
    apply round_eq_iff.mpr
    constructor <;> push_cast <;> linarith
  omega

/-- The recursively specified integer correction and centered last-column errors. -/
def Decodes : List ℝ → List ℤ → List ℝ → Prop
  | [], [], [] => True
  | x :: xs, z :: zs, e :: es =>
      Decodes xs zs es ∧
      e = (z : ℝ) - x * ((zs.headD (-1) : ℤ) : ℝ) ∧
      -(1 / 2 : ℝ) ≤ e ∧ e < 1 / 2
  | _, _, _ => False

/-- The scalar downward induction underlying the integer part of Lemma 3.8. -/
theorem decoding_integer (xs : List ℝ) (zs : List ℤ) (es : List ℝ)
    (h : Decodes xs zs es) : zs.headD (-1) = -round (nested xs) := by
  induction xs generalizing zs es with
  | nil =>
      cases zs <;> cases es <;> simp_all [Decodes, nested]
  | cons x xs ih =>
      cases zs with
      | nil => simp [Decodes] at h
      | cons z zs =>
          cases es with
          | nil => simp [Decodes] at h
          | cons e es =>
              rcases h with ⟨htail, he, hlo, hhi⟩
              have htailInt := ih zs es htail
              have he' : e = nested (x :: xs) + (z : ℝ) := by
                rw [he, htailInt]
                simp only [nested, Int.cast_neg]
                ring
              simpa using correction_unique (nested (x :: xs)) e z he' hlo hhi

/-- Last-column decoding, in recurrence form: the residual is the centered
fractional part of the nested expression. -/
theorem decoding_residual (x : ℝ) (xs : List ℝ) (z : ℤ) (zs : List ℤ)
    (e : ℝ) (es : List ℝ) (h : Decodes (x :: xs) (z :: zs) (e :: es)) :
    nested (x :: xs) + (z : ℝ) = e ∧
      |nested (x :: xs) - (round (nested (x :: xs)) : ℝ)| = |e| := by
  rcases h with ⟨htail, he, hlo, hhi⟩
  have htailInt := decoding_integer xs zs es htail
  have he' : e = nested (x :: xs) + (z : ℝ) := by
    rw [he, htailInt]
    simp only [nested, Int.cast_neg]
    ring
  have hz := correction_unique (nested (x :: xs)) e z he' hlo hhi
  constructor
  · exact he'.symm
  · rw [he', hz]
    simp [sub_eq_add_neg]

end NilBohr.LastColumn
end
end

/-! ## NilBohr.MatrixDecoding -/

/-!
# Matrix form of last-column decoding (Lemma 3.8)

The band matrix has first superdiagonal `-x₁,...,-x_(n-1),+x_n`.
The proof reduces its exact matrix-product formula to the already checked
scalar downward induction. Only the last diagonal entry of the integer
matrix is needed; therefore the result applies in particular to every
upper-unitriangular integer correction.
-/

section

noncomputable section

namespace NilBohr.MatrixDecoding

open Matrix
open scoped BigOperators

/-- The signed first-superdiagonal coefficient in the paper's band matrix. -/
def edge {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i.succ = Fin.last n then x i else -x i

/-- The band matrix in (3.32), with identity diagonal. -/
def band {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => Fin.lastCases (if j = Fin.last n then 1 else 0)
    (fun k => (if j = k.castSucc then 1 else 0) +
      (if j = k.succ then edge x k else 0)) i

/-- Entrywise inclusion of integer matrices into real matrices. -/
def realMatrix {n : ℕ} (γ : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (γ i j : ℝ)

theorem band_mul_last_entry {n : ℕ} (x : Fin n → ℝ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin n) :
    (band x * A) i.castSucc (Fin.last n) =
      A i.castSucc (Fin.last n) + edge x i * A i.succ (Fin.last n) := by
  classical
  simp [Matrix.mul_apply, band, add_mul, Finset.sum_add_distrib]

private theorem headD_ofFn_with_terminal {n : ℕ} (z : Fin (n + 1) → ℤ)
    (hz : z (Fin.last n) = -1) :
    (List.ofFn fun i : Fin n => z i.castSucc).headD (-1) = z 0 := by
  cases n with
  | zero => simpa using hz.symm
  | succ n => simp [List.ofFn_succ]

/-- Convert finite indexed recurrences to the list form of `Decodes`. -/
theorem decodes_of_indexed_recurrence {n : ℕ} (x e : Fin n → ℝ)
    (z : Fin (n + 1) → ℤ) (hz : z (Fin.last n) = -1)
    (hrec : ∀ i : Fin n,
      e i = (z i.castSucc : ℝ) - x i * (z i.succ : ℝ))
    (hcenter : ∀ i : Fin n, -(1 / 2 : ℝ) ≤ e i ∧ e i < 1 / 2) :
    LastColumn.Decodes (List.ofFn x)
      (List.ofFn fun i : Fin n => z i.castSucc) (List.ofFn e) := by
  induction n with
  | zero => simp [LastColumn.Decodes]
  | succ n ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
      change LastColumn.Decodes (List.ofFn fun i : Fin n => x i.succ)
        (List.ofFn fun i : Fin n => z i.succ.castSucc)
        (List.ofFn fun i : Fin n => e i.succ) ∧ _
      have hztail : (fun i : Fin (n + 1) => z i.succ) (Fin.last n) = -1 := by
        simpa using hz
      refine ⟨?_, ?_, (hcenter 0).1, (hcenter 0).2⟩
      · apply ih (fun i => x i.succ) (fun i => e i.succ)
          (fun i => z i.succ) hztail
        · intro i
          simpa using hrec i.succ
        · intro i
          exact hcenter i.succ
      · have hhead := headD_ofFn_with_terminal (fun i : Fin (n + 1) => z i.succ) hztail
        simp only [Fin.castSucc_succ]
        rw [hhead]
        exact hrec 0

/-- The exact matrix hypotheses imply the scalar decoding recurrence. -/
theorem decodes_of_band_product {n : ℕ} (x : Fin n → ℝ)
    (γ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)
    (E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hdiag : γ (Fin.last n) (Fin.last n) = 1)
    (hprod : band x * realMatrix γ = E)
    (hcenter : ∀ i : Fin n,
      -(1 / 2 : ℝ) ≤ E i.castSucc (Fin.last n) ∧
        E i.castSucc (Fin.last n) < 1 / 2) :
    LastColumn.Decodes (List.ofFn x)
      (List.ofFn fun i : Fin n => γ i.castSucc (Fin.last n))
      (List.ofFn fun i : Fin n => E i.castSucc (Fin.last n)) := by
  classical
  let z : Fin (n + 1) → ℤ := fun j =>
    if j = Fin.last n then -1 else γ j (Fin.last n)
  have hz : z (Fin.last n) = -1 := by simp [z]
  have hzcast : ∀ i : Fin n, z i.castSucc = γ i.castSucc (Fin.last n) := by
    intro i
    simp [z]
  have hrec : ∀ i : Fin n, E i.castSucc (Fin.last n) =
      (z i.castSucc : ℝ) - x i * (z i.succ : ℝ) := by
    intro i
    have he := band_mul_last_entry x (realMatrix γ) i
    rw [hprod] at he
    simp only [realMatrix] at he
    rw [hzcast]
    by_cases hi : i.succ = Fin.last n
    · simp [edge, hi, hdiag] at he
      simp [z, hi]
      linarith
    · simp [edge, hi] at he
      simp [z, hi]
      linarith
  have h := decodes_of_indexed_recurrence x
    (fun i => E i.castSucc (Fin.last n)) z hz hrec hcenter
  simpa only [hzcast] using h

/-- Lemma 3.8 for a genuine matrix product, rather than a postulated scalar
recurrence. `γ` may be any integer matrix with last diagonal entry one. -/
theorem matrix_last_column_decoding {n : ℕ} (x : Fin (n + 1) → ℝ)
    (γ : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ)
    (E : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ)
    (hdiag : γ (Fin.last (n + 1)) (Fin.last (n + 1)) = 1)
    (hprod : band x * realMatrix γ = E)
    (hcenter : ∀ i : Fin (n + 1),
      -(1 / 2 : ℝ) ≤ E i.castSucc (Fin.last (n + 1)) ∧
        E i.castSucc (Fin.last (n + 1)) < 1 / 2) :
    LastColumn.nested (List.ofFn x) + (γ 0 (Fin.last (n + 1)) : ℝ) =
        E 0 (Fin.last (n + 1)) ∧
      integerDistance (LastColumn.nested (List.ofFn x)) =
        |E 0 (Fin.last (n + 1))| := by
  have h := decodes_of_band_product x γ E hdiag hprod hcenter
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ] at h
  have hdecode := LastColumn.decoding_residual _ _ _ _ _ _ h
  simpa only [← List.ofFn_succ, Fin.castSucc_zero, integerDistance] using hdecode

end NilBohr.MatrixDecoding

namespace NilBohr.SpecialGP

/-- One less than the depth, so the coefficient vector always has nonzero length. -/
def extraDepth : SpecialGP → ℕ
  | atom _ _ _ => 0
  | nest _ _ _ tail => tail.extraDepth + 1

/-- Evaluate each unrounded monomial entering the nested expression. -/
def monomialVector : (P : SpecialGP) → ℝ → Fin (P.extraDepth + 1) → ℝ
  | atom a w _, t => fun _ => a * t ^ w
  | nest a w _ tail, t => Fin.cons (a * t ^ w) (tail.monomialVector t)

theorem nested_monomialVector (P : SpecialGP) (t : ℝ) :
    LastColumn.nested (List.ofFn (P.monomialVector t)) = P.eval t := by
  induction P with
  | atom a w hw => simp [monomialVector, extraDepth, List.ofFn_succ, eval]
  | nest a w hw tail ih =>
      change LastColumn.nested
        (List.ofFn (Fin.cons (a * t ^ w) (tail.monomialVector t))) =
          a * t ^ w * (round (tail.eval t) : ℝ)
      rw [List.ofFn_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, LastColumn.nested, ih]

/-- The last-column decoder recovers the actual special generalized polynomial
evaluation, using the expression's prescribed rounding convention. -/
theorem matrix_decoding (P : SpecialGP) (t : ℝ)
    (γ : Matrix (Fin (P.extraDepth + 2)) (Fin (P.extraDepth + 2)) ℤ)
    (E : Matrix (Fin (P.extraDepth + 2)) (Fin (P.extraDepth + 2)) ℝ)
    (hdiag : γ (Fin.last (P.extraDepth + 1)) (Fin.last (P.extraDepth + 1)) = 1)
    (hprod : MatrixDecoding.band (P.monomialVector t) *
      MatrixDecoding.realMatrix γ = E)
    (hcenter : ∀ i : Fin (P.extraDepth + 1),
      -(1 / 2 : ℝ) ≤ E i.castSucc (Fin.last (P.extraDepth + 1)) ∧
        E i.castSucc (Fin.last (P.extraDepth + 1)) < 1 / 2) :
    P.eval t + (γ 0 (Fin.last (P.extraDepth + 1)) : ℝ) =
        E 0 (Fin.last (P.extraDepth + 1)) ∧
      integerDistance (P.eval t) = |E 0 (Fin.last (P.extraDepth + 1))| := by
  have h := MatrixDecoding.matrix_last_column_decoding
    (P.monomialVector t) γ E hdiag hprod hcenter
  simpa only [nested_monomialVector] using h

end NilBohr.SpecialGP
end
end

/-! ## NilBohr.SpecialGPEncoding -/

/-!
# Signed polynomial-matrix encoding of special generalized polynomials

The positive exponent vector supplies cumulative weights. The signed band
polynomial matrix then encodes the nested nearest-integer expression, with
top-right weight equal to its syntactic degree.
-/

section

noncomputable section

namespace NilBohr.SpecialGP

open Polynomial Matrix WeightedMatrices PolynomialRounding MatrixDecoding
open scoped BigOperators

def exponentVector : (P : SpecialGP) → Fin (P.extraDepth + 1) → ℕ
  | atom _ w _ => fun _ => w
  | nest _ w _ tail => Fin.cons w tail.exponentVector

def coefficientVector : (P : SpecialGP) → Fin (P.extraDepth + 1) → ℝ
  | atom a _ _ => fun _ => a
  | nest a _ _ tail => Fin.cons a tail.coefficientVector

theorem exponentVector_pos (P : SpecialGP) : ∀ i, 0 < P.exponentVector i := by
  induction P with
  | atom a w hw => intro i; exact hw
  | nest a w hw tail ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hw
    · exact ih j

theorem sum_exponentVector (P : SpecialGP) :
    ∑ i, P.exponentVector i = P.degree := by
  induction P with
  | atom a w hw =>
    change (∑ _i : Fin 1, w) = w
    simp
  | nest a w hw tail ih =>
    change (∑ i : Fin (tail.extraDepth + 2), Fin.cons w tail.exponentVector i) =
      w + tail.degree
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ih]

theorem depth_le_degree (P : SpecialGP) : P.extraDepth + 1 ≤ P.degree := by
  induction P with
  | atom a w hw => simp only [extraDepth, degree]; omega
  | nest a w hw tail ih => simp only [extraDepth, degree]; omega

theorem monomialVector_eq (P : SpecialGP) (t : ℝ) :
    P.monomialVector t = fun i => P.coefficientVector i * t ^ P.exponentVector i := by
  induction P with
  | atom a w hw => rfl
  | nest a w hw tail ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact congrFun ih j

end NilBohr.SpecialGP

namespace NilBohr.SpecialGPEncoding

/-- There are only finitely many possible dimensions and cumulative weight
vectors for expressions of degree at most `D`. Coefficients do not enter this
type, so taking a maximum over it preserves coefficient-uniform constants. -/
abbrev EncodingPattern (D : ℕ) :=
  Σ d : Fin (D + 1), Fin (d.val + 2) → Fin (D + 1)

instance (D : ℕ) : Finite (EncodingPattern D) := inferInstance

end NilBohr.SpecialGPEncoding

namespace NilBohr.SpecialGPEncoding

open Polynomial Matrix WeightedMatrices PolynomialRounding MatrixDecoding
open scoped BigOperators

variable {n : ℕ}

def cumulative (w : Fin n → ℕ) (i : Fin (n + 1)) : ℕ :=
  ∑ k : Fin n, if k.val < i.val then w k else 0

@[simp] theorem cumulative_zero (w : Fin n → ℕ) : cumulative w 0 = 0 := by
  simp [cumulative]

@[simp] theorem cumulative_last (w : Fin n → ℕ) : cumulative w (Fin.last n) = ∑ k, w k := by
  simp [cumulative]

theorem cumulative_succ (w : Fin n → ℕ) (i : Fin n) :
    cumulative w i.succ = cumulative w i.castSucc + w i := by
  have hterm : ∀ k : Fin n,
      (if k.val < i.succ.val then w k else 0) =
      (if k.val < i.castSucc.val then w k else 0) + (if k = i then w i else 0) := by
    intro k
    by_cases hki : k = i
    · subst k
      simp
    · have hval : k.val ≠ i.val := fun h => hki (Fin.ext h)
      by_cases hlt : k.val < i.val
      · have hlt' : k.val < i.val + 1 := by omega
        simp [hlt, hlt', hki]
      · have hlt' : ¬ k.val < i.val + 1 := by omega
        simp [hlt, hlt', hki]
  simp only [cumulative, hterm, Finset.sum_add_distrib]
  simp

theorem cumulative_step (w : Fin n → ℕ) (i : Fin n) :
    cumulative w i.succ - cumulative w i.castSucc = w i := by
  rw [cumulative_succ]
  omega

theorem cumulative_strictMono (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) :
    StrictMono (cumulative w) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  rw [cumulative_succ]
  exact Nat.lt_add_of_pos_right (hw i)

theorem cumulative_weight_le_sum (w : Fin n → ℕ) (i j : Fin (n + 1)) :
    cumulative w j - cumulative w i ≤ ∑ k, w k := by
  apply (Nat.sub_le _ _).trans
  unfold cumulative
  apply Finset.sum_le_sum
  intro k hk
  split_ifs <;> omega

def polynomialEdge (c : Fin n → ℝ) (w : Fin n → ℕ) (i : Fin n) : ℝ[X] :=
  C (edge c i) * X ^ w i

def polynomialBand (c : Fin n → ℝ) (w : Fin n → ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ[X] :=
  fun i j => Fin.lastCases (if j = Fin.last n then 1 else 0)
    (fun k => (if j = k.castSucc then 1 else 0) +
      (if j = k.succ then polynomialEdge c w k else 0)) i

theorem edge_mul (c f : Fin n → ℝ) (i : Fin n) :
    edge (fun k => c k * f k) i = edge c i * f i := by
  unfold edge
  split_ifs <;> ring

theorem eval_polynomialBand (c : Fin n → ℝ) (w : Fin n → ℕ) (t : ℝ) :
    evalMat (polynomialBand c w) t = band (fun i => c i * t ^ w i) := by
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · by_cases hj : j = Fin.last n <;> simp [evalMat, polynomialBand, band, hj]
  · by_cases hjc : j = k.castSucc <;> by_cases hjs : j = k.succ <;>
      simp [evalMat, polynomialBand, band, polynomialEdge, edge_mul, hjc, hjs,
        ne_of_lt k.castSucc_lt_succ, ne_of_gt k.castSucc_lt_succ]

theorem polynomialBand_unitUpper (c : Fin n → ℝ) (w : Fin n → ℕ) :
    UnitUpper (polynomialBand c w) := by
  constructor
  · intro i j
    refine Fin.lastCases ?_ (fun k => ?_) i
    · intro hji
      simp [polynomialBand, ne_of_lt hji]
    · intro hji
      have hjs : j ≠ k.succ := ne_of_lt (hji.trans k.castSucc_lt_succ)
      simp [polynomialBand, ne_of_lt hji, hjs]
  · intro i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [polynomialBand]
    · simp [polynomialBand, ne_of_lt k.castSucc_lt_succ]

theorem polynomialBand_degreeBound (c : Fin n → ℝ) (w : Fin n → ℕ) :
    DegreeBound (cumulative w) (polynomialBand c w) := by
  intro i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · by_cases hj : j = Fin.last n <;> simp [polynomialBand, hj]
  · by_cases hjc : j = k.castSucc
    · subst j
      simp [polynomialBand, ne_of_lt k.castSucc_lt_succ]
    · by_cases hjs : j = k.succ
      · subst j
        simpa [polynomialBand, hjc, cumulative_step, polynomialEdge] using
          Polynomial.natDegree_C_mul_X_pow_le (edge c k) (w k)
      · simp [polynomialBand, hjc, hjs]

theorem extract_polynomialBand (c : Fin n → ℝ) (w : Fin n → ℕ) :
    extract (cumulative w) (polynomialBand c w) = band c := by
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · by_cases hj : j = Fin.last n <;> simp [extract, polynomialBand, band, hj]
  · by_cases hjc : j = k.castSucc
    · subst j
      simp [extract, polynomialBand, band, ne_of_lt k.castSucc_lt_succ]
    · by_cases hjs : j = k.succ
      · subst j
        simp [extract, polynomialBand, band, hjc, polynomialEdge, cumulative_step]
      · simp [extract, polynomialBand, band, hjc, hjs]

theorem dilate_band (c : Fin n → ℝ) (w : Fin n → ℕ) (t : ℝ) :
    dilate (cumulative w) t (band c) = band (fun i => c i * t ^ w i) := by
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · by_cases hj : j = Fin.last n <;> simp [dilate, band, hj]
  · by_cases hjc : j = k.castSucc
    · subst j
      simp [dilate, band, ne_of_lt k.castSucc_lt_succ]
    · by_cases hjs : j = k.succ
      · subst j
        simp [dilate, band, hjc, cumulative_step, edge_mul, mul_comm]
      · simp [dilate, band, hjc, hjs]

theorem extract_affine_polynomialBand (c : Fin n → ℝ) (w : Fin n → ℕ)
    (b q : ℝ) (hq : q ≠ 0) :
    extract (cumulative w) (affine (polynomialBand c w) b q) =
      band (fun i => c i * q ^ w i) := by
  rw [extract_affine _ _ (polynomialBand_degreeBound c w) b q hq,
    extract_polynomialBand, dilate_band]

end NilBohr.SpecialGPEncoding

namespace NilBohr.SpecialGP

open Polynomial Matrix WeightedMatrices PolynomialRounding MatrixDecoding SpecialGPEncoding

def cumulativeWeights (P : SpecialGP) : Fin (P.extraDepth + 2) → ℕ :=
  cumulative P.exponentVector

def polynomialMatrix (P : SpecialGP) :
    Matrix (Fin (P.extraDepth + 2)) (Fin (P.extraDepth + 2)) ℝ[X] :=
  polynomialBand P.coefficientVector P.exponentVector

theorem cumulativeWeights_strictMono (P : SpecialGP) : StrictMono P.cumulativeWeights :=
  cumulative_strictMono P.exponentVector P.exponentVector_pos

@[simp] theorem cumulativeWeights_zero (P : SpecialGP) : P.cumulativeWeights 0 = 0 :=
  cumulative_zero _

@[simp] theorem cumulativeWeights_last (P : SpecialGP) :
    P.cumulativeWeights (Fin.last (P.extraDepth + 1)) = P.degree := by
  rw [cumulativeWeights, cumulative_last, sum_exponentVector]

theorem weight_le_degree (P : SpecialGP) (i j : Fin (P.extraDepth + 2)) :
    P.cumulativeWeights j - P.cumulativeWeights i ≤ P.degree := by
  simpa only [cumulativeWeights, sum_exponentVector] using
    cumulative_weight_le_sum P.exponentVector i j

theorem cumulativeWeights_le_degree (P : SpecialGP) (i : Fin (P.extraDepth + 2)) :
    P.cumulativeWeights i ≤ P.degree := by
  simpa only [cumulativeWeights_zero, Nat.sub_zero] using P.weight_le_degree 0 i

@[simp] theorem top_right_weight (P : SpecialGP) :
    P.cumulativeWeights (Fin.last (P.extraDepth + 1)) - P.cumulativeWeights 0 = P.degree := by
  simp

theorem polynomialMatrix_unitUpper (P : SpecialGP) : UnitUpper P.polynomialMatrix :=
  polynomialBand_unitUpper _ _

theorem polynomialMatrix_degreeBound (P : SpecialGP) :
    DegreeBound P.cumulativeWeights P.polynomialMatrix := polynomialBand_degreeBound _ _

theorem eval_polynomialMatrix (P : SpecialGP) (t : ℝ) :
    evalMat P.polynomialMatrix t = band (P.monomialVector t) := by
  rw [polynomialMatrix, eval_polynomialBand, P.monomialVector_eq]

theorem dilate_extract_polynomialMatrix (P : SpecialGP) (t : ℝ) :
    dilate P.cumulativeWeights t (extract P.cumulativeWeights P.polynomialMatrix) =
      band (P.monomialVector t) := by
  rw [polynomialMatrix, cumulativeWeights, extract_polynomialBand, dilate_band,
    P.monomialVector_eq]

theorem extract_affine_polynomialMatrix (P : SpecialGP) (b q : ℝ) (hq : q ≠ 0) :
    extract P.cumulativeWeights (affine P.polynomialMatrix b q) =
      band (P.monomialVector q) := by
  rw [polynomialMatrix, cumulativeWeights, extract_affine_polynomialBand _ _ b q hq,
    P.monomialVector_eq]

/-- The weighted extraction of the encoded polynomial at an affine step
decodes the original nested expression at that step. -/
theorem decoding_extracted_polynomialMatrix (P : SpecialGP) (b q : ℝ) (hq : q ≠ 0)
    (γ : Matrix (Fin (P.extraDepth + 2)) (Fin (P.extraDepth + 2)) ℤ)
    (E : Matrix (Fin (P.extraDepth + 2)) (Fin (P.extraDepth + 2)) ℝ)
    (hdiag : γ (Fin.last (P.extraDepth + 1)) (Fin.last (P.extraDepth + 1)) = 1)
    (hprod : extract P.cumulativeWeights (affine P.polynomialMatrix b q) * realMatrix γ = E)
    (hcenter : ∀ i : Fin (P.extraDepth + 1),
      -(1 / 2 : ℝ) ≤ E i.castSucc (Fin.last (P.extraDepth + 1)) ∧
        E i.castSucc (Fin.last (P.extraDepth + 1)) < 1 / 2) :
    integerDistance (P.eval q) = |E 0 (Fin.last (P.extraDepth + 1))| := by
  rw [P.extract_affine_polynomialMatrix b q hq] at hprod
  exact (P.matrix_decoding q γ E hdiag hprod hcenter).2

def encodingPattern (P : SpecialGP) (D : ℕ) (hP : P.degree ≤ D) :
    SpecialGPEncoding.EncodingPattern D :=
  ⟨⟨P.extraDepth, by have := P.depth_le_degree; omega⟩,
    fun i => ⟨P.cumulativeWeights i, by have := P.cumulativeWeights_le_degree i; omega⟩⟩

theorem encodingPattern_strictMono (P : SpecialGP) (D : ℕ) (hP : P.degree ≤ D) :
    StrictMono (P.encodingPattern D hP).2 := by
  intro i j hij
  exact P.cumulativeWeights_strictMono hij

end NilBohr.SpecialGP
end
end

/-! ## NilBohr.PrincipalIntervals -/

/-!
# Restriction to a contiguous principal interval

Upper-triangular matrix multiplication restricts to every contiguous principal
interval. This supplies the algebra needed to decode several nested expressions
from one matrix without suppressing any cross terms.
-/

section
noncomputable section

namespace NilBohr.PrincipalIntervals

open Polynomial Matrix WeightedMatrices PolynomialRounding
open scoped BigOperators

def inclusion {n m : ℕ} (b : ℕ) (h : b + m ≤ n) (i : Fin m) : Fin n :=
  ⟨b + i.val, by have := i.isLt; omega⟩

theorem inclusion_injective {n m : ℕ} (b : ℕ) (h : b + m ≤ n) :
    Function.Injective (inclusion b h) := by
  intro i j hij
  apply Fin.ext
  have := congrArg Fin.val hij
  simp only [inclusion] at this
  omega

theorem inclusion_strictMono {n m : ℕ} (b : ℕ) (h : b + m ≤ n) :
    StrictMono (inclusion b h) := by
  intro i j hij
  change b + i.val < b + j.val
  exact Nat.add_lt_add_left hij b

def restrict {R : Type*} {n m : ℕ} (b : ℕ) (h : b + m ≤ n)
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin m) (Fin m) R :=
  fun i j => A (inclusion b h i) (inclusion b h j)

theorem upper_restrict {R : Type*} [Zero R] {n m : ℕ}
    (b : ℕ) (h : b + m ≤ n) (A : Matrix (Fin n) (Fin n) R)
    (hA : Upper A) : Upper (restrict b h A) := by
  intro i j hij
  exact hA _ _ (inclusion_strictMono b h hij)

theorem unitUpper_restrict {R : Type*} [Zero R] [One R] {n m : ℕ}
    (b : ℕ) (h : b + m ≤ n) (A : Matrix (Fin n) (Fin n) R)
    (hA : UnitUpper A) : UnitUpper (restrict b h A) :=
  ⟨upper_restrict b h A hA.1, fun _i => hA.2 _⟩

theorem restrict_mul {R : Type*} [Semiring R] {n m : ℕ}
    (b : ℕ) (h : b + m ≤ n) (A B : Matrix (Fin n) (Fin n) R)
    (hA : Upper A) (hB : Upper B) :
    restrict b h (A * B) = restrict b h A * restrict b h B := by
  classical
  ext i j
  change (∑ k : Fin n, A (inclusion b h i) k * B k (inclusion b h j)) = _
  rw [Matrix.mul_apply]
  let S : Finset (Fin n) := Finset.univ.image (inclusion b h)
  have hsum : (∑ k ∈ S, A (inclusion b h i) k * B k (inclusion b h j)) =
      ∑ k : Fin n, A (inclusion b h i) k * B k (inclusion b h j) := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro k hk hkS
    have hout : k.val < b ∨ b + m ≤ k.val := by
      by_contra hn
      push Not at hn
      have hkm : k.val - b < m := by omega
      have hin : inclusion b h (⟨k.val - b, hkm⟩ : Fin m) = k := by
        apply Fin.ext
        change b + (k.val - b) = k.val
        omega
      exact hkS (Finset.mem_image.mpr ⟨⟨k.val - b, hkm⟩, Finset.mem_univ _, hin⟩)
    rcases hout with hlo | hhi
    · have hki : k < inclusion b h i := by change k.val < b + i.val; omega
      rw [hA _ _ hki, zero_mul]
    · have hjk : inclusion b h j < k := by
        change b + j.val < k.val
        have := j.isLt
        omega
      rw [hB _ _ hjk, mul_zero]
  rw [← hsum]
  dsimp only [S]
  rw [Finset.sum_image]
  · rfl
  · intro i hi j hj hij
    exact inclusion_injective b h hij

theorem integral_restrict {n m : ℕ} (b : ℕ) (h : b + m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : IntegralMatrix A) :
    IntegralMatrix (restrict b h A) := fun _i _j => hA _ _

theorem degreeBound_restrict {n m : ℕ} (b : ℕ) (h : b + m ≤ n)
    (a : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : DegreeBound a A) :
    DegreeBound (a ∘ inclusion b h) (restrict b h A) := fun _i _j => hA _ _

theorem extract_restrict {n m : ℕ} (b : ℕ) (h : b + m ≤ n)
    (a : Fin n → ℕ) (A : Matrix (Fin n) (Fin n) ℝ[X]) :
    extract (a ∘ inclusion b h) (restrict b h A) = restrict b h (extract a A) := rfl

theorem dilate_restrict {n m : ℕ} (b : ℕ) (h : b + m ≤ n)
    (a : Fin n → ℕ) (u : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    dilate (a ∘ inclusion b h) u (restrict b h A) = restrict b h (dilate a u A) := rfl

end NilBohr.PrincipalIntervals
end
end

/-! ## NilBohr.FamilyEncoding -/

/-!
# One weighted polynomial matrix for a finite family

The construction uses disjoint contiguous diagonal blocks. Its dimension
and largest cumulative weight are at most `m * (D + 1)`. This slightly
looser bound avoids a shared-boundary convention while retaining constants
that depend only on the number of expressions and their degree bound.
-/

section

noncomputable section

namespace NilBohr.FamilyEncoding

open Polynomial Matrix WeightedMatrices PolynomialRounding PrincipalIntervals

variable {n m l : ℕ}

def blockSum {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (n + m)) (Fin (n + m)) R :=
  fun i j => Fin.addCases
    (fun x => Fin.addCases (fun y => A x y) (fun _ => 0) j)
    (fun x => Fin.addCases (fun _ => 0) (fun y => B x y) j) i

def appendWeight (L : ℕ) (a : Fin n → ℕ) (b : Fin m → ℕ) : Fin (n + m) → ℕ :=
  Fin.addCases a (fun i => L + b i)

theorem blockSum_unitUpper {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin m) (Fin m) R)
    (hA : UnitUpper A) (hB : UnitUpper B) : UnitUpper (blockSum A B) := by
  constructor
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · intro j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · intro hji
        simpa [blockSum] using hA.1 i j (by exact hji)
      · intro hji
        simp [blockSum]
    · intro j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · intro hji
        simp [blockSum]
      · intro hji
        simpa [blockSum] using hB.1 i j (by simpa using hji)
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [blockSum, hA.2 i]
    · simp [blockSum, hB.2 i]

theorem appendWeight_strictMono (L : ℕ) (a : Fin n → ℕ) (b : Fin m → ℕ)
    (ha : StrictMono a) (hb : StrictMono b) (hsep : ∀ i, a i < L) :
    StrictMono (appendWeight L a b) := by
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · intro hij
      simpa [appendWeight] using ha (by exact hij)
    · intro hij
      simpa [appendWeight] using (hsep i).trans_le (Nat.le_add_right L (b j))
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · intro hij
      have hj := j.isLt
      change n + i.val < j.val at hij
      omega
    · intro hij
      have hb' := hb (by simpa using hij)
      simpa [appendWeight] using Nat.add_lt_add_left hb' L

theorem blockSum_degreeBound (L : ℕ) (a : Fin n → ℕ) (b : Fin m → ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (B : Matrix (Fin m) (Fin m) ℝ[X])
    (hA : DegreeBound a A) (hB : DegreeBound b B) :
    DegreeBound (appendWeight L a b) (blockSum A B) := by
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa [blockSum, appendWeight] using hA i j
    · simp [blockSum]
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [blockSum]
    · have heq : L + b j - (L + b i) = b j - b i := by omega
      simpa [blockSum, appendWeight, heq] using hB i j

theorem inclusion_castAdd (b : ℕ) (h : b + l ≤ n) (i : Fin l) :
    inclusion (n := n + m) b (by omega) i = (inclusion b h i).castAdd m := by
  apply Fin.ext
  rfl

theorem inclusion_natAdd (b : ℕ) (h : b + l ≤ m) (i : Fin l) :
    inclusion (n := n + m) (n + b) (by omega) i = (inclusion b h i).natAdd n := by
  apply Fin.ext
  simp only [inclusion, Fin.val_natAdd]
  omega

theorem restrict_blockSum_left {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin m) (Fin m) R)
    (b : ℕ) (h : b + l ≤ n) :
    restrict b (show b + l ≤ n + m by omega) (blockSum A B) = restrict b h A := by
  ext i j
  simp only [restrict, inclusion_castAdd b h, blockSum, Fin.addCases_left]

theorem restrict_blockSum_right {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin m) (Fin m) R)
    (b : ℕ) (h : b + l ≤ m) :
    restrict (n + b) (show n + b + l ≤ n + m by omega) (blockSum A B) =
      restrict b h B := by
  ext i j
  simp only [restrict, inclusion_natAdd b h, blockSum, Fin.addCases_right]

theorem appendWeight_inclusion_left (L : ℕ) (a : Fin n → ℕ) (c : Fin m → ℕ)
    (b : ℕ) (h : b + l ≤ n) (i : Fin l) :
    appendWeight L a c (inclusion b (show b + l ≤ n + m by omega) i) =
      a (inclusion b h i) := by
  rw [inclusion_castAdd b h]
  simp [appendWeight]

theorem appendWeight_inclusion_right (L : ℕ) (a : Fin n → ℕ) (c : Fin m → ℕ)
    (b : ℕ) (h : b + l ≤ m) (i : Fin l) :
    appendWeight L a c (inclusion (n + b) (show n + b + l ≤ n + m by omega) i) =
      L + c (inclusion b h i) := by
  rw [inclusion_natAdd b h]
  simp [appendWeight]

@[simp] theorem inclusion_zero (h : 0 + n ≤ n) (i : Fin n) : inclusion 0 h i = i := by
  apply Fin.ext
  simp [inclusion]

@[simp] theorem restrict_zero {R : Type*} (A : Matrix (Fin n) (Fin n) R)
    (h : 0 + n ≤ n) : restrict 0 h A = A := by
  ext i j
  simp [restrict]

/-- A whole finite family is encoded in one matrix, with bounds independent
of every real coefficient. Each expression occupies a contiguous principal
block and retains exactly its original weight differences. -/
theorem family_encoding (m D : ℕ) (P : Fin m → SpecialGP)
    (hP : ∀ k, (P k).degree ≤ D) :
    ∃ N : ℕ, N ≤ m * (D + 1) ∧
      ∃ a : Fin N → ℕ, StrictMono a ∧ (∀ i, a i ≤ m * (D + 1)) ∧
        ∃ A : Matrix (Fin N) (Fin N) ℝ[X], UnitUpper A ∧ DegreeBound a A ∧
          ∀ k : Fin m, ∃ b : ℕ, ∃ h : b + ((P k).extraDepth + 2) ≤ N,
            restrict b h A = (P k).polynomialMatrix ∧
            ∀ i j : Fin ((P k).extraDepth + 2),
              a (inclusion b h j) - a (inclusion b h i) =
                (P k).cumulativeWeights j - (P k).cumulativeWeights i := by
  induction m with
  | zero =>
    refine ⟨0, by simp, Fin.elim0, ?_, ?_, 0, ?_, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · constructor <;> intro i <;> exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro k
      exact Fin.elim0 k
  | succ m ih =>
    obtain ⟨N, hN, a, ha, habound, A, hA, hdA, hblocks⟩ :=
      ih (fun k => P k.succ) (fun k => hP k.succ)
    let d := (P 0).extraDepth + 2
    have hd : d ≤ D + 1 := by
      have hdepth := (P 0).depth_le_degree
      have hdegree := hP 0
      dsimp [d]
      omega
    let a' := appendWeight (D + 1) (P 0).cumulativeWeights a
    let A' := blockSum (P 0).polynomialMatrix A
    have hdim : d + N ≤ (m + 1) * (D + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have ha' : StrictMono a' :=
      appendWeight_strictMono _ _ _ (P 0).cumulativeWeights_strictMono ha
        (fun i => lt_of_le_of_lt ((P 0).cumulativeWeights_le_degree i)
          (by have := hP 0; omega))
    have hbound : ∀ i : Fin (d + N), a' i ≤ (m + 1) * (D + 1) := by
      intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [a', appendWeight, Fin.addCases_left]
        have hp := (P 0).cumulativeWeights_le_degree i
        have hpD := hP 0
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · simp only [a', appendWeight, d, Fin.addCases_right]
        have hi := habound i
        rw [Nat.add_mul, Nat.one_mul]
        omega
    refine ⟨d + N, hdim, a', ha', hbound, A',
      blockSum_unitUpper _ _ (P 0).polynomialMatrix_unitUpper hA,
      blockSum_degreeBound _ _ _ _ _ (P 0).polynomialMatrix_degreeBound hdA, ?_⟩
    intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · have hleft : 0 + ((P 0).extraDepth + 2) ≤ d := by dsimp [d]; omega
      refine ⟨0, by dsimp [d]; omega, ?_, ?_⟩
      · rw [show A' = blockSum (P 0).polynomialMatrix A from rfl,
          restrict_blockSum_left _ _ 0 hleft, restrict_zero]
      · intro i j
        change appendWeight (D + 1) (P 0).cumulativeWeights a (inclusion 0 _ j) -
            appendWeight (D + 1) (P 0).cumulativeWeights a (inclusion 0 _ i) = _
        rw [appendWeight_inclusion_left _ _ _ 0 hleft,
          appendWeight_inclusion_left _ _ _ 0 hleft]
        simp
    · obtain ⟨b, hb, hblock, hweight⟩ := hblocks k
      refine ⟨d + b, by omega, ?_, ?_⟩
      · rw [show A' = blockSum (P 0).polynomialMatrix A from rfl,
          restrict_blockSum_right _ _ b hb]
        exact hblock
      · intro i j
        change appendWeight (D + 1) (P 0).cumulativeWeights a (inclusion (d + b) _ j) -
            appendWeight (D + 1) (P 0).cumulativeWeights a (inclusion (d + b) _ i) = _
        rw [appendWeight_inclusion_right _ _ _ b hb,
          appendWeight_inclusion_right _ _ _ b hb]
        have hw := hweight i j
        omega

end NilBohr.FamilyEncoding
end
end

/-! ## NilBohr.WeightCongruence -/

/-!
# Changing cumulative weights without changing their differences

Contiguous blocks of a family encoding have cumulative weights shifted by
constants. Extraction and dilation depend only on differences, so these
shifts do not affect their decoded matrices.
-/

section

noncomputable section

namespace NilBohr.PrincipalIntervals

open Polynomial Matrix WeightedMatrices PolynomialRounding

theorem extract_eq_of_weight_differences {n : ℕ} (a c : Fin n → ℕ)
    (hweights : ∀ i j, a j - a i = c j - c i)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) : extract a A = extract c A := by
  ext i j
  simp only [extract, hweights i j]

theorem dilate_eq_of_weight_differences {n : ℕ} (a c : Fin n → ℕ)
    (hweights : ∀ i j, a j - a i = c j - c i) (u : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) : dilate a u A = dilate c u A := by
  ext i j
  simp only [dilate, hweights i j]

theorem restrict_extract_eq {n m : ℕ} (b : ℕ) (h : b + m ≤ n)
    (a : Fin n → ℕ) (c : Fin m → ℕ)
    (hweights : ∀ i j, a (inclusion b h j) - a (inclusion b h i) = c j - c i)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) :
    restrict b h (extract a A) = extract c (restrict b h A) := by
  ext i j
  simp only [restrict, extract, hweights i j]

theorem restrict_dilate_eq {n m : ℕ} (b : ℕ) (h : b + m ≤ n)
    (a : Fin n → ℕ) (c : Fin m → ℕ)
    (hweights : ∀ i j, a (inclusion b h j) - a (inclusion b h i) = c j - c i)
    (u : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    restrict b h (dilate a u A) = dilate c u (restrict b h A) := by
  ext i j
  simp only [restrict, dilate, hweights i j]

/-- The combined restriction identity used to read one encoded expression
from a finite-family matrix, with only equality of weight differences. -/
theorem restrict_dilate_extract_eq {n m : ℕ} (b : ℕ) (h : b + m ≤ n)
    (a : Fin n → ℕ) (c : Fin m → ℕ)
    (hweights : ∀ i j, a (inclusion b h j) - a (inclusion b h i) = c j - c i)
    (u : ℝ) (A : Matrix (Fin n) (Fin n) ℝ[X]) :
    restrict b h (dilate a u (extract a A)) =
      dilate c u (extract c (restrict b h A)) := by
  rw [restrict_dilate_eq b h a c hweights, restrict_extract_eq b h a c hweights]

theorem evalMat_restrict {n m : ℕ} (b : ℕ) (h : b + m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (t : ℝ) :
    evalMat (restrict b h A) t = restrict b h (evalMat A t) := rfl

theorem affine_restrict {n m : ℕ} (b : ℕ) (h : b + m ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (α d : ℝ) :
    affine (restrict b h A) α d = restrict b h (affine A α d) := rfl

end NilBohr.PrincipalIntervals
end
end

/-! ## NilBohr.DecodingBridge -/

/-!
# From real integral correction matrices to generalized-polynomial bounds

The approximation construction uses real matrices whose entries are integral.
The exact decoder uses integer matrices. This file bridges those conventions,
including the strict half-unit endpoint needed for nearest-integer rounding.
-/

section
noncomputable section

namespace NilBohr

open Matrix PolynomialRounding

theorem integralMatrix_as_integerMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IntegralMatrix A) :
    ∃ Z : Matrix (Fin n) (Fin n) ℤ, MatrixDecoding.realMatrix Z = A := by
  classical
  choose Z hZ using hA
  exact ⟨Z, funext fun i => funext fun j => hZ i j⟩

namespace SpecialGP

theorem decoding_of_integral_correction (P : SpecialGP) (t : ℝ)
    (γ E : Matrix (Fin (P.extraDepth + 2)) (Fin (P.extraDepth + 2)) ℝ)
    (hγ : UnitUpper γ) (hiγ : IntegralMatrix γ)
    (hprod : MatrixDecoding.band (P.monomialVector t) * γ = E)
    (hsmall : ∀ i : Fin (P.extraDepth + 1),
      |E i.castSucc (Fin.last (P.extraDepth + 1))| < 1 / 2) :
    integerDistance (P.eval t) = |E 0 (Fin.last (P.extraDepth + 1))| := by
  obtain ⟨Z, hZ⟩ := integralMatrix_as_integerMatrix γ hiγ
  have hdiag : Z (Fin.last (P.extraDepth + 1)) (Fin.last (P.extraDepth + 1)) = 1 := by
    have heq := congrFun (congrFun hZ (Fin.last (P.extraDepth + 1)))
      (Fin.last (P.extraDepth + 1))
    change (Z _ _ : ℝ) = γ _ _ at heq
    rw [hγ.2] at heq
    exact_mod_cast heq
  have hcenter : ∀ i : Fin (P.extraDepth + 1),
      -(1 / 2 : ℝ) ≤ E i.castSucc (Fin.last (P.extraDepth + 1)) ∧
      E i.castSucc (Fin.last (P.extraDepth + 1)) < 1 / 2 := by
    intro i
    have hi := abs_lt.mp (hsmall i)
    exact ⟨hi.1.le, hi.2⟩
  exact (P.matrix_decoding t Z E hdiag (by rw [hZ]; exact hprod) hcenter).2

end SpecialGP
end NilBohr
end
end

/-! ## NilBohr.Consequences -/

/-!
# Modular deductions from the main coloring property

`twoLarge_nilBohrRecurrent` formalizes the deduction of Theorem 1.7(i) from
Theorem 1.9. The hypothesis `PolychromaticApproximation` is deliberately
visible in these modular lemmas. `MainTheorem.lean` proves that property,
and `Theorems.lean` supplies the unconditional versions of the consequences.

The finite color-deletion theorem is unconditional once its stated coloring
property is supplied, and applies to arbitrary sets of allowed differences.
-/

section

noncomputable section

open scoped BigOperators

namespace NilBohr

theorem monochromatic_omitsColor (c : ℕ → Fin 2) (a d k : ℕ)
    (hmono : ∀ j : ℕ, j < k → c (a + j * d) = c a) :
    OmitsColor c a d k := by
  let e : Fin 2 := ⟨1 - (c a).val, by have := (c a).isLt; omega⟩
  refine ⟨e, ?_⟩
  intro j hj he
  rw [hmono j hj] at he
  have hv := congrArg Fin.val he
  have hca := (c a).isLt
  dsimp [e] at hv
  omega

/-- A uniform elementary bound used to turn the quantitative estimate into
qualitative simultaneous recurrence. -/
theorem polynomial_decay_lt {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    {k w : ℕ} (hk : 2 ≤ k) (hw : 0 < w) (hsize : C / ε < (k : ℝ)) :
    C / (k : ℝ) ^ w < ε := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkone : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hpows : ∀ n : ℕ, (1 : ℝ) ≤ (k : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ]
        nlinarith
  obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
  have hkpow : (k : ℝ) ≤ (k : ℝ) ^ (v + 1) := by
    rw [pow_succ]
    nlinarith [hpows v]
  have hsmall : C / (k : ℝ) < ε := by
    apply (div_lt_iff₀ hkpos).2
    have := (div_lt_iff₀ hε).1 hsize
    nlinarith
  have hcompare : C / (k : ℝ) ^ (v + 1) ≤ C / (k : ℝ) := by
    apply (div_le_div_iff₀ (pow_pos hkpos _) hkpos).2
    exact mul_le_mul_of_nonneg_left hkpow hC.le
  exact hcompare.trans_lt hsmall

/-- Theorem 1.7(i), conditional only on the explicitly stated Theorem 1.9.
The conclusion uses Definition 1.6, not the external nilmanifold bridge. -/
theorem twoLarge_nilBohrRecurrent (hmain : PolychromaticApproximation)
    {S : Set ℕ} (hS : TwoLarge S) : NilBohrRecurrent S := by
  intro m hm P ε hε
  let D : ℕ := 1 + ∑ i : Fin m, (P i).degree
  have hD : 0 < D := by dsimp [D]; omega
  have hdegree : ∀ i : Fin m, (P i).degree ≤ D := by
    intro i
    have hi := Finset.single_le_sum
      (s := Finset.univ) (f := fun j : Fin m => (P j).degree)
      (fun j _ => Nat.zero_le ((P j).degree)) (Finset.mem_univ i)
    dsimp [D]
    omega
  obtain ⟨C, hC, k₀, hk₀, hcolor⟩ := hmain 2 m D (by omega) hm hD
  obtain ⟨c, hc⟩ := hcolor P hdegree
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  let k := max k₀ N
  have hk₀k : k₀ ≤ k := Nat.le_max_left _ _
  have hNk : N ≤ k := Nat.le_max_right _ _
  have hk : 2 ≤ k := hk₀.trans hk₀k
  have hsize : C / ε < (k : ℝ) :=
    hN.trans_le (by exact_mod_cast hNk)
  obtain ⟨a, d, ha, hd, hdS, hmono⟩ := hS k hk c
  refine ⟨d, hd, hdS, ?_⟩
  intro i
  exact (hc a d k ha hd hk₀k (monochromatic_omitsColor c a d k hmono) i).trans_lt
    (polynomial_decay_lt hC hε hk (P i).degree_pos hsize)

@[simp] theorem integerDistance_add_intCast (x : ℝ) (z : ℤ) :
    integerDistance (x + (z : ℝ)) = integerDistance x := by
  unfold integerDistance
  rw [round_add_intCast, Int.cast_add]
  congr 1
  ring

/-- No wrap around the circle occurs when the scaled centered residual lies
strictly inside the centered unit interval. -/
theorem integerDistance_nat_mul_of_small (q : ℕ) (x : ℝ)
    (hsmall : |(q : ℝ) * (x - (round x : ℝ))| < 1 / 2) :
    integerDistance ((q : ℝ) * x) = (q : ℝ) * integerDistance x := by
  let u := (q : ℝ) * (x - (round x : ℝ))
  have hu : round u = 0 := by
    apply round_eq_zero_iff.2
    exact ⟨(abs_lt.1 hsmall).1.le, (abs_lt.1 hsmall).2⟩
  have heq : (q : ℝ) * x = u + ((q : ℤ) * round x : ℤ) := by
    dsimp [u]
    push_cast
    ring
  rw [heq, integerDistance_add_intCast]
  unfold integerDistance
  rw [hu]
  simp only [Int.cast_zero, sub_zero]
  dsimp [u]
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]

/-- Lemma 5.1, proved from the explicitly assumed main theorem, without
assuming any further arithmetic or dynamical statement. -/
theorem constant_bootstrap (hmain : PolychromaticApproximation) :
    ArbitrarilySmallPolychromaticApproximation := by
  intro r m D hr hm hD ε hε
  obtain ⟨C, hC, k₀, hk₀, hcolor⟩ :=
    hmain r (m + m) D hr (by omega) hD
  obtain ⟨q, hqbig⟩ := exists_nat_gt (C / ε)
  have hqR : (0 : ℝ) < q := (div_pos hC hε).trans hqbig
  have hqC : C < (q : ℝ) * ε := (div_lt_iff₀ hε).1 hqbig
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (q : ℝ) * C)
  let k₁ := max k₀ N
  refine ⟨k₁, hk₀.trans (Nat.le_max_left _ _), ?_⟩
  intro P hP
  let P' : Fin (m + m) → SpecialGP :=
    Fin.addCases P (fun i => (P i).scale (q : ℝ))
  have hP' : ∀ i, (P' i).degree ≤ D := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [P', Fin.addCases_left] using hP j
    · simpa only [P', Fin.addCases_right, SpecialGP.degree_scale] using hP j
  obtain ⟨c, hc⟩ := hcolor P' hP'
  refine ⟨c, ?_⟩
  intro a d k ha hd hk homit i
  have hk₀k : k₀ ≤ k := (Nat.le_max_left _ _).trans hk
  have hNk : N ≤ k := (Nat.le_max_right _ _).trans hk
  have hk2 : 2 ≤ k := hk₀.trans hk₀k
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hleft := hc a d k ha hd hk₀k homit (Fin.castAdd m i)
  have hright := hc a d k ha hd hk₀k homit (Fin.natAdd m i)
  simp only [P', Fin.addCases_left] at hleft
  simp only [P', Fin.addCases_right, SpecialGP.degree_scale,
    SpecialGP.eval_scale] at hright
  have hsize : ((q : ℝ) * C) / (1 / 4 : ℝ) < (k : ℝ) := by
    have hNkR : (N : ℝ) ≤ k := by exact_mod_cast hNk
    norm_num at ⊢
    nlinarith
  have hquarter := polynomial_decay_lt (mul_pos hqR hC)
    (by norm_num : (0 : ℝ) < 1 / 4) hk2 (P i).degree_pos hsize
  have hsmall : |(q : ℝ) * ((P i).eval (d : ℝ) -
      (round ((P i).eval (d : ℝ)) : ℝ))| < 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hqR.le]
    have hmul := mul_le_mul_of_nonneg_left hleft hqR.le
    change (q : ℝ) * integerDistance ((P i).eval (d : ℝ)) < 1 / 2
    have hmul' : (q : ℝ) * integerDistance ((P i).eval (d : ℝ)) ≤
        ((q : ℝ) * C) / (k : ℝ) ^ (P i).degree := by
      simpa only [mul_div_assoc] using hmul
    linarith
  rw [integerDistance_nat_mul_of_small q _ hsmall] at hright
  have hpow : (0 : ℝ) < (k : ℝ) ^ (P i).degree := pow_pos hkR _
  apply (le_div_iff₀ hpow).2
  have hright' := (le_div_iff₀ hpow).1 hright
  apply (mul_le_mul_iff_right₀ hqR).1
  nlinarith

private theorem card_filter_partition {α : Type*} [DecidableEq α]
    (A : Finset α) (p : α → Prop) [DecidablePred p] :
    (A.filter p).card + (A.filter fun x => ¬ p x).card = A.card := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
      by_cases hpa : p a <;> simp [Finset.filter_insert, ha, hpa] <;> omega

/-- Delete a smallest color class. The remaining set is progression-free,
and at least the proportion `(r-1)/r` is retained. No recurrence or main
approximation theorem is assumed here. -/
theorem finite_color_deletion {r k : ℕ} (hr : 0 < r)
    (c : ℕ → Fin r) (B : Set ℕ) (hcolor : ColoringFor c B k)
    (A : Finset ℕ) (hA : RestrictedAPFree A B k) :
    ∃ A' : Finset ℕ, A' ⊆ A ∧ APFree A' k ∧
      ((r : ℝ) - 1) * (A.card : ℝ) ≤ (r : ℝ) * (A'.card : ℝ) := by
  classical
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hnonempty : (Finset.univ : Finset (Fin r)).Nonempty :=
    ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  have havg : (A.card : ℝ) ≤
      (Finset.univ : Finset (Fin r)).card • ((A.card : ℝ) / r) := by
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by field_simp [ne_of_gt hrR])
  obtain ⟨e, _, he⟩ := Finset.exists_card_fiber_le_of_card_le_nsmul
    (s := A) (t := Finset.univ) (f := c)
    (b := (A.card : ℝ) / r) hnonempty havg
  let A' := A.filter fun x => c x ≠ e
  refine ⟨A', Finset.filter_subset _ _, ?_, ?_⟩
  · intro a d ha hd hAP
    have homit : OmitsColor c a d k := by
      refine ⟨e, ?_⟩
      intro j hj
      exact (Finset.mem_filter.1 (hAP j hj)).2
    have hdB := hcolor a d ha hd homit
    apply hA a d ha hd hdB
    intro j hj
    exact (Finset.mem_filter.1 (hAP j hj)).1
  · have hpartition := card_filter_partition A (fun x => c x = e)
    have hpartitionR : ((A.filter fun x => c x = e).card : ℝ) +
        (A'.card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast hpartition
    have he' : ((A.filter fun x => c x = e).card : ℝ) * (r : ℝ) ≤
        (A.card : ℝ) := (le_div_iff₀ hrR).1 he
    nlinarith

theorem card_le_extremalNumber {A Ω : Finset ℕ} {k : ℕ}
    (hsub : A ⊆ Ω) (hfree : APFree A k) : A.card ≤ extremalNumber Ω k := by
  classical
  apply Finset.le_sup
  exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub, hfree⟩

theorem card_le_restrictedExtremalNumber {A Ω : Finset ℕ} {B : Set ℕ} {k : ℕ}
    (hsub : A ⊆ Ω) (hfree : RestrictedAPFree A B k) :
    A.card ≤ restrictedExtremalNumber Ω B k := by
  classical
  apply Finset.le_sup
  exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub, hfree⟩

theorem extremalNumber_le_restricted (Ω : Finset ℕ) (B : Set ℕ) (k : ℕ) :
    extremalNumber Ω k ≤ restrictedExtremalNumber Ω B k := by
  classical
  apply Finset.sup_le
  intro A hA
  obtain ⟨hsub, hfree⟩ := Finset.mem_filter.1 hA
  apply card_le_restrictedExtremalNumber (Finset.mem_powerset.1 hsub)
  intro a d ha hd _ hAP
  exact hfree a d ha hd hAP

private theorem exists_restricted_extremizer (Ω : Finset ℕ) (B : Set ℕ)
    {k : ℕ} (hk : 0 < k) :
    ∃ A : Finset ℕ, A ⊆ Ω ∧ RestrictedAPFree A B k ∧
      restrictedExtremalNumber Ω B k = A.card := by
  classical
  have hempty : RestrictedAPFree ∅ B k := by
    intro a d ha hd hdB hAP
    have := hAP 0 hk
    simp at this
  have hnonempty : (Ω.powerset.filter fun A => RestrictedAPFree A B k).Nonempty := by
    refine ⟨∅, Finset.mem_filter.2 ?_⟩
    exact ⟨Finset.mem_powerset.2 (Finset.empty_subset Ω), hempty⟩
  obtain ⟨A, hA, heq⟩ := Finset.exists_mem_eq_sup _ hnonempty Finset.card
  obtain ⟨hsub, hfree⟩ := Finset.mem_filter.1 hA
  exact ⟨A, Finset.mem_powerset.1 hsub, hfree, heq⟩

/-- The complete extremal-number comparison extracted from a given coloring.
This combinatorial theorem has no hypothesis about Theorem 1.9. -/
theorem restricted_extremal_le_of_coloring {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    (c : ℕ → Fin r) (B : Set ℕ) (hcolor : ColoringFor c B k) (Ω : Finset ℕ) :
    ((r : ℝ) - 1) * (restrictedExtremalNumber Ω B k : ℝ) ≤
      (r : ℝ) * (extremalNumber Ω k : ℝ) := by
  obtain ⟨A, hsub, hfree, heq⟩ := exists_restricted_extremizer Ω B hk
  obtain ⟨A', hsub', hfree', hcard⟩ := finite_color_deletion hr c B hcolor A hfree
  have hbound := card_le_extremalNumber (hsub'.trans hsub) hfree'
  have hboundR : (A'.card : ℝ) ≤ extremalNumber Ω k := by exact_mod_cast hbound
  rw [heq]
  exact hcard.trans (mul_le_mul_of_nonneg_left hboundR (Nat.cast_nonneg r))

/-- Corollary 1.11, with the main theorem left as an explicit hypothesis.
Both bounds, the coefficient-uniform threshold, and arbitrary finite `Ω`
are retained in the statement. -/
theorem szemeredi_number_comparison (hmain : PolychromaticApproximation)
    (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c)
    (m D : ℕ) (hm : 0 < m) (hD : 0 < D) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ P : Fin m → SpecialGP, (∀ i, (P i).degree ≤ D) →
        ∀ k : ℕ, k₀ ≤ k → ∀ Ω : Finset ℕ,
          extremalNumber Ω k ≤
            restrictedExtremalNumber Ω (approximationNeighborhood P c k) k ∧
          (restrictedExtremalNumber Ω (approximationNeighborhood P c k) k : ℝ) ≤
            (1 + ε) * (extremalNumber Ω k : ℝ) := by
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / ε + 1)
  have hrone : (1 : ℝ) < r := by
    have := div_pos (by norm_num : (0 : ℝ) < 1) hε
    linarith
  have hr2 : 2 ≤ r := by exact_mod_cast (by linarith : (1 : ℝ) < r)
  have hrpos : 0 < r := by omega
  have hden : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hratio : (r : ℝ) ≤ ((r : ℝ) - 1) * (1 + ε) := by
    have hdiv : 1 / ε < (r : ℝ) - 1 := by linarith
    have := (div_lt_iff₀ hε).1 hdiv
    nlinarith
  obtain ⟨k₀, hk₀, hcolors⟩ := constant_bootstrap hmain r m D hr2 hm hD c hc
  refine ⟨k₀, hk₀, ?_⟩
  intro P hP k hk Ω
  refine ⟨extremalNumber_le_restricted Ω _ k, ?_⟩
  obtain ⟨col, hcol⟩ := hcolors P hP
  have hcolor : ColoringFor col (approximationNeighborhood P c k) k := by
    intro a d ha hd homit
    exact ⟨hd, hcol a d k ha hd hk homit⟩
  have hkpos : 0 < k := by omega
  have hbound := restricted_extremal_le_of_coloring hrpos hkpos
    col (approximationNeighborhood P c k) hcolor Ω
  apply (mul_le_mul_iff_right₀ hden).1
  apply hbound.trans
  have := mul_le_mul_of_nonneg_right hratio
    (Nat.cast_nonneg (extremalNumber Ω k) : (0 : ℝ) ≤ extremalNumber Ω k)
  nlinarith

private theorem finite_unbounded_pigeonhole {ι : Type*} [Fintype ι]
    (P : ι → ℕ → Prop) (hP : ∀ n : ℕ, ∃ i : ι, P i n) :
    ∃ i : ι, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ P i n := by
  classical
  by_contra! h
  choose M hM using h
  let N := ∑ i : ι, M i
  obtain ⟨i, hi⟩ := hP N
  have hle : M i ≤ N := Finset.single_le_sum
    (fun j _ => Nat.zero_le (M j)) (Finset.mem_univ i)
  exact hM i N hle hi

theorem UpperDensityAtLeast.mono {A : Set ℕ} {δ η : ℝ}
    (hA : UpperDensityAtLeast A δ) (hη : η ≤ δ) : UpperDensityAtLeast A η := by
  intro ε hε N₀
  obtain ⟨N, hN, hpos, hdensity⟩ := hA ε hε N₀
  refine ⟨N, hN, hpos, ?_⟩
  linarith

/-- The complement of one color class has upper density at least `1-1/r`.
The proof first counts on finite intervals and then uses finite pigeonhole
on arbitrarily large interval lengths. -/
theorem exists_color_complement_upperDensity {r : ℕ} (hr : 0 < r)
    (c : ℕ → Fin r) :
    ∃ e : Fin r, UpperDensityAtLeast {n | c n ≠ e} (1 - 1 / (r : ℝ)) := by
  classical
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  let P : Fin r → ℕ → Prop := fun e n =>
    (1 - 1 / (r : ℝ)) * ((n : ℝ) + 1) ≤
      (((Finset.Icc 1 (n + 1)).filter fun x => c x ≠ e).card : ℝ)
  have hall : ∀ n : ℕ, ∃ e : Fin r, P e n := by
    intro n
    let A := Finset.Icc 1 (n + 1)
    have hcard : A.card = n + 1 := by simp [A, Nat.card_Icc]
    have hnonempty : (Finset.univ : Finset (Fin r)).Nonempty :=
      ⟨⟨0, hr⟩, Finset.mem_univ _⟩
    have havg : (A.card : ℝ) ≤
        (Finset.univ : Finset (Fin r)).card • ((A.card : ℝ) / r) := by
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by field_simp [ne_of_gt hrR])
    obtain ⟨e, _, he⟩ := Finset.exists_card_fiber_le_of_card_le_nsmul
      (s := A) (t := Finset.univ) (f := c)
      (b := (A.card : ℝ) / r) hnonempty havg
    refine ⟨e, ?_⟩
    have hpart := card_filter_partition A (fun x => c x = e)
    have hpartR : ((A.filter fun x => c x = e).card : ℝ) +
        ((A.filter fun x => c x ≠ e).card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast hpart
    have hcardR : (A.card : ℝ) = (n : ℝ) + 1 := by exact_mod_cast hcard
    change (1 - 1 / (r : ℝ)) * ((n : ℝ) + 1) ≤
      ((A.filter fun x => c x ≠ e).card : ℝ)
    rw [← hcardR]
    have heq : (1 - 1 / (r : ℝ)) * (A.card : ℝ) =
        (A.card : ℝ) - (A.card : ℝ) / r := by ring
    rw [heq]
    linarith
  obtain ⟨e, he⟩ := finite_unbounded_pigeonhole P hall
  refine ⟨e, ?_⟩
  intro ε hε N₀
  obtain ⟨n, hn, hPn⟩ := he N₀
  refine ⟨n + 1, by omega, by omega, ?_⟩
  have hnpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hfrac : 1 - 1 / (r : ℝ) ≤
      (((Finset.Icc 1 (n + 1)).filter fun x => c x ≠ e).card : ℝ) /
        (n + 1 : ℕ) := by
    apply (le_div_iff₀ hnpos).2
    simpa only [P, Nat.cast_add, Nat.cast_one] using hPn
  simp only [Set.mem_ofPred_eq]
  exact (sub_le_self _ hε.le).trans hfrac

/-- Theorem 1.8, from the explicit Theorem 1.9 hypothesis. Upper density is
expressed by its epsilon--unbounded-subsequence definition above. -/
theorem densityLarge_nilBohrRecurrent (hmain : PolychromaticApproximation)
    {S : Set ℕ} {δ : ℝ} (hδpos : 0 < δ) (hδone : δ < 1)
    (hS : DensityLarge S δ) : NilBohrRecurrent S := by
  intro m hm P ε hε
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / (1 - δ))
  have hgap : 0 < 1 - δ := by linarith
  have hrecip : (1 : ℝ) < 1 / (1 - δ) := by
    apply (lt_div_iff₀ hgap).2
    linarith
  have hrone : (1 : ℝ) < r := hrecip.trans hr
  have hr2 : 2 ≤ r := by exact_mod_cast hrone
  have hrpos : 0 < r := by omega
  have hrR : (0 : ℝ) < r := by exact_mod_cast hrpos
  have hδr : δ ≤ 1 - 1 / (r : ℝ) := by
    have hmul := (div_lt_iff₀ hgap).1 hr
    have hone : 1 / (r : ℝ) < 1 - δ := (div_lt_iff₀ hrR).2 (by nlinarith)
    linarith
  let D : ℕ := 1 + ∑ i : Fin m, (P i).degree
  have hD : 0 < D := by dsimp [D]; omega
  have hdegree : ∀ i : Fin m, (P i).degree ≤ D := by
    intro i
    have hi := Finset.single_le_sum
      (s := Finset.univ) (f := fun j : Fin m => (P j).degree)
      (fun j _ => Nat.zero_le ((P j).degree)) (Finset.mem_univ i)
    dsimp [D]
    omega
  obtain ⟨C, hC, k₀, hk₀, hcolors⟩ := hmain r m D hr2 hm hD
  obtain ⟨c, hc⟩ := hcolors P hdegree
  obtain ⟨e, he⟩ := exists_color_complement_upperDensity hrpos c
  have hdensity : UpperDensityAtLeast {n | c n ≠ e} δ := he.mono hδr
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  let k := max k₀ N
  have hk₀k : k₀ ≤ k := Nat.le_max_left _ _
  have hNk : N ≤ k := Nat.le_max_right _ _
  have hk : 2 ≤ k := hk₀.trans hk₀k
  obtain ⟨a, d, ha, hd, hdS, hAP⟩ := hS _ hdensity k hk
  have homit : OmitsColor c a d k := ⟨e, hAP⟩
  refine ⟨d, hd, hdS, ?_⟩
  intro i
  have hsize : C / ε < (k : ℝ) := hN.trans_le (by exact_mod_cast hNk)
  exact (hc a d k ha hd hk₀k homit i).trans_lt
    (polynomial_decay_lt hC hε hk (P i).degree_pos hsize)

/-- The relative count of `A` in `{1,...,N}`. At `N=0` it is zero. -/
def densityRatio (A : Set ℕ) (N : ℕ) : ℝ := by
  classical
  exact ((Finset.Icc 1 N).filter fun n => n ∈ A).card / (N : ℝ)

/-- The usual real upper asymptotic density. -/
def upperDensity (A : Set ℕ) : ℝ :=
  Filter.limsup (densityRatio A) Filter.atTop

theorem densityRatio_nonneg (A : Set ℕ) (N : ℕ) : 0 ≤ densityRatio A N := by
  unfold densityRatio
  positivity

theorem densityRatio_le_one (A : Set ℕ) (N : ℕ) : densityRatio A N ≤ 1 := by
  classical
  have hcount : ((Finset.Icc 1 N).filter fun n => n ∈ A).card ≤ N := by
    calc
      _ ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
      _ = N := by simp [Nat.card_Icc]
  by_cases hN : N = 0
  · simp [densityRatio, hN]
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.pos_of_ne_zero hN)
    apply (div_le_iff₀ hNpos).2
    simpa only [one_mul] using (show
      (((Finset.Icc 1 N).filter fun n => n ∈ A).card : ℝ) ≤ (N : ℝ) by
        exact_mod_cast hcount)

/-- The density predicate used in the theorem is equivalent to the standard
`limsup` inequality; this rules out a change of density notion in translation. -/
theorem upperDensityAtLeast_iff (A : Set ℕ) (δ : ℝ) :
    UpperDensityAtLeast A δ ↔ δ ≤ upperDensity A := by
  classical
  have hbounded : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (densityRatio A) :=
    Filter.isBoundedUnder_of ⟨1, densityRatio_le_one A⟩
  have hlower : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (densityRatio A) :=
    Filter.isBoundedUnder_of ⟨0, densityRatio_nonneg A⟩
  have hcobounded := hlower.isCoboundedUnder_le
  constructor
  · intro hA
    by_contra hnot
    have hlt : upperDensity A < δ := lt_of_not_ge hnot
    let ε := (δ - upperDensity A) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hfreq : ∃ᶠ N in Filter.atTop, δ - ε ≤ densityRatio A N := by
      apply Filter.frequently_atTop.2
      intro N₀
      obtain ⟨N, hN, hpos, hdensity⟩ := hA ε hε N₀
      exact ⟨N, hN, hdensity⟩
    have hlimsup := Filter.le_limsup_of_frequently_le hfreq hbounded
    change δ - ε ≤ upperDensity A at hlimsup
    dsimp [ε] at hlimsup
    linarith
  · intro hA ε hε N₀
    have hlt : δ - ε < upperDensity A := by linarith
    have hfreq := Filter.frequently_lt_of_lt_limsup hcobounded hlt
    obtain ⟨N, hN, hdensity⟩ := Filter.frequently_atTop.1 hfreq (max N₀ 1)
    refine ⟨N, (Nat.le_max_left _ _).trans hN, ?_, hdensity.le⟩
    omega

/-- Theorem 1.8 with the ordinary `limsup` definition of upper density visible
in the Szemeredi-largeness hypothesis. -/
theorem densityLarge_limsup_nilBohrRecurrent (hmain : PolychromaticApproximation)
    {S : Set ℕ} {δ : ℝ} (hδpos : 0 < δ) (hδone : δ < 1)
    (hS : ∀ A : Set ℕ, δ ≤ upperDensity A → ∀ k : ℕ, 2 ≤ k →
      ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
        ∀ j : ℕ, j < k → a + j * d ∈ A) : NilBohrRecurrent S := by
  apply densityLarge_nilBohrRecurrent hmain hδpos hδone
  intro A hA
  exact hS A ((upperDensityAtLeast_iff A δ).1 hA)

end NilBohr
end
end

/-! ## NilBohr.MainTheorem -/

/-!
# The uniform polychromatic approximation theorem

Theorem 1.9 is assembled here without a main-theorem hypothesis. A finite
family is encoded in one matrix, so a single omitted color controls every
expression. Constants are made uniform over all bounded matrix dimensions
before the family (and hence its coefficients) is chosen.
-/

section
noncomputable section

namespace NilBohr.MainTheorem

open Polynomial Matrix WeightedMatrices PolynomialRounding PrincipalIntervals
open MatrixOrbitColoring FamilyEncoding
open scoped BigOperators

/-- Theorem 1.9, with exactly the quantifier order recorded in Definitions. -/
theorem polychromaticApproximation : PolychromaticApproximation := by
  classical
  intro r m D hr hm hD
  let V := m * (D + 1)
  have hmatrix := fun n : Fin (V + 1) =>
    matrix_polynomial_orbit_coloring (n := n.val) V r (by omega : 1 ≤ r)
  choose B hB K hK hcolor using hmatrix
  let C : ℝ := 1 + ∑ n : Fin (V + 1), B n
  have hC : 0 < C := by
    have hs : 0 ≤ ∑ n : Fin (V + 1), B n :=
      Finset.sum_nonneg (fun n _ => (hB n).le)
    dsimp [C]
    linarith
  have hBC : ∀ n, B n ≤ C := by
    intro n
    have hs := Finset.single_le_sum (s := Finset.univ) (f := B)
      (fun j _ => (hB j).le) (Finset.mem_univ n)
    dsimp [C]
    linarith
  obtain ⟨T, hT⟩ := exists_nat_gt (2 * C)
  let k₀ := 2 + T + ∑ n : Fin (V + 1), K n
  have hk₀ : 2 ≤ k₀ := by dsimp [k₀]; omega
  have hKbound : ∀ n, K n ≤ k₀ := by
    intro n
    have hs := Finset.single_le_sum (s := Finset.univ) (f := K)
      (fun j _ => Nat.zero_le (K j)) (Finset.mem_univ n)
    dsimp [k₀]
    omega
  refine ⟨C, hC, k₀, hk₀, ?_⟩
  intro P hP
  obtain ⟨N, hN, a, ha, habound, A, hA, hdA, hblocks⟩ := family_encoding m D P hP
  let n : Fin (V + 1) := ⟨N, by dsimp [V]; omega⟩
  have hweightsD : ∀ i j, i < j → a j - a i ≤ V := by
    intro i j hij
    exact (Nat.sub_le _ _).trans (habound j)
  obtain ⟨coloring, hcoloring⟩ := hcolor n a ha hweightsD A hA hdA
  refine ⟨coloring, ?_⟩
  intro α d k hα hd hk homit
  obtain ⟨γ, E, hγ, hiγ, hE, hprod, hbound⟩ :=
    hcoloring α d k hd ((hKbound n).trans hk) homit
  have hk2 : 2 ≤ k := hk₀.trans hk
  have hhalfsize : C / (1 / 2 : ℝ) < (k : ℝ) := by
    have hTk : T ≤ k := by dsimp [k₀] at hk; omega
    have hTkR : (T : ℝ) ≤ k := by exact_mod_cast hTk
    norm_num
    linarith
  have hboundC : ∀ i j, i < j → |E i j| ≤ C / (k : ℝ) ^ (a j - a i) := by
    intro i j hij
    exact (hbound i j hij).trans
      (div_le_div_of_nonneg_right (hBC n) (pow_nonneg (Nat.cast_nonneg k) _))
  have hsmall : ∀ i j, i < j → |E i j| < 1 / 2 := by
    intro i j hij
    have hw : 0 < a j - a i := Nat.sub_pos_of_lt (ha hij)
    exact (hboundC i j hij).trans_lt
      (polynomial_decay_lt hC (by norm_num) hk2 hw hhalfsize)
  intro v
  obtain ⟨b, hb, hblock, hweight⟩ := hblocks v
  let γ' := restrict b hb γ
  let E' := restrict b hb E
  have hγ' : UnitUpper γ' := unitUpper_restrict b hb γ hγ
  have hiγ' : IntegralMatrix γ' := integral_restrict b hb γ hiγ
  have hband : MatrixDecoding.band ((P v).monomialVector (d : ℝ)) * γ' = E' := by
    have heq := congrArg (restrict b hb) hprod
    rw [restrict_mul b hb _ γ
      (LeadingCoefficientControl.upper_dilate a _ _
        (LeadingCoefficientControl.upper_extract a A hA.1)) hγ.1] at heq
    rw [restrict_dilate_extract_eq b hb a (P v).cumulativeWeights hweight,
      hblock, (P v).dilate_extract_polynomialMatrix] at heq
    exact heq
  have hsmall' : ∀ i : Fin ((P v).extraDepth + 1),
      |E' i.castSucc (Fin.last ((P v).extraDepth + 1))| < 1 / 2 := by
    intro i
    apply hsmall
    exact inclusion_strictMono b hb (Fin.castSucc_lt_last i)
  rw [(P v).decoding_of_integral_correction (d : ℝ) γ' E' hγ' hiγ' hband hsmall']
  have htop : (0 : Fin ((P v).extraDepth + 2)) < Fin.last ((P v).extraDepth + 1) := by
    change 0 < (P v).extraDepth + 1
    omega
  have hbnd := hboundC (inclusion b hb 0)
    (inclusion b hb (Fin.last ((P v).extraDepth + 1)))
    (inclusion_strictMono b hb htop)
  rw [hweight, (P v).top_right_weight] at hbnd
  exact hbnd

end NilBohr.MainTheorem
end
end

/-! ## NilBohr.Theorems -/

/-!
# Main results of Alweiss--Farhangi, arXiv:2610.16605v4

These public statements have no assumed main coloring theorem. They instantiate
the modular deductions in `Consequences.lean` with the proved Theorem 1.9.
`NilBohrRecurrent` is the paper's special-generalized-polynomial formulation;
see Paper.proposition_4_2 for the characterization by pro-nilsystems.
-/

section

namespace NilBohr.Theorems

/-- Theorem 1.9: coefficient-uniform polychromatic approximation, with one
coloring fixed independently of the progression length. -/
theorem polychromaticApproximation : PolychromaticApproximation :=
  MainTheorem.polychromaticApproximation

/-- Theorem 1.7(i): every 2-large set is nil-Bohr recurrent in the arithmetic
sense of Definition 1.6. No main-theorem hypothesis remains. -/
theorem twoLarge_nilBohrRecurrent {S : Set ℕ} (hS : TwoLarge S) :
    NilBohrRecurrent S :=
  NilBohr.twoLarge_nilBohrRecurrent polychromaticApproximation hS

/-- Theorem 1.8: fixed-density Szemeredi-largeness implies nil-Bohr recurrence. -/
theorem densityLarge_nilBohrRecurrent {S : Set ℕ} {δ : ℝ}
    (hδpos : 0 < δ) (hδone : δ < 1) (hS : DensityLarge S δ) :
    NilBohrRecurrent S :=
  NilBohr.densityLarge_nilBohrRecurrent polychromaticApproximation hδpos hδone hS

/-- Theorem 1.8 with the ordinary real `limsup` definition of upper density
visible directly in the hypothesis. -/
theorem densityLarge_limsup_nilBohrRecurrent {S : Set ℕ} {δ : ℝ}
    (hδpos : 0 < δ) (hδone : δ < 1)
    (hS : ∀ A : Set ℕ, δ ≤ upperDensity A → ∀ k : ℕ, 2 ≤ k →
      ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
        ∀ j : ℕ, j < k → a + j * d ∈ A) : NilBohrRecurrent S :=
  NilBohr.densityLarge_limsup_nilBohrRecurrent
    polychromaticApproximation hδpos hδone hS

/-- Lemma 5.1: the approximation constant can be prescribed arbitrarily,
while the progression threshold remains uniform in the real coefficients. -/
theorem constant_bootstrap : ArbitrarilySmallPolychromaticApproximation :=
  NilBohr.constant_bootstrap polychromaticApproximation

/-- Corollary 1.11: restricting the common difference to the shrinking
special-polynomial neighborhood changes the finite extremal number by at
most a factor `1+ε`, uniformly in the coefficients and finite ambient set. -/
theorem szemeredi_number_comparison
    (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c)
    (m D : ℕ) (hm : 0 < m) (hD : 0 < D) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ P : Fin m → SpecialGP, (∀ i, (P i).degree ≤ D) →
        ∀ k : ℕ, k₀ ≤ k → ∀ Ω : Finset ℕ,
          extremalNumber Ω k ≤
            restrictedExtremalNumber Ω (approximationNeighborhood P c k) k ∧
          (restrictedExtremalNumber Ω (approximationNeighborhood P c k) k : ℝ) ≤
            (1 + ε) * (extremalNumber Ω k : ℝ) :=
  NilBohr.szemeredi_number_comparison polychromaticApproximation ε c hε hc m D hm hD

end NilBohr.Theorems
end

/-! ## NilBohr.NeighborhoodConsequences -/

/-!
# Fixed and shrinking nil-Bohr neighborhoods

Monotonicity of the shrinking neighborhoods and the fixed-neighborhood
extremal-number conclusion stated in the abstract.
-/

section
noncomputable section

namespace NilBohr

def specialNeighborhood {m : ℕ} (P : Fin m → SpecialGP) (ρ : ℝ) : Set ℕ :=
  {d | 0 < d ∧ ∀ i, integerDistance ((P i).eval (d : ℝ)) < ρ}

/-- More allowed differences impose a stronger progression-free condition. -/
theorem restrictedExtremalNumber_antitone (Ω : Finset ℕ) (k : ℕ)
    {B B' : Set ℕ} (hBB' : B ⊆ B') :
    restrictedExtremalNumber Ω B' k ≤ restrictedExtremalNumber Ω B k := by
  classical
  apply Finset.sup_le
  intro A hA
  obtain ⟨hsub, hfree⟩ := Finset.mem_filter.mp hA
  apply card_le_restrictedExtremalNumber (Finset.mem_powerset.mp hsub)
  intro a d ha hd hdB hAP
  exact hfree a d ha hd (hBB' hdB) hAP

/-- The neighborhoods in Corollary 1.11 shrink with the progression length. -/
theorem approximationNeighborhood_antitone {m : ℕ} (P : Fin m → SpecialGP)
    (c : ℝ) (hc : 0 ≤ c) {k l : ℕ} (hk : 0 < k) (hkl : k ≤ l) :
    approximationNeighborhood P c l ⊆ approximationNeighborhood P c k := by
  intro d hd
  refine ⟨hd.1, ?_⟩
  intro i
  apply (hd.2 i).trans
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  apply div_le_div_of_nonneg_left hc (pow_pos hkR _)
  exact pow_le_pow_left₀ hkR.le (by exact_mod_cast hkl) _

theorem approximationNeighborhood_subset_fixed {m : ℕ} (P : Fin m → SpecialGP)
    (ρ : ℝ) (hρ : 0 < ρ) {k : ℕ} (hk : 1 ≤ k) :
    approximationNeighborhood P (ρ / 2) k ⊆ specialNeighborhood P ρ := by
  intro d hd
  refine ⟨hd.1, ?_⟩
  intro i
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (1 : ℝ) ≤ (k : ℝ) ^ (P i).degree := one_le_pow₀ hkR
  have hdiv : (ρ / 2) / (k : ℝ) ^ (P i).degree ≤ ρ / 2 :=
    div_le_self (by linarith) hp
  exact (hd.2 i).trans_lt (hdiv.trans_lt (by linarith))

/-- Restricting differences to a fixed nil-Bohr neighborhood changes the
finite extremal number by at most `1+ε` for sufficiently large lengths.
The threshold depends only on the radius, degrees, and family size. -/
theorem fixed_neighborhood_szemeredi_comparison
    (ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ)
    (m D : ℕ) (hm : 0 < m) (hD : 0 < D) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ P : Fin m → SpecialGP, (∀ i, (P i).degree ≤ D) →
        ∀ k : ℕ, k₀ ≤ k → ∀ Ω : Finset ℕ,
          extremalNumber Ω k ≤ restrictedExtremalNumber Ω (specialNeighborhood P ρ) k ∧
          (restrictedExtremalNumber Ω (specialNeighborhood P ρ) k : ℝ) ≤
            (1 + ε) * (extremalNumber Ω k : ℝ) := by
  obtain ⟨k₀, hk₀, hcomp⟩ :=
    Theorems.szemeredi_number_comparison ε (ρ / 2) hε (by linarith) m D hm hD
  refine ⟨k₀, hk₀, ?_⟩
  intro P hP k hk Ω
  refine ⟨extremalNumber_le_restricted Ω _ k, ?_⟩
  have hsub := approximationNeighborhood_subset_fixed P ρ hρ (by omega : 1 ≤ k)
  have hmono := restrictedExtremalNumber_antitone Ω k hsub
  have hmonoR : (restrictedExtremalNumber Ω (specialNeighborhood P ρ) k : ℝ) ≤
      restrictedExtremalNumber Ω (approximationNeighborhood P (ρ / 2) k) k := by
    exact_mod_cast hmono
  exact hmonoR.trans (hcomp P hP k hk Ω).2

end NilBohr
end
end

/-! ## NilBohr.TopologicalReturnTimes -/

/-!
# The topological deduction after Theorem 4.1

The deduction here works for arbitrary systems with special return neighborhoods.
Theorem 4.1 supplies this property for minimal Lie nilsystems in Paper.lean.
No continuity or nilpotence assumption is needed for the deduction itself.
-/

section

namespace NilBohr.TopologicalReturnTimes

variable {X : Type*} [TopologicalSpace X]

/-- Positive return times of a point under iteration of a map. -/
def returnTimes (T : X → X) (x : X) (U : Set X) : Set ℕ :=
  {n | 0 < n ∧ (T^[n]) x ∈ U}

/-- The local conclusion supplied by the Theorem 4.1 in the paper.
It remains an explicit hypothesis for the generic topological deduction. -/
def HasSpecialReturnNeighborhoods (T : X → X) (x : X) : Prop :=
  ∀ V : Set X, IsOpen V → x ∈ V →
    ∃ m : ℕ, 0 < m ∧ ∃ P : Fin m → SpecialGP,
      ∃ ρ : ℝ, 0 < ρ ∧ specialNeighborhood P ρ ⊆ returnTimes T x V

/-- If returns to neighborhoods of `x` contain special-polynomial
neighborhoods, nil-Bohr recurrent return times to `U` force `x` into its
closure. The local neighborhood characterization is a visible hypothesis. -/
theorem mem_closure_of_nilBohrRecurrent_returnTimes
    (T : X → X) (x : X) (hreturn : HasSpecialReturnNeighborhoods T x)
    (U : Set X) (hrec : NilBohrRecurrent (returnTimes T x U)) :
    x ∈ closure U := by
  by_contra hx
  obtain ⟨m, hm, P, ρ, hρ, hsub⟩ :=
    hreturn (closure U)ᶜ isClosed_closure.isOpen_compl hx
  obtain ⟨d, hd, hdU, happrox⟩ := hrec m hm P ρ hρ
  have hdV : d ∈ returnTimes T x (closure U)ᶜ := hsub ⟨hd, happrox⟩
  exact hdV.2 (subset_closure hdU.2)

/-- The deduction after Theorem 4.1: away from the closure of the target,
the positive return-time set cannot be 2-large. This does not claim to prove
the nilmanifold return-neighborhood characterization. -/
theorem not_twoLarge_returnTimes_of_not_mem_closure
    (T : X → X) (x : X) (hreturn : HasSpecialReturnNeighborhoods T x)
    (U : Set X) (hx : x ∉ closure U) :
    ¬ TwoLarge (returnTimes T x U) := by
  intro hlarge
  exact hx (mem_closure_of_nilBohrRecurrent_returnTimes T x hreturn U
    (Theorems.twoLarge_nilBohrRecurrent hlarge))

end NilBohr.TopologicalReturnTimes
end

/-! ## NilBohr.SimultaneousReturns -/

/-!
# Arithmetic return neighborhoods and finite families of multiples

The finite-stage return-neighborhood theorem implies the multiple-return
conclusion directly. Dilating the argument of a special generalized polynomial
changes the coefficient at every level of the expression. Taking the family of
all these dilates reduces the desired simultaneous returns to Definition 1.6.
-/

section
noncomputable section

namespace NilBohr

/-- Substitute q·t for t throughout a special generalized polynomial. -/
def SpecialGP.dilateInput (q : ℝ) : SpecialGP → SpecialGP
  | .atom a w hw => .atom (a * q ^ w) w hw
  | .nest a w hw Q => .nest (a * q ^ w) w hw (Q.dilateInput q)

theorem SpecialGP.eval_dilateInput (q t : ℝ) (P : SpecialGP) :
    (P.dilateInput q).eval t = P.eval (q * t) := by
  induction P with
  | atom a w hw => simp only [dilateInput, eval, mul_pow, mul_assoc]
  | nest a w hw Q ih => simp only [dilateInput, eval, ih, mul_pow, mul_assoc]

/-- Simultaneous positive multiples in a fixed arithmetic neighborhood. -/
theorem NilBohrRecurrent.simultaneous {S : Set ℕ} (hs : NilBohrRecurrent S)
    {m : ℕ} (hm : 0 < m) (P : Fin m → SpecialGP) {ε : ℝ} (hε : 0 < ε) (ℓ : ℕ) :
    ∃ d ∈ S, 0 < d ∧ ∀ j : ℕ, 0 < j → j ≤ ℓ → j * d ∈ specialNeighborhood P ε := by
  let e : Fin m × Fin (ℓ + 1) ≃ Fin (m * (ℓ + 1)) := finProdFinEquiv
  let Q : Fin (m * (ℓ + 1)) → SpecialGP := fun i =>
    (P (e.symm i).1).dilateInput ((e.symm i).2.val : ℝ)
  obtain ⟨d, hd, hS, hQ⟩ := hs _ (Nat.mul_pos hm (Nat.succ_pos ℓ)) Q ε hε
  refine ⟨d, hS, hd, ?_⟩
  intro j hj hjℓ
  refine ⟨Nat.mul_pos hj hd, fun i => ?_⟩
  simpa only [Q, Equiv.symm_apply_apply, SpecialGP.eval_dilateInput, Nat.cast_mul] using
    hQ (e (i, ⟨j, Nat.lt_succ_of_le hjℓ⟩))

namespace NilSystems

open ProLimits TopologicalReturnTimes TopologicalSpace

/-- The precise return-neighborhood property of Theorem 4.1 for a class K. -/
def Theorem41 (K : SystemClass) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [Nonempty X] (T : X ≃ₜ X), K X T → ForwardMinimal T →
    ∀ x : X, HasSpecialReturnNeighborhoods T x

variable {K : SystemClass} {S : Set ℕ}

/-- The dual characterization by recurrence. In the reverse implication,
apply pointwise recurrence to the complement of a return set. -/
theorem theorem41_iff :
    Theorem41 K ↔ (∀ S : Set ℕ, NilBohrRecurrent S → Pointwise K S) := by
  constructor
  · intro h S hs X _ _ _ _ T hK hT x U hU hx
    obtain ⟨m, hm, P, ε, hε, hsub⟩ := h X T hK hT x U hU hx
    obtain ⟨d, hd, hdS, hP⟩ := hs m hm P ε hε
    exact ⟨d, hdS, hsub ⟨hd, hP⟩⟩
  · intro h X _ _ _ _ T hK hT x U hU hx
    let A := returnTimes T x U
    have hnot : ¬ NilBohrRecurrent Aᶜ := by
      intro hs
      obtain ⟨d, hd, hp, hdU⟩ := h _ hs X T hK hT x U hU hx
      exact hd ⟨hp, hdU⟩
    by_contra hn
    apply hnot
    intro m hm P ε hε
    have hf : ¬ specialNeighborhood P ε ⊆ A :=
      fun hsub => hn ⟨m, hm, P, ε, hε, hsub⟩
    obtain ⟨d, hd, hA⟩ := Set.not_subset.mp hf
    exact ⟨d, hd.1, hA, hd.2⟩

/-- A single return-neighborhood theorem suffices for every multiple return,
without any further input from a theorem comparing the two kinds of recurrence. -/
theorem multiple_of_theorem41 (h : Theorem41 K) (hs : NilBohrRecurrent S) :
    Multiple K S := by
  intro X _ _ _ _ T hK hT U hU hne ℓ _
  obtain ⟨x, hx⟩ := hne
  obtain ⟨m, hm, P, ε, hε, hsub⟩ := h X T hK hT x U hU hx
  obtain ⟨d, hdS, hd, hP⟩ := hs.simultaneous hm P hε ℓ
  refine ⟨d, hdS, hd, x, ?_⟩
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · simpa using hx
  · exact (hsub (hP j hpos hj)).2

/-- Positive multiples recurrence passes to all inverse limits of K-systems. -/
theorem pro_multiple_of_theorem41 (h : Theorem41 K) (hs : NilBohrRecurrent S) :
    Multiple (IsPro K) S :=
  multiple_iff.mpr (multiple_of_theorem41 h hs)

/-- The arithmetic neighborhood conclusion itself persists on inverse limits. -/
theorem pro_theorem41_iff : Theorem41 (IsPro K) ↔ Theorem41 K := by
  rw [theorem41_iff, theorem41_iff]
  simp only [pointwise_iff]

end NilSystems
end NilBohr
end
end

/-! ## NilBohr.NilSystems -/

/-!
# The nilsystem class in Section 4

The class consists of systems conjugate to left translations on compact
quotients by discrete subgroups of finite-dimensional nilpotent real Lie
groups. Connectedness and simple connectedness are not imposed. See Paper.lean for the specialization of the general implications proved here.
-/

section
noncomputable section

namespace NilBohr.NilSystems

open ProLimits TopologicalReturnTimes TopologicalSpace
open scoped Manifold ContDiff

/-- A finite-dimensional nilpotent real Lie group with a discrete cocompact
subgroup and a translating element. No normality of the subgroup is needed. -/
structure Nilrotation where
  E : Type
  [norm : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [dimension : FiniteDimensional ℝ E]
  G : Type
  [group : Group G]
  [top : TopologicalSpace G]
  [hausdorff : T2Space G]
  [secondCountable : SecondCountableTopology G]
  [charts : ChartedSpace E G]
  [lie : LieGroup 𝓘(ℝ, E) ∞ G]
  [nilpotent : Group.IsNilpotent G]
  Γ : Subgroup G
  [discrete : DiscreteTopology Γ]
  [cocompact : CompactSpace (G ⧸ Γ)]
  g : G

attribute [instance] Nilrotation.norm Nilrotation.space Nilrotation.dimension
  Nilrotation.group Nilrotation.top Nilrotation.hausdorff Nilrotation.secondCountable
  Nilrotation.charts Nilrotation.lie Nilrotation.nilpotent Nilrotation.discrete
  Nilrotation.cocompact

/-- Nilsystems of arbitrary finite nilpotency class, up to conjugacy. -/
def IsNil : SystemClass := fun X _ T =>
  ∃ M : Nilrotation, ∃ e : X ≃ₜ (M.G ⧸ M.Γ), ∀ x, e (T x) = M.g • e x

/-- The return-neighborhood statement for actual nilrotations is equivalent
to the indicated implication for all arithmetically recurrent sets. -/
theorem nil_return_duality :
    Theorem41 IsNil ↔ (∀ S : Set ℕ, NilBohrRecurrent S → Pointwise IsNil S) :=
  theorem41_iff

/-- The finite-stage reverse characterizations may be given by local witnesses.
Each arithmetic neighborhood contains a point return set and a multiple return
set, possibly in different minimal systems. -/
def HasPointModels (K : SystemClass) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ P : Fin m → SpecialGP, ∀ ε : ℝ, 0 < ε →
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : MetrizableSpace X) (_ : Nonempty X) (T : X ≃ₜ X),
      K X T ∧ ForwardMinimal T ∧ ∃ (x : X) (U : Set X),
        IsOpen U ∧ x ∈ U ∧ returnTimes T x U ⊆ specialNeighborhood P ε

/-- Local multiple-return models for arithmetic neighborhoods. -/
def HasMultipleModels (K : SystemClass) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ P : Fin m → SpecialGP, ∀ ε : ℝ, 0 < ε →
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : MetrizableSpace X) (_ : Nonempty X) (T : X ≃ₜ X),
      K X T ∧ ForwardMinimal T ∧ ∃ (U : Set X) (ℓ : ℕ),
        IsOpen U ∧ U.Nonempty ∧ 0 < ℓ ∧ multipleReturns T U ℓ ⊆ specialNeighborhood P ε

variable {K : SystemClass} {S : Set ℕ}

/-- Reverse implication from a single-stage point model of each arithmetic test. -/
theorem arithmetic_of_pointwise (models : HasPointModels K) (hr : Pointwise K S) :
    NilBohrRecurrent S := by
  intro m hm P ε hε
  obtain ⟨X, t, c, b, n, T, hK, hT, x, U, hU, hx, hsub⟩ := models m hm P ε hε
  obtain ⟨d, hdS, hd, hdU⟩ := hr X T hK hT x U hU hx
  exact ⟨d, hd, hdS, (hsub ⟨hd, hdU⟩).2⟩

/-- Reverse implication from a single-stage multiple model of each arithmetic test. -/
theorem arithmetic_of_multiple (models : HasMultipleModels K) (hr : Multiple K S) :
    NilBohrRecurrent S := by
  intro m hm P ε hε
  obtain ⟨X, t, c, b, n, T, hK, hT, U, ℓ, hU, hx, hℓ, hsub⟩ := models m hm P ε hε
  obtain ⟨d, hdS, hdU⟩ := hr X T hK hT U hU hx ℓ hℓ
  exact ⟨d, hdU.1, hdS, (hsub hdU).2⟩

/-- Proposition 4.2 for Lie nilsystems, conditional on the three indicated
finite-stage neighborhood theorems. -/
theorem nil_proposition_4_2 (h41 : Theorem41 IsNil) (hp : HasPointModels IsNil)
    (hm : HasMultipleModels IsNil) (S : Set ℕ) :
    (NilBohrRecurrent S ↔ Pointwise (IsPro IsNil) S) ∧
    (Pointwise (IsPro IsNil) S ↔ Multiple (IsPro IsNil) S) := by
  have hp' : NilBohrRecurrent S ↔ Pointwise IsNil S :=
    ⟨theorem41_iff.mp h41 S, arithmetic_of_pointwise hp⟩
  have hm' : NilBohrRecurrent S ↔ Multiple IsNil S :=
    ⟨multiple_of_theorem41 h41, arithmetic_of_multiple hm⟩
  exact proposition_4_2 hp' (hp'.symm.trans hm')

end NilBohr.NilSystems
end
end

/-! ## NilBohr.ArithmeticFilter -/

/-!
# Simultaneous approximation of integral rounding expressions

A set belongs to the arithmetic filter exactly when it contains a basic
special-generalized-polynomial neighborhood of zero. The integer corrections
used below are finite signed sums of constants and rounded special generalized
polynomials. Multiplication by an ordinary polynomial with zero constant term
can be rounded back into that class with an error tending to zero along the
filter.
-/

section
noncomputable section

namespace NilBohr.Arithmetic

open Filter Polynomial
open scoped Topology

/-- The filter generated by simultaneous approximation conditions of Definition 1.6. -/
def arithmeticFilter : Filter ℕ where
  sets := {U | ∃ m : ℕ, 0 < m ∧ ∃ P : Fin m → SpecialGP,
    ∃ ε : ℝ, 0 < ε ∧ specialNeighborhood P ε ⊆ U}
  univ_sets := ⟨1, by decide, fun _ => .atom 0 1 (by decide), 1, one_pos, Set.subset_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨m, hm, P, ε, hε, hsub⟩ h
    exact ⟨m, hm, P, ε, hε, hsub.trans h⟩
  inter_sets := by
    rintro _ _ ⟨m, hm, P, ε, hε, hp⟩ ⟨n, _, Q, δ, hδ, hq⟩
    let e : Fin m ⊕ Fin n ≃ Fin (m+n) := finSumFinEquiv
    let R : Fin (m+n) → SpecialGP := fun i => Sum.elim P Q (e.symm i)
    refine ⟨m+n, by omega, R, min ε δ, lt_min hε hδ, ?_⟩
    intro d hd
    refine ⟨hp ⟨hd.1, fun i => ?_⟩, hq ⟨hd.1, fun i => ?_⟩⟩
    · simpa only [R, Equiv.symm_apply_apply, Sum.elim_inl] using
        (lt_min_iff.mp (hd.2 (e (.inl i)))).1
    · simpa only [R, Equiv.symm_apply_apply, Sum.elim_inr] using
        (lt_min_iff.mp (hd.2 (e (.inr i)))).2

theorem mem_arithmeticFilter {U : Set ℕ} :
    U ∈ arithmeticFilter ↔ ∃ m : ℕ, 0 < m ∧ ∃ P : Fin m → SpecialGP,
      ∃ ε : ℝ, 0 < ε ∧ specialNeighborhood P ε ⊆ U := Iff.rfl

theorem eventually_pos : ∀ᶠ d in arithmeticFilter, 0 < d :=
  mem_arithmeticFilter.mpr ⟨1, by decide, fun _ => .atom 0 1 (by decide),
    1, one_pos, fun _ h => h.1⟩

/-- Continuity of the orbit map at zero for the arithmetic filter gives
the neighborhood containment in Theorem 4.1. -/
theorem hasSpecialReturnNeighborhoods_of_tendsto {X : Type*} [TopologicalSpace X]
    {T : X → X} {x : X}
    (h : Tendsto (fun d => T^[d] x) arithmeticFilter (𝓝 x)) :
    TopologicalReturnTimes.HasSpecialReturnNeighborhoods T x := by
  intro U hU hx
  exact mem_arithmeticFilter.mp (eventually_pos.and (h.eventually (hU.eventually_mem hx)))

/-- Each signed residual tends to zero by a single coordinate test. -/
theorem special_residual (P : SpecialGP) :
    Tendsto (fun d : ℕ => P.eval d - (round (P.eval d) : ℝ)) arithmeticFilter (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  apply mem_arithmeticFilter.mpr
  refine ⟨1, by decide, fun _ => P, ε, hε, ?_⟩
  intro d hd
  simpa only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, integerDistance] using hd.2 0

/-- Finite signed sums of rounded special expressions and the constant one. -/
inductive Span : (ℕ → ℝ) → Prop where
  | zero : Span (fun _ => 0)
  | one : Span (fun _ => 1)
  | rounded (P : SpecialGP) : Span (fun d => (round (P.eval d) : ℝ))
  | add {x y : ℕ → ℝ} (hx : Span x) (hy : Span y) : Span (fun d => x d + y d)
  | neg {x : ℕ → ℝ} (hx : Span x) : Span (fun d => - x d)

theorem Span.integral {x : ℕ → ℝ} (hx : Span x) (d : ℕ) : ∃ z : ℤ, (z : ℝ) = x d := by
  induction hx with
  | zero => exact ⟨0, Int.cast_zero⟩
  | one => exact ⟨1, Int.cast_one⟩
  | rounded P => exact ⟨_, rfl⟩
  | add _ _ ih ik =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ik
    exact ⟨a + b, by rw [Int.cast_add, ha, hb]⟩
  | neg _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨-a, by rw [Int.cast_neg, ha]⟩

/-- A real sequence with a small error after adding a member of the span. -/
def Correctable (x : ℕ → ℝ) : Prop :=
  ∃ z : ℕ → ℝ, Span z ∧ Tendsto (fun d => x d + z d) arithmeticFilter (𝓝 0)

namespace Correctable

theorem zero : Correctable (fun _ => 0) :=
  ⟨_, .zero, by simp only [add_zero]; exact tendsto_const_nhds⟩

theorem add {x y : ℕ → ℝ} (hx : Correctable x) (hy : Correctable y) :
    Correctable (fun d => x d + y d) := by
  obtain ⟨z, hz, ht⟩ := hx
  obtain ⟨w, hw, hu⟩ := hy
  refine ⟨_, hz.add hw, ?_⟩
  simpa only [add_add_add_comm (x _) (z _) (y _) (w _), add_zero] using ht.add hu

theorem neg {x : ℕ → ℝ} (hx : Correctable x) :
    Correctable (fun d => -x d) := by
  obtain ⟨z, hz, ht⟩ := hx
  refine ⟨_, hz.neg, ?_⟩
  simpa only [neg_add, neg_zero] using ht.neg

theorem sum {ι : Type*} (s : Finset ι) (x : ι → ℕ → ℝ)
    (hx : ∀ i ∈ s, Correctable (x i)) :
    Correctable (fun d => ∑ i ∈ s, x i d) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hx i (Finset.mem_insert_self _ _)).add
      (ih fun k hk => hx k (Finset.mem_insert_of_mem hk))

theorem eval (P : SpecialGP) : Correctable (fun d => P.eval d) := by
  refine ⟨_, (Span.rounded P).neg, ?_⟩
  simpa only [sub_eq_add_neg] using special_residual P

theorem monomial_mul_span (a : ℝ) (w : ℕ) (hw : 0 < w) {z : ℕ → ℝ} (hz : Span z) :
    Correctable (fun d => a * (d : ℝ) ^ w * z d) := by
  induction hz with
  | zero => simpa only [mul_zero] using zero
  | one => simpa only [mul_one, SpecialGP.eval] using eval (.atom a w hw)
  | rounded P => exact eval (.nest a w hw P)
  | add _ _ ih ik => simpa only [mul_add] using ih.add ik
  | neg _ ih => simpa only [mul_neg] using ih.neg

theorem polynomial_mul_span (p : ℝ[X]) (hp : p.eval 0 = 0)
    {z : ℕ → ℝ} (hz : Span z) :
    Correctable (fun d => p.eval (d : ℝ) * z d) := by
  have hc : p.coeff 0 = 0 := (Polynomial.coeff_zero_eq_eval_zero p).trans hp
  simp only [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply sum _ (fun i d => p.coeff i * (d : ℝ) ^ i * z d)
  intro i _
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [hc, zero_mul]
    exact zero
  · exact monomial_mul_span _ _ hi hz

end Correctable

end NilBohr.Arithmetic
end
end

/-! ## NilBohr.WeightedInverse -/

/-!
# Inversion in the weighted polynomial class (Lemma 3.1)

The inverse is the finite geometric series in `1-A`. Strict upper triangularity
proves its termination; every summand obeys the original weighted degree bound.
Thus the inverse is polynomial, not merely a matrix of rational functions.
-/

section
noncomputable section

namespace NilBohr.WeightedInverse

open Polynomial Matrix WeightedMatrices PolynomialRounding
open scoped BigOperators

variable {n : ℕ}

theorem strict_upper_pow_vanishes {R : Type*} [Semiring R]
    (N : Matrix (Fin n) (Fin n) R) (hN : ∀ i j, j ≤ i → N i j = 0)
    (k : ℕ) : ∀ i j, j.val < i.val + k → (N ^ k) i j = 0 := by
  induction k with
  | zero =>
    intro i j hij
    have hne : i ≠ j := by intro heq; subst j; omega
    simp [hne]
  | succ k ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l hl
    by_cases hli : l.val < i.val + k
    · rw [ih i l hli, zero_mul]
    · have hjl : j ≤ l := by change j.val ≤ l.val; omega
      rw [hN l j hjl, mul_zero]

theorem strict_upper_pow_dimension_eq_zero {R : Type*} [Semiring R]
    (N : Matrix (Fin n) (Fin n) R) (hN : ∀ i j, j ≤ i → N i j = 0) :
    N ^ n = 0 := by
  ext i j
  exact strict_upper_pow_vanishes N hN n i j (by have := j.isLt; omega)

theorem upper_pow {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (hA : Upper A) (k : ℕ) : Upper (A ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using (unitUpper_one (R := R) (n := n)).1
  | succ k ih =>
    rw [pow_succ]
    exact upper_mul _ _ ih hA

theorem degreeBound_pow (a : Fin n → ℕ) (ha : Monotone a)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : Upper A) (hdA : DegreeBound a A)
    (k : ℕ) : DegreeBound a (A ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using degreeBound_one a
  | succ k ih =>
    rw [pow_succ]
    exact degreeBound_mul a ha _ _ (upper_pow A hA k) hA ih hdA

def inverseSeries {R : Type*} [Ring R] (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R := ∑ k ∈ Finset.range n, (1 - A) ^ k

theorem one_sub_strictUpper {R : Type*} [Ring R]
    (A : Matrix (Fin n) (Fin n) R) (hA : UnitUpper A) :
    ∀ i j, j ≤ i → (1 - A) i j = 0 := by
  intro i j hji
  rcases lt_or_eq_of_le hji with hlt | rfl
  · simp [hA.1 i j hlt, ne_of_gt hlt]
  · simp [hA.2 j]

theorem inverseSeries_mul {R : Type*} [Ring R]
    (A : Matrix (Fin n) (Fin n) R) (hA : UnitUpper A) :
    inverseSeries A * A = 1 := by
  have hz := strict_upper_pow_dimension_eq_zero (1 - A) (one_sub_strictUpper A hA)
  have hg := geom_sum_mul_neg (1 - A) n
  simpa only [inverseSeries, sub_sub_cancel, hz, sub_zero] using hg

theorem mul_inverseSeries {R : Type*} [Ring R]
    (A : Matrix (Fin n) (Fin n) R) (hA : UnitUpper A) :
    A * inverseSeries A = 1 := by
  have hz := strict_upper_pow_dimension_eq_zero (1 - A) (one_sub_strictUpper A hA)
  have hg := mul_neg_geom_sum (1 - A) n
  simpa only [inverseSeries, sub_sub_cancel, hz, sub_zero] using hg

theorem inverseSeries_unitUpper {R : Type*} [Ring R]
    (A : Matrix (Fin n) (Fin n) R) (hA : UnitUpper A) : UnitUpper (inverseSeries A) := by
  have hN := one_sub_strictUpper A hA
  constructor
  · intro i j hji
    simp only [inverseSeries, Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro k hk
    exact strict_upper_pow_vanishes _ hN k i j (by change j.val < i.val at hji; omega)
  · intro i
    have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
    simp only [inverseSeries, Matrix.sum_apply]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k hk hk0
      exact strict_upper_pow_vanishes _ hN k i i (by omega)
    · simp [Finset.mem_range, hn]

theorem inverseSeries_degreeBound (a : Fin n → ℕ) (ha : Monotone a)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : UnitUpper A) (hdA : DegreeBound a A) :
    DegreeBound a (inverseSeries A) := by
  have hN : Upper (1 - A) := fun i j hij => one_sub_strictUpper A hA i j hij.le
  have hdN : DegreeBound a (1 - A) := by
    intro i j
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (degreeBound_one a i j) (hdA i j))
  intro i j
  simp only [inverseSeries, Matrix.sum_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  exact degreeBound_pow a ha (1 - A) hN hdN k i j

/-- Full inverse closure in Lemma 3.1, with both inverse identities. -/
theorem polynomial_inverse_closed (a : Fin n → ℕ) (ha : Monotone a)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : UnitUpper A) (hdA : DegreeBound a A) :
    ∃ C : Matrix (Fin n) (Fin n) ℝ[X],
      UnitUpper C ∧ DegreeBound a C ∧ A * C = 1 ∧ C * A = 1 :=
  ⟨inverseSeries A, inverseSeries_unitUpper A hA, inverseSeries_degreeBound a ha A hA hdA,
    mul_inverseSeries A hA, inverseSeries_mul A hA⟩

/-- Extraction respects the two inverse identities as well as multiplication. -/
theorem extract_inverseSeries (a : Fin n → ℕ) (ha : Monotone a)
    (A : Matrix (Fin n) (Fin n) ℝ[X]) (hA : UnitUpper A) (hdA : DegreeBound a A) :
    extract a A * extract a (inverseSeries A) = 1 ∧
      extract a (inverseSeries A) * extract a A = 1 := by
  have hC := inverseSeries_unitUpper A hA
  have hdC := inverseSeries_degreeBound a ha A hA hdA
  have he : extract a (1 : Matrix (Fin n) (Fin n) ℝ[X]) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [extract]
    · simp [extract, hij]
  constructor
  · rw [← extract_mul a ha A _ hA.1 hC.1 hdA hdC, mul_inverseSeries A hA, he]
  · rw [← extract_mul a ha _ A hC.1 hA.1 hdC hdA, inverseSeries_mul A hA, he]

end NilBohr.WeightedInverse
end
end

/-! ## NilBohr.TriangularReturns -/

/-!
# Polynomial returns on the unitriangular quotient

Right multiplication by a matrix of integer corrections reduces an arbitrary
polynomial unitriangular orbit based at the identity to an orbit converging
to the identity along the arithmetic filter. This proves the neighborhood
containment directly for continuous observables on the quotient. Neither
minimality nor the general nilsystem characterization is used.
-/

section
noncomputable section

namespace NilBohr.TriangularReturns

open Arithmetic WeightedMatrices PolynomialRounding SizeFunction WeightedInverse
open Filter Polynomial Matrix
open scoped Topology

variable {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Each scalar entry has a polynomial expression on the nonnegative integers. -/
def PolynomialEntries (A : ℕ → Mat n) : Prop :=
  ∀ i j, ∃ p : ℝ[X], ∀ d : ℕ, A d i j = p.eval (d : ℝ)

/-- The off-diagonal contribution of a row can be corrected using only
the previously available rounded special expressions. -/
theorem row_correctable {A C : ℕ → Mat n} (hA : PolynomialEntries A)
    (h0 : A 0 = 1) (hC : ∀ i j, Span (fun d => C d i j)) (i j : Fin n) :
    Correctable (fun d => (A d * C d) i j - C d i j) := by
  have heq : (fun d => (A d * C d) i j - C d i j) =
      (fun d => ∑ k, (A d i k - (1 : Mat n) i k) * C d k j) := by
    funext d
    change _ = ((A d - 1) * C d) i j
    rw [sub_mul, one_mul, Matrix.sub_apply]
  rw [heq]
  apply Correctable.sum _ (fun k d => (A d i k - (1 : Mat n) i k) * C d k j)
  intro k _
  obtain ⟨p, hp⟩ := hA i k
  have hp0 : p.eval 0 = (1 : Mat n) i k := by
    simpa only [h0, Nat.cast_zero] using (hp 0).symm
  have hz : (p - Polynomial.C ((1 : Mat n) i k)).eval 0 = 0 := by
    simp only [eval_sub, eval_C, hp0, sub_self]
  simpa only [hp, eval_sub, eval_C] using
    Correctable.polynomial_mul_span _ hz (hC k j)

/-- A single global sequence of integral right corrections works for every
entry. The induction runs from the bottom row to the top row. -/
theorem exists_corrections {A : ℕ → Mat n} (hA : PolynomialEntries A)
    (hu : ∀ d, UnitUpper (A d)) (h0 : A 0 = 1) :
    ∃ C : ℕ → Mat n, (∀ d, UnitUpper (C d)) ∧ (∀ d, IntegralMatrix (C d)) ∧
      Tendsto (fun d => A d * C d) arithmeticFilter (𝓝 1) := by
  have stage : ∀ g : ℕ, ∃ C : ℕ → Mat n, (∀ d, UnitUpper (C d)) ∧
      (∀ i j, Span (fun d => C d i j)) ∧
      ∀ i j : Fin n, n ≤ i.val + g → i < j →
        Tendsto (fun d => (A d * C d) i j) arithmeticFilter (𝓝 0) := by
    intro g
    induction g with
    | zero =>
      refine ⟨fun _ => 1, fun _ => unitUpper_one, ?_, ?_⟩
      · intro i j
        by_cases h : i = j
        · simp only [Matrix.one_apply, ite_eq_left h]
          exact .one
        · simp only [Matrix.one_apply, ite_eq_right h]
          exact .zero
      · intro i j hi
        have := i.isLt
        omega
    | succ g ih =>
      obtain ⟨C, hc, hs, ht⟩ := ih
      have hex : ∀ i j : Fin n, ∃ z : ℕ → ℝ, Span z ∧
          Tendsto (fun d => ((A d * C d) i j - C d i j) + z d)
            arithmeticFilter (𝓝 0) := fun i j => row_correctable hA h0 hs i j
      choose z hz hconv using hex
      let D : ℕ → Mat n := fun d i j =>
        if i.val + (g+1) = n ∧ i < j then z i j d else C d i j
      refine ⟨D, ?_, ?_, ?_⟩
      · intro d
        constructor
        · intro i j hji
          simpa only [D, ite_eq_right (show ¬ (i.val + (g+1) = n ∧ i < j)
            from fun h => lt_asymm h.2 hji)] using (hc d).1 i j hji
        · intro i
          simp [D, (hc d).2 i]
      · intro i j
        by_cases h : i.val + (g+1) = n ∧ i < j
        · simp only [D, ite_eq_left h]
          exact hz i j
        · simp only [D, ite_eq_right h]
          exact hs i j
      · intro i j hrow hij
        have split (d : ℕ) : (A d * D d) i j - D d i j = (A d * C d) i j - C d i j := by
          apply mul_entry_sub_eq _ _ _ (hu d)
          intro k hik
          have hv : i.val < k.val := hik
          have hn : k.val + (g+1) ≠ n := by omega
          simp [D, hn]
        by_cases he : i.val + (g+1) = n
        · have heq : (fun d => (A d * D d) i j) =
              fun d => ((A d * C d) i j - C d i j) + z i j d := by
            funext d
            rw [← split d, show D d i j = z i j d from ite_eq_left ⟨he, hij⟩, sub_add_cancel]
          rw [heq]
          exact hconv i j
        · have heq : (fun d => (A d * D d) i j) = fun d => (A d * C d) i j := by
            funext d
            have h := split d
            rw [show D d i j = C d i j from ite_eq_right (fun h => he h.1)] at h
            linarith [h]
          rw [heq]
          exact ht i j (by omega) hij
  obtain ⟨C, hc, hs, ht⟩ := stage n
  refine ⟨C, hc, fun d i j => (hs i j).integral d, ?_⟩
  change Tendsto (fun d i j => (A d * C d) i j) arithmeticFilter
    (𝓝 (fun i j => (1 : Mat n) i j))
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have hu' (d : ℕ) := unitUpper_mul _ _ (hu d) (hc d)
  rcases lt_trichotomy i j with h | rfl | h
  · simpa only [Matrix.one_apply, ite_eq_right h.ne] using ht i j (by omega) h
  · simp only [fun d => (hu' d).2 i, Matrix.one_apply, ite_true]
    exact tendsto_const_nhds
  · simp only [fun d => (hu' d).1 i j h, Matrix.one_apply, ite_eq_right h.ne']
    exact tendsto_const_nhds

/-- Products of polynomial sequences have polynomial entries. -/
theorem PolynomialEntries.mul {A B : ℕ → Mat n}
    (hA : PolynomialEntries A) (hB : PolynomialEntries B) :
    PolynomialEntries (fun d => A d * B d) := by
  choose p hp using hA
  choose q hq using hB
  intro i j
  refine ⟨∑ k, p i k * q k j, fun d => ?_⟩
  simp only [Matrix.mul_apply, hp, hq, Polynomial.eval_finsetSum, eval_mul]

theorem polynomialEntries_const (B : Mat n) : PolynomialEntries (fun _ => B) :=
  fun i j => ⟨Polynomial.C (B i j), fun _ => (eval_C).symm⟩

theorem unitUpper_pow (B : Mat n) (hB : UnitUpper B) (k : ℕ) : UnitUpper (B ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact unitUpper_one
  | succ k ih => rw [pow_succ]; exact unitUpper_mul _ _ ih hB

/-- The binomial series for a unipotent matrix terminates after the
ambient dimension, uniformly in the exponent. -/
theorem power_formula (B : Mat n) (hB : UnitUpper B) (d : ℕ) :
    B ^ d = ∑ k ∈ Finset.range n, d.choose k • (B - 1) ^ k := by
  let N := B - 1
  have hn : N ^ n = 0 := by
    apply strict_upper_pow_dimension_eq_zero
    intro i j h
    rw [show N = -(1-B) from (neg_sub _ _).symm, Matrix.neg_apply,
      one_sub_strictUpper B hB i j h, neg_zero]
  have he : B ^ d = ∑ k ∈ Finset.range (d+1), d.choose k • N ^ k := by
    calc
      B ^ d = (N + 1) ^ d := by simp [N]
      _ = _ := by
        rw [(Commute.one_right N).add_pow]
        apply Finset.sum_congr rfl
        intro k _
        rw [one_pow, mul_one, nsmul_eq_mul, Nat.cast_comm]
  rw [he]
  rcases le_total (d+1) n with h | h
  · apply Finset.sum_subset (Finset.range_mono h)
    intro k _ hk
    have hdk : d < k := by simp only [Finset.mem_range] at hk; omega
    rw [Nat.choose_eq_zero_of_lt hdk, zero_smul]
  · symm
    apply Finset.sum_subset (Finset.range_mono h)
    intro k _ hk
    have hnk : n ≤ k := le_of_not_gt (fun h => hk (Finset.mem_range.mpr h))
    rw [pow_eq_zero_of_le hnk hn, smul_zero]

/-- All nonnegative powers of a real unitriangular matrix are described
entrywise by ordinary real polynomials. -/
theorem polynomialEntries_pow (B : Mat n) (hB : UnitUpper B) :
    PolynomialEntries (fun d => B ^ d) := by
  intro i j
  refine ⟨∑ k ∈ Finset.range n, descPochhammer ℝ k *
      Polynomial.C ((k.factorial : ℝ)⁻¹) * Polynomial.C (((B - 1) ^ k) i j), fun d => ?_⟩
  change (B ^ d) i j = _
  rw [power_formula B hB d, Matrix.sum_apply, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.smul_apply, nsmul_eq_mul, Nat.cast_choose_eq_descPochhammer_div,
      eval_mul, eval_mul, eval_C, eval_C, div_eq_mul_inv]

/-- The orbit projected to the integer quotient converges to its basepoint
along the arithmetic filter. The map q can be the quotient map itself,
or any continuous map that identifies lattice translates. -/
theorem tendsto_projection {Y : Type*} [TopologicalSpace Y] {A : ℕ → Mat n}
    (hA : PolynomialEntries A) (hu : ∀ d, UnitUpper (A d)) (h0 : A 0 = 1)
    (q : Unitriangular n → Y) (hq : Continuous q)
    (hinv : ∀ (B : Mat n) (hB : UnitUpper B) (C : Lattice n),
      q ⟨B * C.val, unitUpper_mul _ _ hB C.property.1⟩ = q ⟨B, hB⟩) :
    Tendsto (fun d => q ⟨A d, hu d⟩) arithmeticFilter (𝓝 (q ⟨1, unitUpper_one⟩)) := by
  obtain ⟨C, hc, hi, ht⟩ := exists_corrections hA hu h0
  let r : ℕ → Unitriangular n := fun d => ⟨A d * C d, unitUpper_mul _ _ (hu d) (hc d)⟩
  have hr : Tendsto r arithmeticFilter (𝓝 (⟨1, unitUpper_one⟩ : Unitriangular n)) :=
    tendsto_subtype_rng.mpr ht
  apply (hq.continuousAt.tendsto.comp hr).congr'
  exact Eventually.of_forall fun d => hinv _ (hu d) ⟨C d, hc d, hi d⟩

/-- A continuous map from the real unitriangular group, constant on right
lattice cosets, carries left translations to a system on its image. At
every starting point the system has special-polynomial return neighborhoods. -/
theorem hasSpecialReturnNeighborhoods_of_left_translation
    {Y : Type*} [TopologicalSpace Y] (T : Y → Y)
    (G : Mat n) (hG : UnitUpper G)
    (q : Unitriangular n → Y) (hq : Continuous q)
    (hinv : ∀ (B : Mat n) (hB : UnitUpper B) (C : Lattice n),
      q ⟨B * C.val, unitUpper_mul _ _ hB C.property.1⟩ = q ⟨B, hB⟩)
    (hcomm : ∀ (B : Mat n) (hB : UnitUpper B),
      q ⟨G * B, unitUpper_mul _ _ hG hB⟩ = T (q ⟨B, hB⟩)) (x : Unitriangular n) :
    TopologicalReturnTimes.HasSpecialReturnNeighborhoods T (q x) := by
  let B := x.val
  let I := inverseSeries B
  have hB : UnitUpper B := x.property
  have hI : UnitUpper I := inverseSeries_unitUpper _ hB
  have hi : I * B = 1 := inverseSeries_mul _ hB
  have hi' : B * I = 1 := mul_inverseSeries _ hB
  let A : ℕ → Mat n := fun d => I * G ^ d * B
  have ha : PolynomialEntries A :=
    ((polynomialEntries_const I).mul (polynomialEntries_pow G hG)).mul
      (polynomialEntries_const B)
  have hu (d : ℕ) : UnitUpper (A d) :=
    unitUpper_mul _ _ (unitUpper_mul _ _ hI (unitUpper_pow G hG d)) hB
  have h0 : A 0 = 1 := by simp only [A, pow_zero, mul_one, hi]
  let lift : Unitriangular n → Unitriangular n :=
    fun R => ⟨B * R.val, unitUpper_mul _ _ hB R.property⟩
  have hcont : Continuous lift :=
    (continuous_const.mul continuous_subtype_val).subtype_mk _
  have hq' : Continuous (q ∘ lift) := hq.comp hcont
  have hinv' : ∀ (D : Mat n) (hD : UnitUpper D) (C : Lattice n),
      (q ∘ lift) ⟨D * C.val, unitUpper_mul _ _ hD C.property.1⟩ =
        (q ∘ lift) ⟨D, hD⟩ := by
    intro D hD C
    apply Eq.trans _ (hinv _ (unitUpper_mul _ _ hB hD) C)
    apply congrArg q
    exact Subtype.ext (mul_assoc B D C.val).symm
  have ht := tendsto_projection ha hu h0 _ hq' hinv'
  have horbit (d : ℕ) : q ⟨G ^ d * B, unitUpper_mul _ _ (unitUpper_pow G hG d) hB⟩ =
      T^[d] (q x) := by
    induction d with
    | zero =>
      apply congrArg q
      exact Subtype.ext (by change G ^ 0 * B = B; rw [pow_zero, one_mul])
    | succ d ih =>
      rw [Function.iterate_succ_apply', ← ih, ← hcomm]
      apply congrArg q
      exact Subtype.ext (by change G ^ (d+1) * B = G * (G ^ d * B)
                            rw [pow_succ', mul_assoc])
  have he : lift ⟨1, unitUpper_one⟩ = x := Subtype.ext (mul_one B)
  rw [Function.comp_apply, he] at ht
  apply hasSpecialReturnNeighborhoods_of_tendsto
  apply ht.congr'
  apply Eventually.of_forall
  intro d
  change q (lift ⟨A d, hu d⟩) = T^[d] (q x)
  rw [← horbit d]
  apply congrArg q
  apply Subtype.ext
  change B * (I * G ^ d * B) = G ^ d * B
  rw [← mul_assoc, ← mul_assoc, hi', one_mul]

end NilBohr.TriangularReturns
end
end

/-! ## NilBohr.NilCoordinates -/

/-!
# A geometric reduction of the nilrotation return theorem

The arithmetic input is proved for polynomial matrix orbits. We now give a
sufficient condition for a nilsystem to be covered by that proof. A positive
power is allowed so that a finite component group causes no arithmetic
difficulty. One concrete way to supply the condition is a continuous matrix
representation for which the inverse image of the integer subgroup is the
given lattice. No existence theorem for such representations is assumed
as an axiom.
-/

section
noncomputable section

namespace NilBohr.NilSystems

open Arithmetic TriangularReturns PolynomialRounding SizeFunction WeightedInverse
open Filter TopologicalReturnTimes ProLimits
open scoped Topology

/-- A rational frequency forces divisibility inside the arithmetic filter. -/
theorem eventually_dvd {q : ℕ} (hq : 0 < q) : ∀ᶠ d in arithmeticFilter, q ∣ d := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have h := (special_residual (.atom (q : ℝ)⁻¹ 1 (by decide))).const_mul (q : ℝ)
  rw [mul_zero] at h
  filter_upwards [(Metric.tendsto_nhds.mp h) 1 one_pos] with d hd
  let z := round ((q : ℝ)⁻¹ * d)
  have he : |(d : ℝ) - q * (z : ℝ)| < 1 := by
    simpa only [SpecialGP.eval, pow_one, Real.dist_eq, sub_zero, mul_sub,
      ← mul_assoc, mul_inv_cancel₀ hq'.ne', one_mul, z] using hd
  have hint : IsIntegralReal ((d : ℝ) - q * (z : ℝ)) :=
    ⟨(d : ℤ) - (q : ℤ) * z, by push_cast; rfl⟩
  have heq := sub_eq_zero.mp (hint.eq_zero_of_abs_lt_one he)
  exact Int.natCast_dvd_natCast.mp ⟨z, by exact_mod_cast heq⟩

/-- Dividing an arithmetic return by q preserves convergence to zero in
the arithmetic filter. The times in question are eventually multiples of q. -/
theorem tendsto_div {q : ℕ} (hq : 0 < q) :
    Tendsto (fun d => d / q) arithmeticFilter arithmeticFilter := by
  intro U hU
  obtain ⟨m, hm, P, ε, hε, hsub⟩ := mem_arithmeticFilter.mp hU
  let Q := fun i => (P i).dilateInput (q : ℝ)⁻¹
  have hQ : specialNeighborhood Q ε ∈ arithmeticFilter :=
    mem_arithmeticFilter.mpr ⟨_, hm, Q, ε, hε, fun _ h => h⟩
  change {d | d / q ∈ U} ∈ arithmeticFilter
  filter_upwards [eventually_dvd hq, hQ] with d hd hdQ
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hq]
  apply hsub
  refine ⟨pos_of_mul_pos_right hdQ.1 (Nat.zero_le _), fun i => ?_⟩
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  simpa only [Q, SpecialGP.eval_dilateInput, Nat.cast_mul, inv_mul_cancel_left₀ hq'] using
    hdQ.2 i

/-- A fixed positive power of a system suffices to obtain the original
arithmetic return-neighborhood conclusion. -/
theorem tendsto_of_subsequence {X : Type*} [TopologicalSpace X] {x : X}
    {a : ℕ → X} {q : ℕ} (hq : 0 < q)
    (h : Tendsto (fun d => a (q*d)) arithmeticFilter (𝓝 x)) :
    Tendsto a arithmeticFilter (𝓝 x) := by
  apply (h.comp (tendsto_div hq)).congr'
  filter_upwards [eventually_dvd hq] with d hd
  exact congrArg a (Nat.mul_div_cancel' hd)

/-- At the identity, the size function vanishes. -/
theorem size_one (n : ℕ) : size (1 : Mat n) = 0 := by
  apply le_antisymm _ (size_nonneg _)
  apply (size_le _ (latticeOne n)).trans
  simp only [latticeOne, one_mul, energy]
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : i < j
  · simp [h, h.ne]
  · simp [h]

/-- Vanishing of size detects an integral unitriangular matrix. -/
theorem integral_of_size_zero {n : ℕ} {A : Mat n} (hu : UnitUpper A) (hz : size A = 0) :
    IntegralMatrix A := by
  obtain ⟨C, hc⟩ := exists_minimizer _ hu
  have hv := unitUpper_mul _ _ hu C.property.1
  have he : A * C.val = 1 := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · have hsq := entry_sq_le_energy (A * C.val) i j h
      rw [← hc, hz] at hsq
      rw [Matrix.one_apply, ite_eq_right h.ne]
      nlinarith
    · simpa only [Matrix.one_apply, ite_true] using hv.2 i
    · simpa only [Matrix.one_apply, ite_eq_right h.ne'] using hv.1 i j h
  obtain ⟨D, _, hi, hD⟩ := integral_unitUpper_rightInverse _ C.property.1 C.property.2
  rwa [show A = D by calc
    A = A * (C.val * D) := by rw [hD, mul_one]
    _ = D := by rw [← mul_assoc, he, one_mul]]

/-- A local real coordinate statistic on a compact system, evaluated from
a polynomial unitriangular lift of a subsequence of the orbit. -/
def HasPolynomialCoordinates {X : Type} [TopologicalSpace X] (T : X → X) (x : X) : Prop :=
  ∃ (q n : ℕ) (A : ℕ → Mat n) (F : X → ℝ),
    0 < q ∧ PolynomialEntries A ∧ (∀ d, UnitUpper (A d)) ∧ A 0 = 1 ∧
    Continuous F ∧ (∀ y, F y = 0 → y = x) ∧ ∀ d, F (T^[q*d] x) = size (A d)

/-- Theorem 4.1 for every compact system with the stated orbit coordinates. -/
theorem returns_of_polynomial_coordinates {X : Type} [TopologicalSpace X] [CompactSpace X]
    {T : X → X} {x : X} (h : HasPolynomialCoordinates T x) :
    HasSpecialReturnNeighborhoods T x := by
  obtain ⟨q, n, A, F, hq, hp, hu, h0, hF, hdet, horb⟩ := h
  have ht := tendsto_projection hp hu h0 _ continuous_size
    (fun B _ C => size_mul_lattice B C)
  change Tendsto (fun d => size (A d)) arithmeticFilter (𝓝 (size (1 : Mat n))) at ht
  rw [size_one] at ht
  have hsub : Tendsto (fun d => T^[q*d] x) arithmeticFilter (𝓝 x) := by
    rw [tendsto_nhds]
    intro U hU hx
    have hopen := (hU.isClosed_compl.isCompact.image hF).isClosed.isOpen_compl
    have hm : (0 : ℝ) ∈ (F '' Uᶜ)ᶜ := by
      rintro ⟨y, hy, he⟩
      exact hy ((hdet y he).symm ▸ hx)
    filter_upwards [ht.eventually (hopen.eventually_mem hm)] with d hd
    by_contra ho
    exact hd ⟨_, ho, horb d⟩
  exact hasSpecialReturnNeighborhoods_of_tendsto (tendsto_of_subsequence
    (a := fun d => T^[d] x) hq hsub)

/-- The outstanding geometric representation statement for minimal nilsystems. -/
def CoordinateInput : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [Nonempty X] (T : X ≃ₜ X), IsNil X T → ForwardMinimal T →
      ∀ x, HasPolynomialCoordinates T x

theorem theorem41_of_coordinates (h : CoordinateInput) : Theorem41 IsNil := by
  intro X _ _ _ _ T hK hT x
  exact returns_of_polynomial_coordinates (h X T hK hT x)

/-- A real matrix representation in which integrality detects precisely the
lattice. Injectivity on the group is not required. -/
structure IntegralRepresentation (M : Nilrotation) where
  dim : ℕ
  ρ : M.G →* Mat dim
  cont : Continuous ρ
  upper : ∀ g, UnitUpper (ρ g)
  lattice : ∀ g, IntegralMatrix (ρ g) ↔ g ∈ M.Γ

namespace IntegralRepresentation

variable {M : Nilrotation} (R : IntegralRepresentation M)

/-- Descend a matrix size statistic for the displacement from a basepoint
to a continuous real function on the coset space. -/
theorem quotient_coordinate (a : M.G) :
    ∃ F : (M.G ⧸ M.Γ) → ℝ, Continuous F ∧ (∀ y, F y = 0 → y = (a : M.G ⧸ M.Γ)) ∧
      ∀ b : M.G, F (b : M.G ⧸ M.Γ) = size (R.ρ (a⁻¹ * b)) := by
  let f : M.G → ℝ := fun b => size (R.ρ (a⁻¹ * b))
  have hc : Continuous (fun b => R.ρ (a⁻¹ * b)) := by
    simp only [map_mul]
    exact continuous_const.mul R.cont
  have hf : Continuous f := continuous_size_comp _ hc (fun _ => R.upper _)
  have he : ∀ b c : M.G, QuotientGroup.leftRel M.Γ b c → f b = f c := by
    intro b c hbc
    let L : Lattice R.dim := ⟨R.ρ (b⁻¹ * c), R.upper _,
      (R.lattice _).mpr (QuotientGroup.leftRel_apply.mp hbc)⟩
    have hmul : R.ρ (a⁻¹ * c) = R.ρ (a⁻¹ * b) * L.val := by
      change _ = _ * R.ρ (b⁻¹ * c)
      rw [← map_mul, mul_assoc, mul_inv_cancel_left]
    unfold f
    rw [hmul, size_mul_lattice]
  let F : (M.G ⧸ M.Γ) → ℝ := fun y => Quotient.liftOn' y f he
  refine ⟨F, hf.quotient_liftOn' he, ?_, fun _ => rfl⟩
  intro y hy
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  exact (QuotientGroup.eq.mpr ((R.lattice (a⁻¹ * b)).mp
    (integral_of_size_zero (R.upper _) hy))).symm

include R in
/-- A lattice-detecting representation supplies the polynomial orbit
coordinates at every basepoint, with q = 1. -/
theorem coordinates {X : Type} [TopologicalSpace X] (T : X → X)
    (e : X ≃ₜ (M.G ⧸ M.Γ)) (he : ∀ x, e (T x) = M.g • e x) (x : X) :
    HasPolynomialCoordinates T x := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (e x)
  obtain ⟨F, hF, hdet, hf⟩ := R.quotient_coordinate a
  let A : ℕ → Mat R.dim := fun d => R.ρ (a⁻¹ * (M.g ^ d * a))
  have hA : A = (fun d => R.ρ a⁻¹ * ((R.ρ M.g) ^ d * R.ρ a)) := by
    funext d
    simp only [A, map_mul, map_pow]
  have hp : PolynomialEntries A := by
    rw [hA]
    exact (polynomialEntries_const _).mul
      ((polynomialEntries_pow _ (R.upper _)).mul (polynomialEntries_const _))
  refine ⟨1, R.dim, A, F ∘ e, one_pos, hp, fun _ => R.upper _,
    by simp only [A, pow_zero, one_mul, inv_mul_cancel, map_one], hF.comp e.continuous, ?_, ?_⟩
  · exact fun y hy => e.injective ((hdet _ hy).trans ha)
  · have horbit (d : ℕ) : e (T^[d] x) = ((M.g ^ d * a : M.G) : M.G ⧸ M.Γ) := by
      induction d with
      | zero => simpa using ha.symm
      | succ d ih =>
        rw [Function.iterate_succ_apply', he, ih, pow_succ', mul_assoc]
        rfl
    intro d
    rw [Function.comp_apply, one_mul, horbit, hf]

include R in
/-- Theorem 4.1 for every quotient admitting a lattice-detecting representation. -/
theorem returns {X : Type} [TopologicalSpace X] [CompactSpace X] (T : X → X)
    (e : X ≃ₜ (M.G ⧸ M.Γ)) (he : ∀ x, e (T x) = M.g • e x) (x : X) :
    HasSpecialReturnNeighborhoods T x :=
  returns_of_polynomial_coordinates (R.coordinates T e he x)

end IntegralRepresentation

end NilBohr.NilSystems
end
end

/-! ## NilBohr.ReverseModels -/

/-!
# Recovering arithmetic neighborhoods from dilated matrix orbits

The only dynamical input here is a minimal orbit representation of the real
sequence given by the size of a weighted dilation. The pointwise model uses
direct decoding near size zero. For the multiple model we predilate the
matrix and apply Proposition 3.7 to a segment of the orbit inside the first
open shell. The two models may use different matrices and different systems.
-/

section
noncomputable section

namespace NilBohr.ReverseModels

open ProLimits NilSystems TopologicalReturnTimes SizeFunction
open WeightedMatrices PolynomialRounding FamilyEncoding PrincipalIntervals
open UniformMatrixApproximation MatrixOrbitColoring BoundedStepRounding
open TopologicalSpace Polynomial

/-- Dynamical realization of just the scalar sequence of sizes, for a single
weighted dilation of a fixed upper unitriangular matrix. The hypothesis does
not mention recurrence, integer approximation, or return sets. -/
def OrbitInput (K : SystemClass) : Prop :=
  ∀ n : ℕ, ∀ a : Fin n → ℕ, StrictMono a →
    ∀ B : Matrix (Fin n) (Fin n) ℝ, UnitUpper B →
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : MetrizableSpace X) (_ : Nonempty X) (T : X ≃ₜ X),
        K X T ∧ ForwardMinimal T ∧ ∃ (x : X) (F : X → ℝ), Continuous F ∧
          ∀ d : ℕ, F (T^[d] x) = size (dilate a (d : ℝ) B)

variable {K : SystemClass} {m n : ℕ}

theorem dilate_zero (a : Fin n → ℕ) (ha : StrictMono a)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : UnitUpper B) : dilate a 0 B = 1 := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [dilate, h.ne, zero_pow (Nat.sub_pos_of_lt (ha h)).ne']
  · simp [dilate, hB.2 i]
  · simp [dilate, h.ne', hB.1 i j h]

/-- One common test matrix. Small entries after a single integer correction
force all of the prescribed estimates simultaneously. -/
theorem encoded_matrix_bound {D : ℕ} (P : Fin m → SpecialGP) (hD : ∀ i, (P i).degree ≤ D) :
    ∃ n : ℕ, n ≤ m * (D + 1) ∧ ∃ (a : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℝ),
      StrictMono a ∧ (∀ i, a i ≤ m * (D + 1)) ∧ UnitUpper B ∧
      ∀ (d : ℕ) (ε : ℝ), 0 < d → ∀ γ E : Matrix (Fin n) (Fin n) ℝ,
        UnitUpper γ → IntegralMatrix γ → dilate a (d : ℝ) B * γ = E →
        (∀ i j, i < j → |E i j| < min (1 / 2) ε) → d ∈ specialNeighborhood P ε := by
  obtain ⟨N, hN, a, ha, habound, A, hA, _, hblocks⟩ := family_encoding m D P hD
  refine ⟨N, hN, a, extract a A, ha, habound,
    LeadingCoefficientControl.unitUpper_extract _ _ hA, ?_⟩
  intro d ε hd γ E hγ hiγ hprod hsmall
  refine ⟨hd, fun v => ?_⟩
  obtain ⟨b, hb, hblock, hweight⟩ := hblocks v
  let γ' := restrict b hb γ
  let E' := restrict b hb E
  have hγ' : UnitUpper γ' := unitUpper_restrict b hb γ hγ
  have hiγ' : IntegralMatrix γ' := integral_restrict b hb γ hiγ
  have hband : MatrixDecoding.band ((P v).monomialVector (d : ℝ)) * γ' = E' := by
    have heq := congrArg (restrict b hb) hprod
    rw [restrict_mul b hb _ γ
      (LeadingCoefficientControl.upper_dilate a _ _
        (LeadingCoefficientControl.upper_extract a A hA.1)) hγ.1] at heq
    rw [restrict_dilate_extract_eq b hb a (P v).cumulativeWeights hweight,
      hblock, (P v).dilate_extract_polynomialMatrix] at heq
    exact heq
  have hsmall' : ∀ i : Fin ((P v).extraDepth + 1),
      |E' i.castSucc (Fin.last ((P v).extraDepth + 1))| < 1 / 2 := by
    intro i
    exact (lt_min_iff.mp (hsmall _ _
      (inclusion_strictMono b hb (Fin.castSucc_lt_last i)))).1
  rw [(P v).decoding_of_integral_correction (d : ℝ) γ' E' hγ' hiγ' hband hsmall']
  have htop : (0 : Fin ((P v).extraDepth + 2)) < Fin.last ((P v).extraDepth + 1) := by
    change 0 < (P v).extraDepth + 1
    omega
  exact (lt_min_iff.mp (hsmall _ _ (inclusion_strictMono b hb htop))).2

/-- A version using an unspecified common bound on all weight differences. -/
theorem encoded_matrix (P : Fin m → SpecialGP) :
    ∃ (n D : ℕ) (a : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℝ),
      StrictMono a ∧ (∀ i j, i < j → a j - a i ≤ D) ∧ UnitUpper B ∧
      ∀ (d : ℕ) (ε : ℝ), 0 < d → ∀ γ E : Matrix (Fin n) (Fin n) ℝ,
        UnitUpper γ → IntegralMatrix γ → dilate a (d : ℝ) B * γ = E →
        (∀ i j, i < j → |E i j| < min (1 / 2) ε) → d ∈ specialNeighborhood P ε := by
  let D := Finset.univ.sup fun i => (P i).degree
  have hD (i : Fin m) : (P i).degree ≤ D := Finset.le_sup (f := fun i => (P i).degree)
    (Finset.mem_univ i)
  obtain ⟨N, _, a, B, ha, habound, hB, hdecode⟩ := encoded_matrix_bound P hD
  exact ⟨N, m * (D + 1), a, B, ha, fun i j _ => (Nat.sub_le _ _).trans (habound j),
    hB, hdecode⟩

/-- Any sufficiently small value of the scalar observable gives a small
entrywise residual by taking a minimizing lattice correction. -/
theorem correction_of_small_size (A : Matrix (Fin n) (Fin n) ℝ) (hA : UnitUpper A)
    {δ : ℝ} (hδ : 0 < δ) (hsmall : size A < δ ^ 2) :
    ∃ γ : Matrix (Fin n) (Fin n) ℝ, UnitUpper γ ∧ IntegralMatrix γ ∧
      ∀ i j, i < j → |(A * γ) i j| < δ := by
  obtain ⟨C, hc⟩ := exists_minimizer A hA
  refine ⟨C.val, C.property.1, C.property.2, ?_⟩
  intro i j hij
  have h := entry_sq_le_energy (A * C.val) i j hij
  rw [← hc] at h
  nlinarith [sq_abs ((A * C.val) i j), abs_nonneg ((A * C.val) i j)]

/-- A local point-return model for each simultaneous arithmetic neighborhood. -/
theorem point_models (h : OrbitInput K) : HasPointModels K := by
  intro m _ P ε hε
  obtain ⟨n, _, a, B, ha, _, hB, hdecode⟩ := encoded_matrix P
  obtain ⟨X, t, c, b, ne, T, hK, hT, x, F, hF, horb⟩ := h n a ha B hB
  let δ := min (1 / 2 : ℝ) ε
  have hδ : 0 < δ := lt_min (by norm_num) hε
  have hf0 : F x = 0 := by
    simpa only [Function.iterate_zero_apply, Nat.cast_zero, dilate_zero a ha B hB,
      size_one] using horb 0
  refine ⟨X, t, c, b, ne, T, hK, hT, x, F ⁻¹' Set.Iio (δ^2), isOpen_Iio.preimage hF,
    show F x < δ^2 from hf0.trans_lt (pow_pos hδ _), ?_⟩
  rintro d ⟨hd, hdx⟩
  change F (T^[d] x) < δ^2 at hdx
  rw [horb] at hdx
  obtain ⟨γ, hγ, hiγ, hsmall⟩ := correction_of_small_size _
    (LeadingCoefficientControl.unitUpper_dilate a _ _ hB) hδ hdx
  exact hdecode d ε hd γ _ hγ hiγ rfl hsmall

/-- Express a weighted dilation as a polynomial matrix with its given
top-weight coefficients. -/
def polynomialLift (a : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ[X] :=
  fun i j => Polynomial.C (B i j) * Polynomial.X ^ (a j - a i)

theorem lift_unitUpper (a : Fin n → ℕ)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : UnitUpper B) :
    UnitUpper (polynomialLift a B) := by
  constructor
  · intro i j hji
    simp [polynomialLift, hB.1 i j hji]
  · intro i
    simp [polynomialLift, hB.2 i]

theorem lift_degreeBound (a : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℝ) :
    DegreeBound a (polynomialLift a B) := by
  intro i j
  exact (Polynomial.natDegree_mul_le.trans
    (by simp only [natDegree_C, natDegree_X_pow, zero_add, le_refl] :
      (Polynomial.C (B i j)).natDegree +
        (Polynomial.X ^ (a j - a i) : ℝ[X]).natDegree ≤ a j - a i))

theorem lift_extract (a : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℝ) :
    extract a (polynomialLift a B) = B := by
  ext i j
  simp [extract, polynomialLift, Polynomial.coeff_C_mul]

theorem lift_eval (a : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    evalMat (polynomialLift a B) t = dilate a t B := by
  ext i j
  simp only [evalMat, polynomialLift, dilate, eval_mul, eval_C, eval_pow, eval_X]
  exact mul_comm _ _

/-- The first open shell of the predilated sequence determines a multiple
return test. Every sufficiently long segment lying in the shell gives
the same small correction as in the pointwise argument. -/
theorem open_shell (a : Fin n → ℕ) (ha : StrictMono a) (D : ℕ)
    (hD : ∀ i j, i < j → a j - a i ≤ D)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : UnitUpper B)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (B' : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (ℓ : ℕ),
      UnitUpper B' ∧ 0 < h ∧ 0 < ℓ ∧
      ∀ b d : ℕ, 0 < d →
        (∀ j : ℕ, j ≤ ℓ → size (dilate a ((b + j*d : ℕ) : ℝ) B') < h) →
        ∃ γ E : Matrix (Fin n) (Fin n) ℝ,
          UnitUpper γ ∧ IntegralMatrix γ ∧ dilate a (d : ℝ) B * γ = E ∧
          ∀ i j, i < j → |E i j| < δ := by
  obtain ⟨L, hL, h, hh, k₀, hk₀, C, hC, happrox⟩ :=
    uniform_matrix_approximation_common_constant (n := n) D 2 (by decide)
  obtain ⟨t, ht⟩ := exists_nat_gt (C / δ)
  let ℓ := k₀ + t
  let B' := dilate a (L : ℝ)⁻¹ B
  have hB' : UnitUpper B' := LeadingCoefficientControl.unitUpper_dilate _ _ _ hB
  refine ⟨B', h, ℓ, hB', hh, by unfold ℓ; omega, ?_⟩
  intro b d hd hsmall
  let M := polynomialLift a B'
  let A := affine M (b : ℝ) (d : ℝ)
  have hA : UnitUpper A := unitUpper_affine M (lift_unitUpper _ _ hB') _ _
  have hdeg : DegreeBound a A := degreeBound_affine a M (lift_degreeBound _ _) _ _
  have homit : ∀ j : ℕ, j < ℓ+1 →
      ⌊size (evalMat A (j : ℝ)) / h⌋ % (2 : ℤ) ≠ ((1 : ℕ) : ℤ) := by
    intro j hj
    have hj' : size (evalMat A (j : ℝ)) < h := by
      simpa only [A, M, evalMat_affine, lift_eval, Nat.cast_add,
        Nat.cast_mul, mul_comm (d : ℝ) (j : ℝ)] using hsmall j (Nat.le_of_lt_succ hj)
    rw [Int.floor_eq_zero_iff.mpr ⟨div_nonneg (size_nonneg _) hh.le, (div_lt_one hh).mpr hj'⟩]
    norm_num
  have hk : k₀ ≤ ℓ+1 := by unfold ℓ; omega
  obtain ⟨γ, E, hγ, hiγ, _, he, hb⟩ := happrox a ha hD A hA hdeg (ℓ+1) hk
    1 (by decide) homit
  refine ⟨γ, E, hγ, hiγ, ?_, ?_⟩
  · have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hL' : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
    have hscale : (L : ℝ) * (d : ℝ) * (L : ℝ)⁻¹ = d := by field_simp
    unfold A M at he
    rw [extract_affine a _ (lift_degreeBound _ _) _ _ hd', lift_extract] at he
    unfold B' at he
    rwa [dilate_dilate, dilate_dilate, hscale] at he
  · intro i j hij
    exact (hb i j hij).trans_lt (polynomial_decay_lt hC hδ (hk₀.trans hk)
      (Nat.sub_pos_of_lt (ha hij))
      (ht.trans_le (by exact_mod_cast (show t ≤ ℓ+1 by unfold ℓ; omega))))

/-- A finite return segment in an open set can also be witnessed starting
on any prescribed dense positive orbit. -/
theorem segment_on_orbit {X : Type} [TopologicalSpace X] (T : X ≃ₜ X)
    (hT : ForwardMinimal T) (x : X) (U : Set X) (hU : IsOpen U)
    {ℓ d : ℕ} (hd : d ∈ multipleReturns T U ℓ) :
    ∃ b : ℕ, ∀ j : ℕ, j ≤ ℓ → T^[b + j*d] x ∈ U := by
  obtain ⟨_, y, hy⟩ := hd
  let W := ⋂ j ∈ Finset.range (ℓ+1), ((T : X → X)^[j*d]) ⁻¹' U
  have hw : IsOpen W := isOpen_biInter_finset fun j _ =>
    hU.preimage (T.continuous.iterate _)
  have hwy : y ∈ W := Set.mem_iInter₂.mpr fun j hj =>
    hy j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  obtain ⟨b, _, hb⟩ := hT x W hw ⟨y, hwy⟩
  refine ⟨b, ?_⟩
  intro j hj
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact Set.mem_iInter₂.mp hb j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- Local multiple-return models, using just the scalar observation on
a predilated orbit and the open shell from Proposition 3.7. -/
theorem multiple_models (h : OrbitInput K) : HasMultipleModels K := by
  intro m _ P ε hε
  obtain ⟨n, D, a, B, ha, hD, hB, hdecode⟩ := encoded_matrix P
  obtain ⟨B', r, ℓ, hB', hr, hℓ, hshell⟩ :=
    open_shell a ha D hD B hB (min (1/2) ε) (lt_min (by norm_num) hε)
  obtain ⟨X, t, c, b, ne, T, hK, hT, x, F, hF, horb⟩ := h n a ha B' hB'
  have hf0 : F x = 0 := by
    simpa only [Function.iterate_zero_apply, Nat.cast_zero, dilate_zero a ha B' hB',
      size_one] using horb 0
  let U := F ⁻¹' Set.Iio r
  have hU : IsOpen U := isOpen_Iio.preimage hF
  refine ⟨X, t, c, b, ne, T, hK, hT, U, ℓ, hU,
    ⟨x, show F x < r from hf0.trans_lt hr⟩, hℓ, ?_⟩
  intro d hd
  obtain ⟨a₀, ha₀⟩ := segment_on_orbit T hT x U hU hd
  have hseg (j : ℕ) (hj : j ≤ ℓ) : size (dilate a ((a₀ + j*d : ℕ) : ℝ) B') < r := by
    rw [← horb]
    exact ha₀ j hj
  obtain ⟨γ, E, hγ, hiγ, he, hsmall⟩ := hshell _ d hd.1 hseg
  exact hdecode _ _ hd.1 γ E hγ hiγ he hsmall

/-- Both directions of Proposition 4.2 from explicit geometric input only. -/
theorem proposition_4_2_of_coordinates (hc : CoordinateInput) (ho : OrbitInput IsNil)
    (S : Set ℕ) :
    (NilBohrRecurrent S ↔ Pointwise (IsPro IsNil) S) ∧
    (Pointwise (IsPro IsNil) S ↔ Multiple (IsPro IsNil) S) :=
  nil_proposition_4_2 (theorem41_of_coordinates hc) (point_models ho) (multiple_models ho) S

end NilBohr.ReverseModels
end
end

/-! ## NilBohr.AlweissCompact -/

/-!
# Compactness for bounded special generalized polynomial families

At a witness for a limiting test we ask that every internal expression
avoid half-integer ties. This makes evaluation continuous there. We can
then obtain one finite bound on all witness times for all the bounded
families at a stage.
-/

section
noncomputable section
namespace NilBohr.Alweiss
open Filter Topology

/-- All proper tails of this expression are strictly closer than 1/2
to their respective nearest integers. -/
def Safe : SpecialGP → ℕ → Prop
  | .atom _ _ _, _ => True
  | .nest _ _ _ P, d => Safe P d ∧ integerDistance (P.eval d) < 1 / 2

theorem eventually_round {x : ℝ} (hx : integerDistance x < 1 / 2) :
    ∀ᶠ y in 𝓝 x, round y = round x := by
  have h := abs_lt.mp hx
  filter_upwards [lt_mem_nhds (show (round x : ℝ) - 1 / 2 < x by linarith),
    gt_mem_nhds (show x < (round x : ℝ) + 1 / 2 by linarith)] with y hy hy'
  exact round_eq_iff.mpr ⟨le_of_lt hy, hy'⟩

theorem limit_coeff (f : Ultrafilter ℕ) (a : ℕ → ℝ) (k : ℕ)
    (h : ∀ᶠ n in (f : Filter ℕ), ⌈|a n|⌉₊ ≤ k) :
    ∃ x : ℝ, ⌈|x|⌉₊ ≤ k ∧ Tendsto a f (𝓝 x) := by
  have hmem : (f.map a : Filter ℝ) ≤ 𝓟 (Set.Icc (-(k : ℝ)) k) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    exact h.mono fun n hn => abs_le.mp (Nat.ceil_le.mp hn)
  obtain ⟨x, hx, hx'⟩ := isCompact_Icc.ultrafilter_le_nhds _ hmem
  rw [Ultrafilter.coe_map] at hx'
  exact ⟨x, Nat.ceil_le.mpr (abs_le.mpr hx), hx'⟩

theorem limit_integer (f : Ultrafilter ℕ) (w : ℕ → ℕ) (k : ℕ)
    (h : ∀ᶠ n in (f : Filter ℕ), 0 < w n ∧ w n ≤ k) :
    ∃ j : ℕ, 0 < j ∧ j ≤ k ∧ ∀ᶠ n in (f : Filter ℕ), w n = j := by
  have h' : ∃ᶠ n in (f : Filter ℕ), ∃ j ∈ Set.Icc 1 k, w n = j :=
    (h.mono fun n hn => ⟨w n, hn, rfl⟩).frequently
  obtain ⟨j, hj, hj'⟩ := (frequently_exists_finite (Set.finite_Icc _ _)).mp h'
  exact ⟨j, hj.1, hj.2, Ultrafilter.frequently_iff_eventually.mp hj'⟩

def lead : SpecialGP → ℝ
  | .atom a _ _ | .nest a _ _ _ => a

def exponent : SpecialGP → ℕ
  | .atom _ w _ | .nest _ w _ _ => w

def suffix : SpecialGP → SpecialGP
  | .atom a w h => .atom a w h
  | .nest _ _ _ P => P

def terminal : SpecialGP → Prop
  | .atom _ _ _ => True
  | .nest _ _ _ _ => False

theorem compact_single (f : Ultrafilter ℕ) (k : ℕ) (P : ℕ → SpecialGP)
    (h : ∀ᶠ n in (f : Filter ℕ), complexity (P n) ≤ k) :
    ∃ Q : SpecialGP, complexity Q ≤ k ∧ ∀ d : ℕ, Safe Q d →
      Tendsto (fun n => (P n).eval d) (f : Filter ℕ) (𝓝 (Q.eval d)) := by
  induction k using Nat.strong_induction_on generalizing P with
  | h k ih =>
    have hbounds : ∀ᶠ n in (f : Filter ℕ),
        ⌈|lead (P n)|⌉₊ ≤ k ∧ 0 < exponent (P n) ∧ exponent (P n) ≤ k := by
      filter_upwards [h] with n hn
      generalize P n = R at *
      cases R with
      | atom _ _ hw => simp only [complexity, max_le_iff] at hn; exact ⟨hn.1, hw, hn.2⟩
      | nest _ _ hw _ =>
        simp only [complexity, max_le_iff] at hn
        exact ⟨hn.1, hw, Nat.le_trans (Nat.le_add_right _ _) hn.2⟩
    obtain ⟨x, hx, hlim⟩ := limit_coeff f (fun n => lead (P n)) k
      (hbounds.mono fun _ hn => hn.1)
    obtain ⟨w, hw, hwk, hw'⟩ := limit_integer f (fun n => exponent (P n)) k
      (hbounds.mono fun _ hn => hn.2)
    have ht : ∀ᶠ n in (f : Filter ℕ), terminal (P n) ∨ ¬ terminal (P n) :=
      Eventually.of_forall fun _ => Classical.em _
    rcases Ultrafilter.eventually_or.mp ht with he | he
    · refine ⟨.atom x w hw, max_le hx hwk, ?_⟩
      intro d _
      have hlim' := hlim.mul_const ((d : ℝ) ^ w)
      apply hlim'.congr'
      filter_upwards [hw', he] with n hn he'

      generalize P n = R at *
      cases R with
      | atom a j _ => change j = w at hn; subst j; rfl
      | nest => exact False.elim he'
    · have hs : ∀ᶠ n in (f : Filter ℕ), complexity (suffix (P n)) ≤ k - w := by
        filter_upwards [h, hw', he] with n hn hw₁ he'

        generalize P n = R at *
        cases R with
        | atom => exact False.elim (he' trivial)
        | nest a j _ R =>
          simp only [complexity, max_le_iff] at hn
          change j = w at hw₁
          change complexity R ≤ _
          omega
      obtain ⟨Q, hQ, hconv⟩ := ih (k - w) (by omega) (fun n => suffix (P n)) hs
      refine ⟨.nest x w hw Q, max_le hx (by omega), ?_⟩
      intro d hd
      have hround := (hconv d hd.1).eventually (eventually_round hd.2)
      have hlim' := (hlim.mul_const ((d : ℝ) ^ w)).mul_const (round (Q.eval d) : ℝ)
      apply hlim'.congr'
      filter_upwards [hw', he, hround] with n hn he' hr

      generalize P n = R at *
      cases R with
      | atom => exact False.elim (he' trivial)
      | nest a j hpos R =>
        change j = w at hn
        subst j
        change round (R.eval d) = round (Q.eval d) at hr
        rw [← hr]
        rfl

/-- Pointwise finite-dimensional hitting. The chosen frequencies must work
for all eligible families, but the witness time can be as large as needed.
The enlarged cutoff is used solely to express the absence of a time bound. -/
def PointwiseInput : Prop :=
  ∀ (s : Prefix) (k : ℕ), ∃ t : Prefix, s.Extends t ∧
    ∀ m : ℕ, 0 < m → m ≤ k → ∀ P : Fin m → SpecialGP, (∀ i, complexity (P i) ≤ k) →
      ∃ d : ℕ, ({t with cut := d} : Prefix).Good d ∧
        ∀ i, Safe (P i) d ∧ integerDistance ((P i).eval d) < 1 / ((k : ℝ) + 1)

theorem fromPointwise (h : PointwiseInput) : PrefixInput := by
  intro s k
  obtain ⟨t, he, hw⟩ := h s k
  suffices ∃ N : ℕ, ({t with cut := max t.cut N} : Prefix).Hits k by
    obtain ⟨N, hN⟩ := this
    exact ⟨{t with cut := max t.cut N},
      ⟨he.1, he.2.1.trans (le_max_left _ _), he.2.2⟩, hN⟩
  by_contra! hfail
  unfold Prefix.Hits at hfail
  push Not at hfail
  choose m hm hmk P hbound hn using hfail
  let f := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨r, hr, hrk, hr'⟩ := limit_integer f m k
    (Eventually.of_forall fun n => ⟨hm n, hmk n⟩)
  let test (n : ℕ) (i : Fin r) :=
    if hi : i.val < m n then P n ⟨i.val, hi⟩ else SpecialGP.atom 0 1 one_pos
  have htest (i : Fin r) : ∀ᶠ n in (f : Filter ℕ), complexity (test n i) ≤ k := by
    filter_upwards [hr'] with n hn'
    have hlt : i.val < m n := hn'.symm ▸ i.isLt
    simp only [test, dite_eq_left hlt]
    exact hbound _ _
  choose Q hQ hconv using fun i : Fin r => compact_single f k (fun n => test n i) (htest i)
  obtain ⟨d, hd, hdQ⟩ := hw r hr hrk Q hQ
  have hlim : ∀ᶠ n in (f : Filter ℕ), ∀ i : Fin r,
      integerDistance ((test n i).eval d) < 1 / ((k : ℝ) + 1) := by
    apply eventually_all.mpr
    intro i
    let v := (Q i).eval d
    have hh := (hconv i d (hdQ i).1).sub_const (round v : ℝ)
    have hdist := hh.abs.eventually (gt_mem_nhds (show |v - (round v : ℝ)| <
      1 / ((k : ℝ) + 1) from (hdQ i).2))
    exact hdist.mono fun n hdn => lt_of_le_of_lt (round_le _ _) hdn
  have hge : ∀ᶠ n in (f : Filter ℕ), d ≤ n :=
    (eventually_ge_atTop d).filter_mono (Ultrafilter.of_le _)
  obtain ⟨n, hnr, hdn, hgood⟩ := (hr'.and (hge.and hlim)).exists
  obtain ⟨j, hj⟩ := hn n d ⟨hd.1, hdn.trans (le_max_right _ _), hd.2.2⟩
  have hy := hgood ⟨j.val, by rw [← hnr]; exact j.isLt⟩
  simp only [test, dite_eq_left j.isLt, Fin.eta] at hy
  exact (not_lt_of_ge hj) hy

end NilBohr.Alweiss
end
end

/-! ## NilBohr.BoundedDecoder -/

/-!
# A bounded decoder controlling all proper tails

Encode every iterated suffix together with the original expression. Because
each exponent is positive, the first `D + 1` suffixes suffice. Thus a single
orbit test, of dimension at most `m * (D + 1) * (D + 1)`, controls the family
and also excludes all internal rounding ties.
-/

section
noncomputable section

namespace NilBohr.Alweiss

open ReverseModels SizeFunction WeightedMatrices PolynomialRounding

theorem degree_le_complexity (P : SpecialGP) : P.degree ≤ complexity P := by
  induction P with
  | atom a w hw => exact le_max_right _ _
  | nest a w hw Q ih => exact (Nat.add_le_add_left ih w).trans (le_max_right _ _)

theorem suffix_degree (P : SpecialGP) : (suffix P).degree ≤ P.degree := by
  cases P <;> simp [suffix, SpecialGP.degree]

theorem iterate_suffix_degree (P : SpecialGP) (j : ℕ) :
    (suffix^[j] P).degree ≤ P.degree := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (suffix_degree _).trans ih

theorem safe_of_suffix_tests (P : SpecialGP) {d D : ℕ} (hD : P.degree ≤ D)
    (h : ∀ j : ℕ, j ≤ D → integerDistance ((suffix^[j] P).eval d) < 1/2) :
    Safe P d := by
  induction P generalizing D with
  | atom _ _ _ => trivial
  | nest a w hw Q ih =>
    simp only [SpecialGP.degree] at hD
    have hQ : Q.degree ≤ D - 1 := by omega
    have hall (j : ℕ) (hj : j ≤ D - 1) :
        integerDistance ((suffix^[j] Q).eval d) < 1/2 := by
      simpa only [Function.iterate_succ_apply, suffix] using h (j+1) (by omega)
    exact ⟨ih hQ hall, hall 0 (Nat.zero_le _)⟩

/-- Decode a simultaneous test with an explicit matrix dimension and weight
bound. Each proper tail avoids the discontinuities of nearest-integer rounding. -/
theorem bounded_decoder {m D : ℕ} (P : Fin m → SpecialGP) (hP : ∀ i, (P i).degree ≤ D) :
    ∃ n : ℕ, n ≤ m * (D+1) * (D+1) ∧
      ∃ (a : Fin n → ℕ) (B : Matrix (Fin n) (Fin n) ℝ),
      StrictMono a ∧ (∀ i, a i ≤ m * (D+1) * (D+1)) ∧ UnitUpper B ∧
      ∀ d : ℕ, 0 < d → ∀ ε : ℝ, 0 < ε →
        size (dilate a (d : ℝ) B) < (min (1/2) ε)^2 →
          ∀ i, Safe (P i) d ∧ integerDistance ((P i).eval d) < ε := by
  let e : Fin m × Fin (D+1) ≃ Fin (m * (D+1)) := finProdFinEquiv
  let Q : Fin (m * (D+1)) → SpecialGP :=
    fun v => suffix^[(e.symm v).2.val] (P (e.symm v).1)
  have hQ (v : Fin (m * (D+1))) : (Q v).degree ≤ D :=
    (iterate_suffix_degree _ _).trans (hP _)
  obtain ⟨n, hn, a, B, ha, hab, hB, hdecode⟩ := encoded_matrix_bound Q hQ
  refine ⟨n, hn, a, B, ha, hab, hB, ?_⟩
  intro d hd ε hε hsmall i
  let δ : ℝ := min (1/2) ε
  have hδ : 0 < δ := lt_min (by norm_num) hε
  obtain ⟨γ, hγ, hiγ, hc⟩ := correction_of_small_size _
    (LeadingCoefficientControl.unitUpper_dilate a _ _ hB) hδ hsmall
  have hc' : ∀ k l, k < l → |(dilate a (d : ℝ) B * γ) k l| < min (1/2) δ := by
    rw [min_eq_right (show δ ≤ 1/2 from min_le_left _ _)]
    exact hc
  have h := (hdecode d δ hd γ _ hγ hiγ rfl hc').2
  have htest (j : ℕ) (hj : j ≤ D) :
      integerDistance ((suffix^[j] (P i)).eval d) < min (1/2) ε := by
    simpa only [Q, Equiv.symm_apply_apply] using h (e (i, ⟨j,Nat.lt_succ_of_le hj⟩))
  exact ⟨safe_of_suffix_tests _ (hP i) (fun j hj => (lt_min_iff.mp (htest j hj)).1),
    (lt_min_iff.mp (htest 0 (Nat.zero_le _))).2⟩

end NilBohr.Alweiss
end
end

/-! ## NilBohr.QuantitativeBohrPigeonhole -/

/-!
# The bounded-step simultaneous pigeonhole lemma of Section 2

The `M^d+1` torus points are placed in exactly `M^d` half-open boxes.
There is no extra endpoint bin, so the factorial in the quantitative bound
is precisely `(M^d)!`.
-/

section
noncomputable section

namespace NilBohr.QuantitativeBohr

def fractionalBin (M : ℕ) (hM : 0 < M) (x : ℝ) : Fin M :=
  ⟨Nat.floor ((M : ℝ) * Int.fract x), by
    apply (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg x))).mpr
    have hMR : (0 : ℝ) < M := by exact_mod_cast hM
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) hMR⟩

theorem same_fractionalBin_close (M : ℕ) (hM : 0 < M) (x y : ℝ)
    (h : fractionalBin M hM x = fractionalBin M hM y) :
    |Int.fract x - Int.fract y| < 1 / (M : ℝ) := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have heq := congrArg Fin.val h
  change Nat.floor ((M : ℝ) * Int.fract x) = Nat.floor ((M : ℝ) * Int.fract y) at heq
  have hxlo := Nat.floor_le (mul_nonneg hMR.le (Int.fract_nonneg x))
  have hxhi := Nat.lt_floor_add_one ((M : ℝ) * Int.fract x)
  have hylo := Nat.floor_le (mul_nonneg hMR.le (Int.fract_nonneg y))
  have hyhi := Nat.lt_floor_add_one ((M : ℝ) * Int.fract y)
  rw [heq] at hxlo hxhi
  rw [abs_lt]
  constructor
  · have hs : (M : ℝ) * (Int.fract y - Int.fract x) < 1 := by linarith
    have := (lt_div_iff₀ hMR).mpr (show (Int.fract y - Int.fract x) * (M : ℝ) < 1 by nlinarith)
    linarith
  · apply (lt_div_iff₀ hMR).mpr
    nlinarith

/-- Dirichlet's finite box argument, with an explicit positive step bound. -/
theorem bounded_step_simultaneous_approximation (d M : ℕ) (hM : 0 < M)
    (β : Fin d → ℝ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ M ^ d ∧ ∃ z : Fin d → ℤ,
      ∀ i, |(q : ℝ) * β i - (z i : ℝ)| < 1 / (M : ℝ) := by
  classical
  let f : Fin (M ^ d + 1) → Fin d → Fin M :=
    fun j i => fractionalBin M hM ((j.val : ℝ) * β i)
  have hc : Fintype.card (Fin d → Fin M) < Fintype.card (Fin (M ^ d + 1)) := by
    simp
  obtain ⟨x, y, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  have hordered : ∃ x y : Fin (M ^ d + 1), x < y ∧ f x = f y := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨x, y, hlt, heq⟩
    · exact ⟨y, x, hgt, heq.symm⟩
  obtain ⟨a, b, hab, heq⟩ := hordered
  have habv : a.val < b.val := hab
  refine ⟨b.val - a.val, by omega, by have := b.isLt; omega,
    (fun i => ⌊(b.val : ℝ) * β i⌋ - ⌊(a.val : ℝ) * β i⌋), ?_⟩
  intro i
  have hclose := same_fractionalBin_close M hM ((b.val : ℝ) * β i)
    ((a.val : ℝ) * β i) (congrFun heq.symm i)
  simpa only [Nat.cast_sub habv.le, Int.cast_sub, Int.fract, sub_mul, sub_sub_sub_comm]
    using hclose

theorem bounded_step_simultaneous_approximation_le (d M : ℕ) (hM : 0 < M)
    (β : Fin d → ℝ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ M ^ d ∧ ∃ z : Fin d → ℤ,
      ∀ i, |(q : ℝ) * β i - (z i : ℝ)| ≤ 1 / (M : ℝ) := by
  obtain ⟨q, hq, hqb, z, hz⟩ := bounded_step_simultaneous_approximation d M hM β
  exact ⟨q, hq, hqb, z, fun i => (hz i).le⟩

end NilBohr.QuantitativeBohr
end
end

/-! ## NilBohr.AlweissGraph -/

/-!
# From a finite-dimensional orbit closure to the phase configuration

The orbit condition has no distinguished coordinate or phase pattern.
It asks for arbitrarily many free coordinates, whose variation is accompanied
by linear changes in boundedly many other coordinates. The dimension bound
must precede the number of free coordinates. The proof below uses a box
partition on the dependent coordinates only.
-/

section
noncomputable section
namespace NilBohr.Alweiss
open Finset QuantitativeBohr

/-- The number of boxes along each dependent circle. -/
def bins (C : ℕ) : ℕ := 1000000000000 * (C + 1)

theorem bins_pos (C : ℕ) : 0 < bins C := by unfold bins; positivity

/-- One block of free indices, together with at most `C` dependent indices.
The column `A i` describes the response to changing coordinate `i`.
Coordinates outside the listed dependent indices do not change. -/
structure Graph (C : ℕ) where
  free : Finset ℕ
  dep : Fin C → ℕ
  A : ℕ → ℕ → ℝ
  zero : ∀ i j, j ∉ univ.image dep → A i j = 0

/-- Coordinates on the graph, including the change at dependent indices. -/
def Graph.point {C : ℕ} (G : Graph C) (x : ℕ → ℝ) (j : ℕ) :=
  x j + ∑ i ∈ G.free, x i * G.A i j

/-- A finite-dimensional joint density input. The bound `C` can depend on
the previous prefix and the test complexity. It cannot grow with the number
of requested free coordinates. The matrix and the list of dependent
coordinates may depend on the real test coefficients. -/
def GraphInput : Prop :=
  ∀ (s : Prefix) (k : ℕ), ∃ C : ℕ, ∀ L : ℕ, ∃ t : Prefix, s.Extends t ∧
    ∀ m : ℕ, 0 < m → m ≤ k → ∀ P : Fin m → SpecialGP, (∀ i, complexity (P i) ≤ k) →
      ∃ G : Graph C, G.free ⊆ range t.len ∧ L ≤ G.free.card ∧
      ∀ x : ℕ → ℝ, (∀ j, j ∉ G.free → x j = 0) → ∀ ε : ℝ, 0 < ε →
        ∃ d : ℕ, 0 < d ∧
          (∀ i, Safe (P i) d ∧ integerDistance ((P i).eval d) < ε) ∧
          ∃ z : ℕ → ℤ, ∀ j, j < t.len →
            |(d : ℝ) * t.freq j - z j - G.point x j| ≤ ε

/-- A bin contains an index and 20,000 further indices. -/
theorem same_box {C : ℕ} (G : Graph C)
    (hn : bins C ^ C * 20000 < G.free.card) :
    ∃ i ∈ G.free, ∃ J : Finset ℕ, J ⊆ G.free ∧ i ∉ J ∧ J.card = 20000 ∧
      ∀ a ∈ J, ∀ j ∈ univ.image G.dep,
        |Int.fract (G.A a j / 2000000) - Int.fract (G.A i j / 2000000)| ≤
          1 / (bins C : ℝ) := by
  let b (a : ℕ) (j : Fin C) :=
    fractionalBin (bins C) (bins_pos C) (G.A a (G.dep j) / 2000000)
  have hc : (univ : Finset (Fin C → Fin (bins C))).card * 20000 < G.free.card := by
    simpa using hn
  obtain ⟨y, _, hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := G.free) (f := b) (fun a _ => mem_univ (b a)) hc
  let T := G.free.filter (fun a => b a = y)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < T.card from lt_trans (by decide) hy)
  have he : 20000 ≤ (T.erase i).card := by
    rw [card_erase_of_mem hi]
    change 20000 < T.card at hy
    omega
  obtain ⟨J, hJ, hj⟩ := exists_subset_card_eq he
  have hm (a : ℕ) (ha : a ∈ J) := mem_filter.mp (mem_erase.mp (hJ ha)).2
  refine ⟨i, (mem_filter.mp hi).1, J, fun a ha => (hm a ha).1,
    fun h => (mem_erase.mp (hJ h)).1 rfl, hj, ?_⟩
  intro a ha j hdep
  obtain ⟨u, _, rfl⟩ := mem_image.mp hdep
  exact (same_fractionalBin_close _ (bins_pos C) _ _
    (congrFun ((hm a ha).2.trans (mem_filter.mp hi).2.symm) u)).le

/-- A signed sum of elementary displacements. -/
def spike (i : ℕ) (J : Finset ℕ) (j : ℕ) : ℝ :=
  (if j ∈ J then 1 / 2000000 else 0) - (if j = i then 1 / 100 else 0)

theorem spike_sum (i : ℕ) (J : Finset ℕ) (hJ : J.card = 20000) (N : ℕ) :
    ∑ j ∈ range N, |spike i J j| ≤ 1 / 50 := by
  have hle (j : ℕ) : |spike i J j| ≤
      (if j ∈ J then (1 / 2000000 : ℝ) else 0) +
      (if j = i then (1 / 100 : ℝ) else 0) := by
    unfold spike
    split_ifs <;> norm_num
  refine (sum_le_sum fun j _ => hle j).trans ?_
  rw [sum_add_distrib, sum_ite_mem, sum_ite_eq', sum_const, nsmul_eq_mul]
  have hc : ((range N ∩ J).card : ℝ) ≤ 20000 := by
    exact_mod_cast (Finset.card_le_card inter_subset_right).trans_eq hJ
  split <;> linarith

theorem spike_image {C : ℕ} (G : Graph C) {i : ℕ} (hi : i ∈ G.free)
    {J : Finset ℕ} (hJ : J ⊆ G.free) (hj : J.card = 20000) (j : ℕ) :
    G.point (spike i J) j = spike i J j +
      ∑ a ∈ J, (G.A a j / 2000000 - G.A i j / 2000000) := by
  have hid (a : ℕ) : spike i J a * G.A a j =
      (if a ∈ J then G.A a j / 2000000 else 0) -
      (if a = i then G.A a j / 100 else 0) := by
    unfold spike
    split_ifs <;> ring
  unfold Graph.point
  simp_rw [hid]
  rw [sum_sub_distrib, sum_ite_mem, Finset.inter_eq_right.mpr hJ,
    sum_ite_eq', ite_eq_left hi, sum_sub_distrib, sum_const, hj, nsmul_eq_mul]
  push_cast
  ring

theorem graph_spike {C : ℕ} (G : Graph C)
    (hn : bins C ^ C * 20000 < G.free.card) :
    ∃ i ∈ G.free, ∃ J : Finset ℕ, J ⊆ G.free ∧ i ∉ J ∧ J.card = 20000 ∧
      ∃ u : ℕ → ℤ, ∀ j, |G.point (spike i J) j - u j - spike i J j| ≤
        if j ∈ univ.image G.dep then (20000 : ℝ) / bins C else 0 := by
  obtain ⟨i, hi, J, hJ, hni, hj, hc⟩ := same_box G hn
  let u (j : ℕ) := ∑ a ∈ J, (⌊G.A a j / 2000000⌋ - ⌊G.A i j / 2000000⌋)
  refine ⟨i, hi, J, hJ, hni, hj, u, ?_⟩
  intro j
  rw [spike_image G hi hJ hj]
  by_cases hd : j ∈ univ.image G.dep
  · rw [ite_eq_left hd]
    have he : spike i J j + ∑ a ∈ J, (G.A a j / 2000000 - G.A i j / 2000000) -
        (u j : ℝ) - spike i J j =
        ∑ a ∈ J, (Int.fract (G.A a j / 2000000) - Int.fract (G.A i j / 2000000)) := by
      unfold u
      push_cast
      simp only [Int.fract, sum_sub_distrib]
      ring
    rw [he]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a ha => hc a ha j hd).trans ?_)
    rw [sum_const, hj, nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)
  · have hz (a : ℕ) := G.zero a j hd
    simp [u, hz, hd]

theorem graph_error_bound (C : ℕ) :
    ((C : ℝ) + 1) * (20000 / (bins C : ℝ)) ≤ 1 / 10000000 := by
  have hp : (0 : ℝ) < bins C := Nat.cast_pos.mpr (bins_pos C)
  rw [← mul_div_assoc, div_le_iff₀ hp]
  unfold bins
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) C]

theorem graph_error_sum (C N : ℕ) (dep : Fin C → ℕ) :
    ∑ j ∈ range N, (if j ∈ univ.image dep then (20000 : ℝ) / bins C else 0)
      ≤ 1 / 10000000 := by
  have hc : (range N ∩ univ.image dep).card ≤ C :=
    (card_le_card inter_subset_right).trans (card_image_le.trans (by simp))
  rw [sum_ite_mem, sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans (graph_error_bound C)
  exact (Nat.cast_le.mpr hc).trans (by linarith)

theorem graph_error (C : ℕ) : (20000 : ℝ) / bins C ≤ 1 / 10000000 := by
  apply le_trans _ (graph_error_bound C)
  exact le_mul_of_one_le_left (by positivity) (by simp)

theorem fromGraph (h : GraphInput) : PointwiseInput := by
  intro s k
  obtain ⟨C, hC⟩ := h s k
  obtain ⟨t, he, ht⟩ := hC (bins C ^ C * 20000 + 1)
  refine ⟨t, he, ?_⟩
  intro m hm hmk P hp
  obtain ⟨G, hsub, hcard, horbit⟩ := ht m hm hmk P hp
  obtain ⟨i, hi, J, hJ, hni, hj, u, hu⟩ := graph_spike G hcard
  have hs (j : ℕ) (hj' : j ∉ G.free) : spike i J j = 0 := by
    have hj₁ : j ∉ J := fun hmem => hj' (hJ hmem)
    have hj₂ : j ≠ i := fun heq => hj' (heq.symm ▸ hi)
    simp [spike, hj₁, hj₂]
  let ε := min (1 / ((k : ℝ) + 1)) (1 / (10000000 * ((t.len : ℝ) + 1)))
  have hε : 0 < ε := by unfold ε; positivity
  have heps : ((t.len : ℝ) + 1) * ε ≤ 1 / 10000000 := by
    have hh : ε ≤ 1 / (10000000 * ((t.len : ℝ) + 1)) := min_le_right _ _
    have ht' := (le_div_iff₀ (by positivity)).mp hh
    linarith
  have heps' : ε ≤ 1 / 10000000 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) t.len]
  obtain ⟨d, hd, htest, z, hphase⟩ := horbit (spike i J) hs ε hε
  let w (j : ℕ) := (d : ℝ) * t.freq j - ((z j + u j : ℤ) : ℝ)
  have herr (j : ℕ) (hjt : j < t.len) :
      |w j - spike i J j| ≤ ε +
        if j ∈ univ.image G.dep then (20000 : ℝ) / bins C else 0 := by
    rw [show w j - spike i J j =
        ((d : ℝ) * t.freq j - z j - G.point (spike i J) j) +
        (G.point (spike i J) j - u j - spike i J j) by unfold w; push_cast; ring]
    exact (abs_add_le _ _).trans (add_le_add (hphase j hjt) (hu j))
  have hclose (j : ℕ) (hjt : j < t.len) : |w j - spike i J j| ≤ 1 / 5000000 := by
    refine (herr j hjt).trans ?_
    split <;> linarith [graph_error C]
  have hit : i < t.len := mem_range.mp (hsub hi)
  refine ⟨d, ⟨hd, le_rfl, i, fun j => z j + u j, w, hit, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j _
    exact (sub_add_cancel _ _).symm
  · have hh := hclose i hit
    simp [spike, hni] at hh
    linarith
  · intro j hjt hji
    have hsmall : |spike i J j| ≤ 1 / 2000000 := by
      unfold spike
      rw [ite_eq_right hji]
      split <;> norm_num
    have ht' : |w j| ≤ |w j - spike i J j| + |spike i J j| := by
      simpa using abs_add_le (w j - spike i J j) (spike i J j)
    linarith [hclose j hjt]
  · have hsum : ∑ j ∈ range t.len, |w j - spike i J j| ≤ 1 / 5000000 := by
      refine (sum_le_sum fun j hj' => herr j (mem_range.mp hj')).trans ?_
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      linarith [graph_error_sum C t.len G.dep]
    refine le_trans (b := ∑ j ∈ range t.len, (|w j - spike i J j| + |spike i J j|)) ?_ ?_
    · apply sum_le_sum
      intro j _
      simpa using abs_add_le (w j - spike i J j) (spike i J j)
    · rw [sum_add_distrib]
      linarith [spike_sum i J hj t.len]
  · intro a
    exact ⟨(htest a).1, (htest a).2.trans_le (min_le_left _ _)⟩

/-- The finite-dimensional graph estimate is sufficient for the seed.
The graph estimate is proved from the circle tower in `AlweissTowers`. -/
theorem seed_of_graph (h : GraphInput) :
    ∃ E : Set ℕ, NilBohrRecurrent E ∧ ¬ TwoLarge E :=
  seed (fromPrefix (fromPointwise (fromGraph h)))

end NilBohr.Alweiss
end
end

/-! ## NilBohr.AlweissOrbit -/

/-!
# The Alweiss construction from two properties of nilrotations

A dimension bound for the minimal systems realizing matrix dilations is
uniform in the entries of the matrix. A second bound controls the dimensions
of torus factors of these systems. The joint return fiber and its factor map
are constructed in `AlweissJoining`. The proof does not require quantitative
equidistribution.
-/

section
noncomputable section
namespace NilBohr.Alweiss

open ProLimits NilSystems TopologicalReturnTimes SizeFunction ReverseModels
open WeightedMatrices PolynomialRounding TopologicalSpace

/-- A nilrotation on a space of dimension at most `D`. -/
def IsNilDim (D : ℕ) : SystemClass := fun X _ T =>
  ∃ M : Nilrotation, Module.finrank ℝ M.E ≤ D ∧
    ∃ e : X ≃ₜ (M.G ⧸ M.Γ), ∀ x, e (T x) = M.g • e x

/-- A strengthening of `OrbitInput IsNil`. Only the ambient dimension
and the dilation exponents enter the bound, independently of the entries. -/
def BoundedOrbitInput : Prop :=
  ∀ V : ℕ, ∃ D : ℕ, ∀ n : ℕ, n ≤ V → ∀ a : Fin n → ℕ, StrictMono a →
    (∀ i, a i ≤ V) → ∀ B : Matrix (Fin n) (Fin n) ℝ, UnitUpper B →
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X)
      (_ : MetrizableSpace X) (_ : Nonempty X) (T : X ≃ₜ X),
        IsNilDim D X T ∧ ForwardMinimal T ∧ ∃ (x : X) (F : X → ℝ), Continuous F ∧
          ∀ d : ℕ, F (T^[d] x) = size (dilate a (d : ℝ) B)

theorem orbit_of_bounded (h : BoundedOrbitInput) : OrbitInput IsNil := by
  intro n a ha B hB
  obtain ⟨D, hD⟩ := h (n + Finset.univ.sup a)
  obtain ⟨X, τ, hc, hm, hn, T, ⟨M, _, e, he⟩, ht, hx⟩ :=
    hD n (Nat.le_add_right _ _) a ha
      (fun i => (Finset.le_sup (f := a) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)) B hB
  exact ⟨X, τ, hc, hm, hn, T, ⟨M, e, he⟩, ht, hx⟩

abbrev Torus (N : ℕ) := Fin N → UnitAddCircle

def torusPoint (N : ℕ) (x : ℕ → ℝ) : Torus N := fun i => (x i : UnitAddCircle)

/-- Recover real coordinate estimates from membership in a fiber. -/
theorem approximate_fiber {X : Type} [TopologicalSpace X] (T : X ≃ₜ X)
    {x : X} {F : X → ℝ} (hF : Continuous F) (hzero : F x = 0)
    {N : ℕ} {a y : ℕ → ℝ}
    (hjoint : (x, torusPoint N y) ∈ closure
      (Set.range fun n : ℕ => (T^[n+1] x, (n+1) • torusPoint N a)))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ d : ℕ, 0 < d ∧ F (T^[d] x) < δ ∧ ∃ z : ℕ → ℤ, ∀ j, j < N →
      |(d : ℝ) * a j - z j - y j| ≤ ε := by
  let U := F ⁻¹' Set.Iio δ
  let W := ⋂ i : Fin N, (fun b : Torus N => b i) ⁻¹' Metric.ball (torusPoint N y i) ε
  have hU : IsOpen U := isOpen_Iio.preimage hF
  have hW : IsOpen W := isOpen_iInter_of_finite fun i =>
    Metric.isOpen_ball.preimage (continuous_apply i)
  have hmem : (x, torusPoint N y) ∈ U ×ˢ W :=
    ⟨show F x < δ from hzero.trans_lt hδ, Set.mem_iInter.mpr fun i =>
      Metric.mem_ball_self hε⟩
  obtain ⟨_, ⟨h1, h2⟩, n, rfl⟩ := mem_closure_iff.mp hjoint _ (hU.prod hW) hmem
  let d := n + 1
  refine ⟨d, Nat.succ_pos _, h1, fun j => round ((d : ℝ) * a j - y j), ?_⟩
  intro j hj
  have hd : dist (d • (a j : UnitAddCircle)) (y j : UnitAddCircle) < ε :=
    Metric.mem_ball.mp (Set.mem_iInter.mp h2 ⟨j, hj⟩)
  rw [dist_eq_norm, ← AddCircle.coe_nsmul, nsmul_eq_mul, ← AddCircle.coe_sub,
    UnitAddCircle.norm_eq] at hd
  rw [sub_right_comm]
  exact hd.le

/-- A coordinate form of the torus rank bound. Independent new rotation
coordinates force the closed subgroup to contain a linear graph of
codimension at most `C`. The old coordinates are allowed to be dependent. -/
def GraphRankInput : Prop :=
  ∀ D : ℕ, ∀ s : Prefix, ∃ C : ℕ, ∀ t : Prefix, s.Extends t → IndependentTail s t →
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
      (T : X ≃ₜ X), IsNilDim D X T → ForwardMinimal T →
    ∀ H : AddSubgroup (Torus t.len), IsClosed (H : Set (Torus t.len)) →
    ∀ π : X → Torus t.len ⧸ H, Continuous π →
      (∀ y, π (T y) = π y + (torusPoint t.len t.freq : Torus t.len ⧸ H)) →
      ∃ G : Graph C, G.free ⊆ Finset.range t.len ∧ t.len ≤ G.free.card + C ∧
        ∀ x : ℕ → ℝ, (∀ j, j ∉ G.free → x j = 0) → torusPoint t.len (G.point x) ∈ H

theorem graph_of_orbits (horbit : BoundedOrbitInput) (hrank : GraphRankInput) :
    GraphInput := by
  intro s k
  obtain ⟨D, hD⟩ := horbit (k * (k + 1) * (k + 1))
  obtain ⟨C, hC⟩ := hrank D s
  refine ⟨C, ?_⟩
  intro L
  obtain ⟨t, hst, hlen, hind⟩ := independent_extension s (C + L)
  refine ⟨t, hst, ?_⟩
  intro m _ hmk P hP
  obtain ⟨n, hn, a, B, ha, hb, hB, hdec⟩ := bounded_decoder (D := k) P
    (fun i => (degree_le_complexity (P i)).trans (hP i))
  have hm : m * (k + 1) * (k + 1) ≤ k * (k + 1) * (k + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmk)
  obtain ⟨X, τ, hc, hmtr, hne, T, hT, hmin, x, F, hF, hvalue⟩ :=
    hD n (hn.trans hm) a ha (fun i => (hb i).trans hm) B hB
  have hzero : F x = 0 := by
    simpa only [Function.iterate_zero_apply, Nat.cast_zero, dilate_zero a ha B hB,
      size_one] using hvalue 0
  obtain ⟨H, π, hH, hπ, hfactor, hfiber⟩ :=
    joint_fiber T hmin (torusPoint t.len t.freq) x
  obtain ⟨G, hfree, hcount, hgraph⟩ := hC t hst hind X T hT hmin H hH π hπ hfactor
  refine ⟨G, hfree, by omega, ?_⟩
  intro y hy ε hε
  have hδ : 0 < (min (1/2) ε)^2 := by positivity
  obtain ⟨d, hd, hsmall, hz⟩ :=
    approximate_fiber T hF hzero (hfiber _ (hgraph y hy)) hε hδ
  rw [hvalue] at hsmall
  exact ⟨d, hd, hdec d hd ε hε hsmall, hz⟩

theorem seed_of_orbits (horbit : BoundedOrbitInput) (hrank : GraphRankInput) :
    ∃ E : Set ℕ, NilBohrRecurrent E ∧ ¬ TwoLarge E :=
  seed_of_graph (graph_of_orbits horbit hrank)

end NilBohr.Alweiss
end
end

/-! ## NilBohr.AlweissSeparation -/

/-! # Integer characters separate closed subgroups of a torus

A continuous function invariant by the subgroup has no Fourier coefficient
outside its annihilator. Apply uniqueness to the difference of two translates
of the distance to the subgroup. Only a zero series is summed pointwise.
-/

section
noncomputable section
namespace NilBohr.Alweiss
open UnitAddTorus AddCircle MeasureTheory Metric Set
variable {N : ℕ}

private theorem mult_add (w : Fin N → ℤ) (z y : UnitAddTorus (Fin N)) :
    mFourier w (z+y) = mFourier w z * mFourier w y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private theorem mult_one (w : Fin N → ℤ) (z : UnitAddTorus (Fin N)) :
    mFourier w z = 1 ↔ ∑ j, w j • z j = 0 := by
  have h (s : Finset (Fin N)) :
      ∏ j ∈ s, fourier (w j) (z j) = (toCircle (∑ j ∈ s, w j • z j) : ℂ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, ih, Finset.sum_insert hi, toCircle_add,
        Circle.coe_mul, fourier_apply]
  change ∏ j, fourier (w j) (z j) = 1 ↔ _
  rw [h]
  refine ⟨fun hh => injective_toCircle one_ne_zero ?_, fun hh => by simp [hh]⟩
  exact Subtype.ext (by simpa using hh)

section
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem translation (f : UnitAddTorus (Fin N) → ℂ)
    (b : UnitAddTorus (Fin N)) (w : Fin N → ℤ) :
    mFourierCoeff f w =
      mFourier (-w) b * mFourierCoeff (fun z => f (b + z)) w := by
  unfold mFourierCoeff
  rw [← integral_add_left_eq_self (fun z => mFourier (-w) z • f z) b]
  simp only [mult_add, smul_eq_mul, mul_assoc, integral_const_mul]

private theorem subtract (f g : C(UnitAddTorus (Fin N), ℂ)) (w : Fin N → ℤ) :
    mFourierCoeff (f-g) w = mFourierCoeff f w - mFourierCoeff g w := by
  simp only [mFourierCoeff, ContinuousMap.sub_apply, smul_sub]
  exact integral_sub
    (((mFourier (-w)).continuous.smul f.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    (((mFourier (-w)).continuous.smul g.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _))

end

theorem separate (H : AddSubgroup (Fin N → UnitAddCircle))
    (hc : IsClosed (H : Set (Fin N → UnitAddCircle))) (x : Fin N → UnitAddCircle)
    (hx : x ∉ H) :
    ∃ w : Fin N → ℤ, (∀ b ∈ H, ∑ j, w j • b j = 0) ∧ ∑ j, w j • x j ≠ 0 := by
  classical
  let f : C(UnitAddTorus (Fin N), ℂ) :=
    ⟨fun z => (infDist z (H : Set (Fin N → UnitAddCircle)) : ℂ),
      Complex.continuous_ofReal.comp (continuous_infDist_pt _)⟩
  let g : C(UnitAddTorus (Fin N), ℂ) :=
    ⟨fun z => f (x + z), f.continuous.comp (continuous_const.add continuous_id)⟩
  have hf (b : Fin N → UnitAddCircle) (hb : b ∈ H) :
      (fun z => f (b+z)) = f := by
    have he : (fun z => b + z) '' (H : Set (Fin N → UnitAddCircle)) = H := by
      ext z
      exact ⟨by rintro ⟨y,hy,rfl⟩; exact H.add_mem hb hy,
        fun hz => ⟨z-b,H.sub_mem hz hb,add_sub_cancel _ _⟩⟩
    funext z
    apply congrArg Complex.ofReal
    have h := infDist_image (x := z) (t := (H : Set (Fin N → UnitAddCircle)))
      (isometry_add_left b)
    rwa [he] at h
  by_contra! hn
  have hcoeff (w : Fin N → ℤ) : mFourierCoeff (f-g) w = 0 := by
    rw [subtract, sub_eq_zero]
    by_cases hw : ∀ b ∈ H, ∑ j, (-w) j • b j = 0
    · have he := translation f x w
      rw [(mult_one _ _).mpr (hn (-w) hw), one_mul] at he
      exact he
    push Not at hw
    obtain ⟨b,hb,hb'⟩ := hw
    have hm : mFourier (-w) b ≠ 1 := mt (mult_one _ _).mp hb'
    have vanish (a : UnitAddTorus (Fin N) → ℂ) (ha : (fun z => a (b + z)) = a) :
        mFourierCoeff a w = 0 := by
      have he := translation a b w
      rw [ha] at he
      by_contra hz
      exact hm (mul_right_cancel₀ hz (he.symm.trans (one_mul _).symm))
    rw [vanish _ (hf b hb), vanish g ?_]
    funext z
    change f (x + (b + z)) = f (x + z)
    rw [add_left_comm]
    exact congrFun (hf b hb) (x+z)

  have hs : Summable (mFourierCoeff (f-g)) := by
    rw [show mFourierCoeff (f-g) = 0 from funext hcoeff]
    exact summable_zero
  have hts := hasSum_mFourier_series_apply_of_summable (f := f-g) hs 0
  simp only [hcoeff, zero_smul, ContinuousMap.sub_apply] at hts
  have ht := sub_eq_zero.mp (hts.unique hasSum_zero)
  change f 0 = f (x + 0) at ht
  rw [add_zero] at ht
  apply hx
  apply (hc.mem_iff_infDist_zero ⟨0,H.zero_mem⟩).mpr
  exact (Complex.ofReal_injective ht.symm).trans (infDist_zero_of_mem H.zero_mem)

end NilBohr.Alweiss
end
end

/-! ## NilBohr.AlweissAnnihilator -/

/-! # The real annihilator of the integral relations -/

section
namespace NilBohr.Alweiss
open AddCircle

theorem subspace_from_span {N C : ℕ} (H : AddSubgroup (Torus N))
    (hc : IsClosed (H : Set (Torus N))) (W : Submodule ℝ (Fin N → ℝ))
    (hw : Module.finrank ℝ W ≤ C)
    (hsub : ∀ w : Fin N → ℤ, (∀ b ∈ H, ∑ j, w j • b j = 0) →
      (fun j => (w j : ℝ)) ∈ W) :
    ∃ V : Submodule ℝ (Fin N → ℝ), Module.finrank ℝ ((Fin N → ℝ) ⧸ V) ≤ C ∧
      ∀ v ∈ V, (fun i => (v i : UnitAddCircle)) ∈ H := by
  let b := Module.finBasis ℝ W
  let F : (Fin N → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ W) → ℝ) :=
    { toFun := fun v i => ∑ j, (b i).val j * v j
      map_add' := by
        intro x y
        ext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        ext i
        simp [Finset.mul_sum, mul_left_comm] }
  refine ⟨LinearMap.ker F, ?_, ?_⟩
  · rw [LinearEquiv.finrank_eq F.quotKerEquivRange]
    exact (Submodule.finrank_le _).trans (by simpa using hw)
  intro v hv
  by_contra hn
  obtain ⟨w, hw', hne⟩ := separate H hc _ hn
  apply hne
  let u : W := ⟨fun j => (w j : ℝ), hsub w hw'⟩
  let L : W →ₗ[ℝ] ℝ :=
    { toFun := fun t => ∑ j, t.val j * v j
      map_add' := by intro x y; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro r x; simp [mul_assoc, Finset.mul_sum] }
  have hz (i) : L (b i) = 0 := congrFun (LinearMap.mem_ker.mp hv) i
  have hzero : L u = 0 := by
    rw [← b.sum_repr u, map_sum]
    simp only [map_smul, hz, smul_zero, Finset.sum_const_zero]
  change ∑ j, (w j : ℝ) * v j = 0 at hzero
  let q : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _
  have he := congrArg q hzero
  simp only [map_sum, ← zsmul_eq_mul, map_zsmul, map_zero] at he
  exact he

end NilBohr.Alweiss
end

/-! ## NilBohr.AlweissTowerDefs -/

/-!
# Towers of commuting circle extensions

At each stage the circle acts transitively on every fiber and commutes
with the dynamics. Freeness and minimality of the ambient spaces are not
required.
-/

section
noncomputable section
namespace NilBohr.Alweiss

def CircleStep (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (T : X ≃ₜ X) (S : Y ≃ₜ Y) : Prop :=
  ∃ (p : X → Y) (τ : UnitAddCircle → X → X), Continuous p ∧
    (∀ x, p (T x) = S (p x)) ∧ Continuous (Function.uncurry τ) ∧
    (∀ x, τ 0 x = x) ∧ (∀ a b x, τ (a+b) x = τ a (τ b x)) ∧
    (∀ a x, τ a (T x) = T (τ a x)) ∧
    (∀ x y, p x = p y → ∃ a, τ a x = y)

inductive CircleTower : ℕ → (X : Type) → [TopologicalSpace X] → (X ≃ₜ X) → Prop
  | base {X : Type} [TopologicalSpace X] [Subsingleton X] (T : X ≃ₜ X) : CircleTower 0 X T
  | step {k : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      [CompactSpace Y] [T2Space Y] {T : X ≃ₜ X} {S : Y ≃ₜ Y}
      (h : CircleStep X Y T S) (hY : CircleTower k Y S) : CircleTower (k + 1) X T

end NilBohr.Alweiss
end
end

/-! ## NilBohr.AlweissTowerMinimal -/

/-!
# Minimal orbit models inside a tower

A minimal subsystem below the given point always lifts to a minimal
subsystem upstairs through the given point. Choose any minimal subsystem
over the one below, then translate it in the circle direction.
-/

section
noncomputable section
namespace NilBohr.Alweiss

open Function Set ClopenCorrespondence

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A minimal subsystem presented by an embedding. -/
structure Submodel (R : Z ≃ₜ Z) (T : X ≃ₜ X) (g : Z → X) : Prop where
  minimal : ForwardMinimal R
  cont : Continuous g
  inj : Injective g
  intertwines : Semiconj g R T

/-- Pass to the image, taking account of all possible coincidences. -/
theorem minimal_image (R : Z ≃ₜ Z) (hR : ForwardMinimal R) (S : Y ≃ₜ Y)
    {q : Z → Y} (hq : Continuous q) (hs : Semiconj q R S) :
    ∃ S' : range q ≃ₜ range q, Submodel S' S Subtype.val ∧
      Semiconj (rangeFactorization q) R S' := by
  have he : range q = S ⁻¹' range q := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨R z, hs z⟩
    · rintro ⟨z, hz⟩
      refine ⟨R.symm z, S.injective ?_⟩
      rw [← hs, R.apply_symm_apply, hz]
  let S' := S.sets he
  have h' : Semiconj (rangeFactorization q) R S' := fun z => Subtype.ext (hs z)
  refine ⟨S', ⟨?_, continuous_subtype_val, Subtype.val_injective, fun _ => rfl⟩, h'⟩
  intro y U hu hne
  obtain ⟨z, hz⟩ := rangeFactorization_surjective y
  obtain ⟨u, hu'⟩ := hne
  obtain ⟨v, hv⟩ := rangeFactorization_surjective u
  obtain ⟨n, hn, h⟩ := hR z _ (hu.preimage hq.rangeFactorization) ⟨v, show rangeFactorization q v ∈ U by rwa [hv]⟩
  refine ⟨n, hn, ?_⟩
  change rangeFactorization q (R^[n] z) ∈ U at h
  rwa [h'.iterate_right n z, hz] at h

/-- Every point of a circle tower belongs to a compact minimal subsystem. -/
theorem CircleTower.minimal_model {k : ℕ} {T : X ≃ₜ X} (h : CircleTower k X T)
    [instc : CompactSpace X] [instt : T2Space X] (x : X) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : CompactSpace Z) (_ : T2Space Z)
      (R : Z ≃ₜ Z) (g : Z → X), Submodel R T g ∧ ∃ z, g z = x := by
  revert instc instt x
  induction h with
  | base T =>
    intro _ _ x
    refine ⟨_, inferInstance, inferInstance, inferInstance, T, id,
      ⟨?_, continuous_id, injective_id, fun _ => rfl⟩, x, rfl⟩
    intro z U _ hne
    obtain ⟨u, hu⟩ := hne
    exact ⟨1, by decide, Subsingleton.elim u (T^[1] z) ▸ hu⟩
  | @step k X Y _ _ _ _ T S h _ ih =>
    intro _ _ x
    obtain ⟨p, τ, hp, hs, hτ, h0, hadd, ht, hf⟩ := h
    obtain ⟨Z, _, _, _, R, g, hg, z, hz⟩ := ih (p x)
    have hsemi : Semiconj p T S := hs
    have hr : IsClosed (range g) := isCompact_range hg.cont |>.isClosed
    have hsub : closure (range fun n : ℕ => T^[n+1] x) ⊆ p ⁻¹' range g := by
      apply closure_minimal _ (hr.preimage hp)
      rintro _ ⟨n, rfl⟩
      refine ⟨R^[n+1] z, ?_⟩
      rw [hg.intertwines.iterate_right, hz, hsemi.iterate_right]
    obtain ⟨M, hm, hc, hne, U, huv, hu⟩ := orbit_subsystem T x
    let : CompactSpace M := isCompact_iff_compactSpace.mp hc.isCompact
    have hpx : p x ∈ p '' M := by
      obtain ⟨a, ha⟩ := hne
      obtain ⟨w, hw⟩ := hsub (hm ha)
      by_contra he
      have hopen := (hc.isCompact.image hp).isClosed.isOpen_compl.preimage hg.cont
      obtain ⟨n, _, hn⟩ := hg.minimal w _ hopen ⟨z, show g z ∉ p '' M by rwa [hz]⟩
      have hmem := (U^[n] (⟨a,ha⟩ : M)).property
      rw [huv.iterate_right] at hmem
      apply hn
      refine ⟨_, hmem, ?_⟩
      rw [hg.intertwines.iterate_right, hw, hsemi.iterate_right]
    obtain ⟨a, ha, he⟩ := hpx
    obtain ⟨u, hux⟩ := hf a x he
    have hl (y : X) : τ (-u) (τ u y) = y := by rw [← hadd, neg_add_cancel, h0]
    have hi : Injective (τ u) := LeftInverse.injective hl
    have hcont : Continuous (τ u) := hτ.comp (continuous_const.prodMk continuous_id)
    refine ⟨M, inferInstance, inferInstance, inferInstance, U, τ u ∘ Subtype.val,
      ⟨hu, hcont.comp continuous_subtype_val, hi.comp Subtype.val_injective, ?_⟩,
      ⟨a,ha⟩, hux⟩
    intro b
    exact (congrArg (τ u) (huv b)).trans (ht u b.val)

end NilBohr.Alweiss
end
end

/-! ## NilBohr.AlweissVertical -/

/-!
# Integer relations on vertical increments of eigenfunctions

Inside a minimal subsystem, the vertical shifts and the increments of a
circle-valued eigenfunction form a closed subgroup of the two-torus. A
separating character yields the required relation. This works without
deciding whether the vertical stabilizer is finite or the whole circle.
-/

section
noncomputable section
namespace NilBohr.Alweiss

open Set Function

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]

def Vertical (g : Z → X) (τ : UnitAddCircle → X → X) (f : Z → UnitAddCircle)
    (m n : ℤ) : Prop :=
  ∀ a z y, τ a (g z) = g y → m • (f y - f z) = n • a

variable [CompactSpace Z] [T2Space X] {R : Z ≃ₜ Z} {T : X ≃ₜ X} {g : Z → X}

theorem vertical_relation (hg : Submodel R T g) (z₀ : Z) (τ : UnitAddCircle → X → X)
    (hτ : Continuous (uncurry τ)) (h0 : ∀ x, τ 0 x = x)
    (hadd : ∀ a b x, τ (a+b) x = τ a (τ b x)) (ht : ∀ a x, τ a (T x) = T (τ a x))
    {f : Z → UnitAddCircle} (hf : Continuous f)
    {u : UnitAddCircle} (he : ∀ z, f (R z) = f z + u) :
    ∃ m n : ℤ, m ≠ 0 ∧ Vertical g τ f m n := by
  let K := range (fun z => (g z, f z))
  have hK : IsClosed K := (isCompact_range (hg.cont.prodMk hf)).isClosed
  let G (b : Fin 2 → UnitAddCircle) (z : Z) := (τ (b 0) (g z), f z + b 1)
  have hG (b : Fin 2 → UnitAddCircle) : Continuous (G b) :=
    (hτ.comp (continuous_const.prodMk hg.cont)).prodMk (hf.add continuous_const)
  have hall (b : Fin 2 → UnitAddCircle) (z : Z) (hz : G b z ∈ K) : ∀ y, G b y ∈ K := by
    have hinv : MapsTo R (G b ⁻¹' K) (G b ⁻¹' K) := by
      intro y hy
      obtain ⟨w, hw⟩ := hy
      have h1 : g w = τ (b 0) (g y) := congrArg Prod.fst hw
      have h2 : f w = f y + b 1 := congrArg Prod.snd hw
      refine ⟨R w, Prod.ext ?_ ?_⟩
      · change g (R w) = τ (b 0) (g (R y))
        rw [hg.intertwines, hg.intertwines, ht, h1]
      · change f (R w) = f (R y) + b 1
        rw [he, he, h2, add_right_comm]
    intro y
    by_contra h
    obtain ⟨n, _, hn⟩ := hg.minimal z _ (hK.preimage (hG b)).isOpen_compl ⟨y, h⟩
    exact hn (hinv.iterate n hz)
  let H : AddSubgroup (Fin 2 → UnitAddCircle) := {
    carrier := {b | G b z₀ ∈ K}
    zero_mem' := ⟨z₀, by simp [G, h0]⟩
    add_mem' := by
      intro b c hb hc
      obtain ⟨w, hw⟩ := hall c z₀ hc z₀
      obtain ⟨v, hv⟩ := hall b z₀ hb w
      have h1 : g w = τ (c 0) (g z₀) := congrArg Prod.fst hw
      have h2 : f w = f z₀ + c 1 := congrArg Prod.snd hw
      refine ⟨v, hv.trans ?_⟩
      simp only [G, h1, h2, Pi.add_apply, hadd, add_assoc, add_comm (c 1) (b 1)]
    neg_mem' := by
      intro b hb
      obtain ⟨w, hw⟩ := hall b z₀ hb z₀
      have h1 : g w = τ (b 0) (g z₀) := congrArg Prod.fst hw
      have h2 : f w = f z₀ + b 1 := congrArg Prod.snd hw
      apply hall (-b) w _ z₀
      exact ⟨z₀, by simp [G, h1, h2, ← hadd, h0]⟩ }
  have hc : IsClosed (H : Set (Fin 2 → UnitAddCircle)) := by
    have h0c : Continuous (fun b : Fin 2 → UnitAddCircle => b 0) := continuous_apply _
    have h1c : Continuous (fun b : Fin 2 → UnitAddCircle => b 1) := continuous_apply _
    have hg' : Continuous (fun b : Fin 2 → UnitAddCircle => G b z₀) :=
      (hτ.comp (h0c.prodMk (continuous_const (y := g z₀)))).prodMk
        ((continuous_const (y := f z₀)).add h1c)
    exact hK.preimage hg'
  let c : UnitAddCircle := ((1/2 : ℝ) : UnitAddCircle)
  have hne : c ≠ 0 := by
    intro hc'
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hc'
    rw [zsmul_eq_mul, mul_one] at hn
    have hlt : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
    have hgt : 0 < n := by exact_mod_cast (show 0 < (n : ℝ) by linarith)
    omega
  let b : Fin 2 → UnitAddCircle := ![0, c]
  have hb : b ∉ H := by
    intro h
    obtain ⟨w, hw⟩ := hall b z₀ h z₀
    have h1 : g w = τ 0 (g z₀) := congrArg Prod.fst hw
    have h2 : f w = f z₀ + c := congrArg Prod.snd hw
    rw [h0] at h1
    rw [hg.inj h1] at h2
    exact hne (add_left_cancel (h2.symm.trans (add_zero _).symm))
  obtain ⟨w, hw, hne'⟩ := separate H hc b hb
  refine ⟨w 1, - w 0, ?_, ?_⟩
  · intro h
    exact hne' (by simp [Fin.sum_univ_two, b, h])
  intro a z y hy
  let d : Fin 2 → UnitAddCircle := ![a, f y - f z]
  have hd : d ∈ H := by
    apply hall d z _ z₀
    exact ⟨y, by simp [G, d, hy]⟩
  have h := hw d hd
  rw [Fin.sum_univ_two] at h
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_right h

end NilBohr.Alweiss
end
end

/-! ## NilBohr.AlweissSpectrumDefs -/

/-! # Eigenvalues parametrized by integer rows -/

section
noncomputable section
namespace NilBohr.Alweiss

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {N : ℕ}

def rowValue (a : Torus N) (w : Fin N → ℤ) : UnitAddCircle := ∑ i, w i • a i

def realRow (w : Fin N → ℤ) : Fin N → ℝ := fun i => (w i : ℝ)

def IsEigen (T : X ≃ₜ X) (u : UnitAddCircle) (f : X → UnitAddCircle) : Prop :=
  Continuous f ∧ ∀ z, f (T z) = f z + u

/-- A real vector space of rows capturing every eigenvalue at the fixed
list of frequencies. -/
def SpectrumBound (R : Z ≃ₜ Z) (a : Torus N) (D : ℕ) : Prop :=
  ∃ W : Submodule ℝ (Fin N → ℝ), Module.finrank ℝ W ≤ D ∧
    ∀ w : Fin N → ℤ, ∀ f, IsEigen R (rowValue a w) f → realRow w ∈ W

end NilBohr.Alweiss
end
end

/-! ## NilBohr.AlweissSpectrumBase -/

/-! # The spectrum of a one-point system -/

section
noncomputable section
namespace NilBohr.Alweiss

theorem spectrum_base {Z : Type} [TopologicalSpace Z] [Subsingleton Z]
    (R : Z ≃ₜ Z) (z : Z) {s t : Prefix} (hind : IndependentTail s t) :
    SpectrumBound R (torusPoint t.len t.freq) s.len := by
  let F : (Fin s.len → ℝ) →ₗ[ℝ] (Fin t.len → ℝ) :=
    { toFun := fun v i => if hi : i.val < s.len then v ⟨i.val,hi⟩ else 0
      map_add' := by intro x y; ext i; by_cases h : i.val < s.len <;> simp [h]
      map_smul' := by intro r v; ext i; by_cases h : i.val < s.len <;> simp [h] }
  refine ⟨LinearMap.range F, (LinearMap.finrank_range_le F).trans (by simp), ?_⟩
  intro w f he
  have hz : rowValue (torusPoint t.len t.freq) w = 0 := by
    have h := he.2 z
    rw [Subsingleton.elim (R z) z] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  let a : ℕ → ℤ := fun i => if hi : i < t.len then w ⟨i,hi⟩ else 0
  have ha (i : Fin t.len) : a i = w i := by simp [a]
  let q : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _
  have hzero : q (∑ j ∈ Finset.range t.len, (a j : ℝ) * t.freq j) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (a j : ℝ) * t.freq j)]
    simp only [map_sum, ha, ← zsmul_eq_mul, map_zsmul]
    exact hz
  obtain ⟨l,hl⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (show
    ((∑ j ∈ Finset.range t.len, (a j : ℝ) * t.freq j : ℝ) : UnitAddCircle) = 0 from hzero)
  have hsub := hind a l (by simpa only [zsmul_eq_mul,mul_one] using hl.symm)
  refine ⟨fun i => (a i : ℝ), ?_⟩
  ext i
  change (if hi : i.val < s.len then ((a (⟨i.val,hi⟩ : Fin s.len) : ℤ) : ℝ) else 0) = (w i : ℝ)
  by_cases hi : i.val < s.len
  · rw [dite_eq_left hi]; exact congrArg Int.cast (ha i)
  · rw [dite_eq_right hi, ← ha, hsub _ (le_of_not_gt hi) i.isLt, Int.cast_zero]

end NilBohr.Alweiss
end
end

/-! ## NilBohr.AlweissRank -/

/-!
# Passing from a dimension bound to graph coordinates

We take pivot indices by extending the empty independent family in the
quotient. The free indices are their complement. Only the number of pivots,
and not the size of any matrix coefficient, enters the proof.
-/

section
noncomputable section
namespace NilBohr.Alweiss

open Finset TopologicalSpace

/-- A real vector subspace of codimension at most `C` contains a graph
with at least `N - C` free coordinates. -/
theorem graph_in_subspace {N C : ℕ} (V : Submodule ℝ (Fin N → ℝ))
    (hV : Module.finrank ℝ ((Fin N → ℝ) ⧸ V) ≤ C) :
    ∃ G : Graph C, G.free ⊆ range N ∧ N ≤ G.free.card + C ∧
      ∀ x : ℕ → ℝ, (∀ j, j ∉ G.free → x j = 0) → (fun i : Fin N => G.point x i) ∈ V := by
  classical
  let e : Fin N → Fin N → ℝ := fun i => Pi.single i 1
  let v := fun i => V.mkQ (e i)
  obtain ⟨I, _, _, hspan, hli⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℝ v) (Set.empty_subset (Set.univ : Set (Fin N)))
  have hI : Fintype.card I ≤ C := (LinearIndependent.fintype_card_le_finrank hli).trans hV
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (Fin C) by simpa using hI)
  let dep := Function.extend ι (fun i : I => i.val.val) (fun _ => 0)
  have hdep (i : I) : dep (ι i) = i.val.val := ι.injective.extend_apply _ _ i
  have hex (i : Fin N) : ∃ c : I → ℝ, ∑ j : I, c j • v j = v i := by
    have h : v i ∈ Submodule.span ℝ (v '' I) := hspan ⟨i, Set.mem_univ _, rfl⟩
    rw [Set.image_eq_range] at h
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).mp h
  choose c hc using hex
  let w := fun i : Fin N => ∑ j : I, c i j • e j
  have hw (i : Fin N) : e i - w i ∈ V := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, sub_eq_zero]
    unfold w
    rw [map_sum]
    simp only [map_smul]
    exact (hc i).symm
  let A (i j : ℕ) := if hi : i < N then
      if hj : j < N then - w ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
  have hA (i j : Fin N) : A i j = - w i j := by simp [A]
  have hzero (i j : ℕ) (hj : j ∉ univ.image dep) : A i j = 0 := by
    by_cases hi : i < N
    · by_cases h : j < N
      · rw [hA ⟨i, hi⟩ ⟨j, h⟩]
        unfold w
        rw [Finset.sum_apply, neg_eq_zero]
        apply sum_eq_zero
        intro b _
        have hb : (⟨j,h⟩ : Fin N) ≠ b.val := by
          intro he
          exact hj (mem_image.mpr ⟨ι b, mem_univ _, (hdep b).trans (congrArg Fin.val he.symm)⟩)
        simp [e, hb]
      · simp [A, hi, h]
    · simp [A, hi]
  let K := I.toFinsetᶜ
  let G : Graph C := ⟨K.image Fin.val, dep, A, hzero⟩
  refine ⟨G, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr j.isLt
  · change N ≤ (K.image Fin.val).card + C
    rw [card_image_of_injective _ Fin.val_injective]
    unfold K
    rw [card_compl, Fintype.card_fin, Set.toFinset_card]
    omega
  intro x hx
  have hsum : (fun i : Fin N => G.point x i) =
      ∑ j ∈ K, x j • (e j - w j) := by
    ext i
    have he : ∑ j ∈ K, x j * e j i = x i := by
      simp only [e, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq]
      split
      · rfl
      · rename_i hi
        apply Eq.symm
        apply hx
        intro hm
        obtain ⟨b, hb, heq⟩ := mem_image.mp hm
        exact hi (Fin.val_injective heq ▸ hb)
    change x i + ∑ j ∈ K.image Fin.val, x j * A j i = _
    rw [sum_image Fin.val_injective.injOn, Finset.sum_apply]
    simp only [hA, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub, mul_neg,
      sum_sub_distrib, sum_neg_distrib, he]
    rw [sub_eq_add_neg]
  rw [hsum]
  exact V.sum_mem fun i _ => V.smul_mem _ (hw i)

/-- Dimension bound for a closed subgroup whose quotient rotation occurs
as a factor of a nilrotation of dimension at most `D`. The map is not
required to be surjective. The allowance of `s.len` old coordinates
accounts for any relations among the frequencies already chosen. -/
def RankInput : Prop :=
  ∀ D : ℕ, ∀ s t : Prefix, s.Extends t → IndependentTail s t →
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
      (T : X ≃ₜ X), IsNilDim D X T → ForwardMinimal T →
    ∀ H : AddSubgroup (Torus t.len), IsClosed (H : Set (Torus t.len)) →
    ∀ π : X → Torus t.len ⧸ H, Continuous π →
      (∀ y, π (T y) = π y + (torusPoint t.len t.freq : Torus t.len ⧸ H)) →
      ∃ V : Submodule ℝ (Fin t.len → ℝ),
        Module.finrank ℝ ((Fin t.len → ℝ) ⧸ V) ≤ D + s.len ∧
        ∀ v ∈ V, (fun i => (v i : UnitAddCircle)) ∈ H

theorem graphRank_of_rank (h : RankInput) : GraphRankInput := by
  intro D s
  refine ⟨D + s.len, ?_⟩
  intro t hst hind X τ hc hm hn T hT hmin H hH π hπ hfactor
  obtain ⟨V, hV, hsub⟩ := h D s t hst hind X T hT hmin H hH π hπ hfactor
  obtain ⟨G, hfree, hcard, hg⟩ := graph_in_subspace V hV
  exact ⟨G, hfree, hcard, fun x hx => hsub _ (hg x hx)⟩

theorem seed_of_rank (horbit : BoundedOrbitInput) (hrank : RankInput) :
    ∃ E : Set ℕ, NilBohrRecurrent E ∧ ¬ TwoLarge E :=
  seed_of_orbits horbit (graphRank_of_rank hrank)

end NilBohr.Alweiss
end
end

/-! ## NilBohr.AlweissRow -/

/-! # Lifting the annihilating characters to eigenfunctions -/

section
noncomputable section
namespace NilBohr.Alweiss

variable {X : Type} [TopologicalSpace X] {N D : ℕ}

def rowHom (w : Fin N → ℤ) : Torus N →+ UnitAddCircle where
  toFun := fun a => rowValue a w
  map_zero' := by simp [rowValue]
  map_add' := by intro a b; simp [rowValue, smul_add, Finset.sum_add_distrib]

theorem row_eigen {T : X ≃ₜ X} {a : Torus N} (H : AddSubgroup (Torus N))
    {π : X → Torus N ⧸ H} (hπ : Continuous π)
    (he : ∀ z, π (T z) = π z + (a : Torus N ⧸ H))
    (w : Fin N → ℤ) (hw : ∀ b ∈ H, ∑ j, w j • b j = 0) :
    ∃ f, IsEigen T (rowValue a w) f := by
  have hk : H ≤ (rowHom w).ker := fun b hb => hw b hb
  let q := QuotientAddGroup.lift H (rowHom w) hk
  have hc : Continuous (rowHom w) := by
    unfold rowHom
    change Continuous fun b : Torus N => ∑ i, w i • b i
    fun_prop
  have hq : Continuous q := by
    apply (QuotientAddGroup.isQuotientMap_mk H).continuous_iff.mpr
    exact hc
  refine ⟨q ∘ π, hq.comp hπ, ?_⟩
  intro z
  rw [Function.comp_apply, he, map_add]
  rfl

theorem SpectrumBound.graph {T : X ≃ₜ X} {a : Torus N} (h : SpectrumBound T a D)
    (H : AddSubgroup (Torus N)) (hc : IsClosed (H : Set (Torus N)))
    {π : X → Torus N ⧸ H} (hπ : Continuous π)
    (he : ∀ z, π (T z) = π z + (a : Torus N ⧸ H)) :
    ∃ G : Graph D, G.free ⊆ Finset.range N ∧ N ≤ G.free.card + D ∧
      ∀ x : ℕ → ℝ, (∀ j, j ∉ G.free → x j = 0) → torusPoint N (G.point x) ∈ H := by
  obtain ⟨W, hw, hW⟩ := h
  have hs (w : Fin N → ℤ) (hb : ∀ b ∈ H, ∑ j, w j • b j = 0) :
      (fun j => (w j : ℝ)) ∈ W := by
    obtain ⟨f,hf⟩ := row_eigen H hπ he w hb
    exact hW w f hf
  obtain ⟨V, hv, hsub⟩ := subspace_from_span H hc W hw hs
  obtain ⟨G,hg,hcard,hmem⟩ := graph_in_subspace V hv
  exact ⟨G,hg,hcard,fun x hx => hsub _ (hmem x hx)⟩

end NilBohr.Alweiss
end
end

/-! ## NilBohr.AlweissSpectrum -/

/-!
# The rank of eigenvalues on a tower of circle extensions

For a fixed vector of frequencies we consider all integer rows evaluating
to eigenvalues. At one step of the tower we cancel the vertical increment
of each eigenfunction against that of a fixed pivot. The new eigenfunctions
descend to the base system. Thus the dimension of the span of these rows
increases by at most one per step.
-/

section
noncomputable section
namespace NilBohr.Alweiss

open Function Set

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {N : ℕ}

theorem rowValue_sub (a : Torus N) (w w' : Fin N → ℤ) (m n : ℤ) :
    rowValue a (m • w - n • w') = m • rowValue a w - n • rowValue a w' := by
  simp [rowValue, Finset.smul_sum, sub_smul, mul_smul, Finset.sum_sub_distrib]

theorem realRow_sub (w w' : Fin N → ℤ) (m n : ℤ) :
    realRow (m • w - n • w') = (m : ℝ) • realRow w - (n : ℝ) • realRow w' := by
  ext i
  simp [realRow]

theorem IsEigen.sub {T : X ≃ₜ X} {u v : UnitAddCircle} {f g : X → UnitAddCircle}
    (hf : IsEigen T u f) (hg : IsEigen T v g) (m n : ℤ) :
    IsEigen T (m • u - n • v) (fun z => m • f z - n • g z) := by
  refine ⟨((continuous_zsmul m).comp hf.1).sub ((continuous_zsmul n).comp hg.1), ?_⟩
  intro z
  dsimp only
  rw [hf.2, hg.2, smul_add, smul_add]
  abel

theorem eigen_descend [CompactSpace Z] [T2Space Y] {R : Z ≃ₜ Z}
    (q : Z → Y) (hq : Continuous q) (R' : range q ≃ₜ range q)
    (hs : Semiconj (rangeFactorization q) R R')
    {u : UnitAddCircle} {f : Z → UnitAddCircle} (hf : IsEigen R u f)
    (h : ∀ z w, q z = q w → f z = f w) :
    ∃ f' : range q → UnitAddCircle, IsEigen R' u f' := by
  let p := rangeFactorization q
  have hp : Surjective p := rangeFactorization_surjective
  have hc : Continuous p := hq.rangeFactorization
  choose g hg using (show Surjective p from hp)
  have he (z : Z) : f (g (p z)) = f z := h _ _ (congrArg Subtype.val (hg (p z)))
  refine ⟨f ∘ g, ?_, ?_⟩
  · apply (hc.isClosedMap.isQuotientMap hc hp).continuous_iff.mpr
    rw [show (f ∘ g) ∘ p = f from funext he]
    exact hf.1
  intro y
  obtain ⟨z, rfl⟩ := hp y
  change f (g (R' (p z))) = f (g (p z)) + u
  rw [← show p (R z) = R' (p z) from hs z, he, he, hf.2]

theorem one_step [CompactSpace Z] [T2Space X] [T2Space Y]
    {R : Z ≃ₜ Z} {T : X ≃ₜ X} {g : Z → X} (hg : Submodel R T g) (z₀ : Z)
    (p : X → Y) (hp : Continuous p) (τ : UnitAddCircle → X → X)
    (hτ : Continuous (uncurry τ)) (h0 : ∀ x, τ 0 x = x)
    (hadd : ∀ a b x, τ (a+b) x = τ a (τ b x)) (ht : ∀ a x, τ a (T x) = T (τ a x))
    (hfib : ∀ x y, p x = p y → ∃ a, τ a x = y)
    (R' : range (p ∘ g) ≃ₜ range (p ∘ g))
    (hs : Semiconj (rangeFactorization (p ∘ g)) R R')
    {a : Torus N} {D : ℕ} (hb : SpectrumBound R' a D) :
    SpectrumBound R a (D + 1) := by
  classical
  obtain ⟨W, hW, hbound⟩ := hb
  have eliminate (w : Fin N → ℤ) (f : Z → UnitAddCircle) (hf : IsEigen R (rowValue a w) f)
      (h : ∀ z y, p (g z) = p (g y) → f z = f y) : realRow w ∈ W := by
    obtain ⟨f', hf'⟩ := eigen_descend (p ∘ g) (hp.comp hg.cont) R' hs hf h
    exact hbound w f' hf'
  have undo (U : Submodule ℝ (Fin N → ℝ)) (w : Fin N → ℤ) (m : ℤ) (hm : m ≠ 0)
      (h : (m : ℝ) • realRow w ∈ U) : realRow w ∈ U := by
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    simpa only [inv_smul_smul₀ hm'] using U.smul_mem (m : ℝ)⁻¹ h
  by_cases hpivot : ∃ (v : Fin N → ℤ) (f : Z → UnitAddCircle) (r s : ℤ),
      IsEigen R (rowValue a v) f ∧ r ≠ 0 ∧ s ≠ 0 ∧ Vertical g τ f r s
  · obtain ⟨v, l, r, s, hl, _, hs', hvert⟩ := hpivot
    let U := W ⊔ Submodule.span ℝ {realRow v}
    have hW' : W ≤ U := le_sup_left
    have hv : realRow v ∈ U := (le_sup_right : Submodule.span ℝ {realRow v} ≤ U)
      (Submodule.subset_span (Set.mem_singleton _))
    refine ⟨U, ?_, ?_⟩
    · have hd : Module.finrank ℝ (Submodule.span ℝ {realRow v}) ≤ 1 := by
        simpa using (finrank_span_le_ncard (R := ℝ) {realRow v} (finite_singleton _))
      have hh := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℝ {realRow v})
      unfold U
      omega
    intro w f hf
    obtain ⟨m, n, hm, hmn⟩ := vertical_relation hg z₀ τ hτ h0 hadd ht hf.1 hf.2
    have hnew : IsEigen R (rowValue a ((s*m) • w - (n*r) • v))
        (fun z => (s*m) • f z - (n*r) • l z) := by
      rw [rowValue_sub]
      exact hf.sub hl _ _
    have h := eliminate _ _ hnew (by
      intro z y he
      obtain ⟨b, hb⟩ := hfib _ _ he
      have heq : (s*m) • (f y - f z) = (n*r) • (l y - l z) := by
        rw [mul_smul, mul_smul, hmn b z y hb, hvert b z y hb, smul_comm]
      rw [smul_sub, smul_sub] at heq
      exact (sub_eq_sub_iff_sub_eq_sub.mp heq).symm)
    rw [realRow_sub] at h
    apply undo U w (s*m) (mul_ne_zero hs' hm)
    simpa only [sub_add_cancel] using U.add_mem (hW' h) (U.smul_mem ((n*r : ℤ) : ℝ) hv)
  refine ⟨W, hW.trans (Nat.le_succ _), ?_⟩
  intro w f hf
  obtain ⟨m, n, hm, hmn⟩ := vertical_relation hg z₀ τ hτ h0 hadd ht hf.1 hf.2
  have hn : n = 0 := Classical.byContradiction fun hn => hpivot ⟨w, f, m, n, hf, hm, hn, hmn⟩
  have hnew : IsEigen R (rowValue a (m • w - (0 : ℤ) • w))
      (fun z => m • f z - (0 : ℤ) • f z) := by
    rw [rowValue_sub]
    exact hf.sub hf _ _
  have h := eliminate _ _ hnew (by
    intro z y he
    obtain ⟨b, hb⟩ := hfib _ _ he
    have hz := hmn b z y hb
    simp only [hn, zero_smul, smul_sub, sub_eq_zero] at hz
    simp [hz])
  rw [realRow_sub, Int.cast_zero, zero_smul, sub_zero] at h
  exact undo W w m hm h

/-- Each circle layer contributes at most one independent eigenvalue, even
after passing to a minimal subsystem of the tower. -/
theorem CircleTower.spectrum {X : Type} [TopologicalSpace X] [hX : T2Space X]
    {T : X ≃ₜ X} {k : ℕ} (h : CircleTower k X T)
    {Z : Type} [TopologicalSpace Z] [CompactSpace Z] {R : Z ≃ₜ Z} {g : Z → X}
    (hg : Submodel R T g) (z₀ : Z) {s t : Prefix} (hind : IndependentTail s t) :
    SpectrumBound R (torusPoint t.len t.freq) (s.len + k) := by
  revert hX Z
  induction h with
  | base T =>
    intro _ Z _ _ R g hg z₀
    have : Subsingleton Z := ⟨fun a b => hg.inj (Subsingleton.elim (g a) (g b))⟩
    exact spectrum_base R z₀ hind
  | @step k X Y _ _ _ _ T S h _ ih =>
    intro _ Z _ _ R g hg z₀
    obtain ⟨p, τ, hp, hsemi, hτ, h0, hadd, ht, hfib⟩ := h
    have hq : Continuous (p ∘ g) := hp.comp hg.cont
    have hqs : Semiconj (p ∘ g) R S := by
      intro z
      exact (congrArg p (hg.intertwines z)).trans (hsemi (g z))
    obtain ⟨R', hR', hs⟩ := minimal_image R hg.minimal S hq hqs
    let : CompactSpace (range (p ∘ g)) := isCompact_iff_compactSpace.mp (isCompact_range hq)
    have hb := ih hR' (rangeFactorization (p ∘ g) z₀)
    exact one_step hg z₀ p hp τ hτ h0 hadd ht hfib R' hs hb

end NilBohr.Alweiss
end
end

/-! ## NilBohr.AlweissTowers -/

/-! # The recurrence construction from bounded circle towers -/

section
noncomputable section
namespace NilBohr.Alweiss

open SizeFunction PolynomialRounding WeightedMatrices ReverseModels

def TowerModels : Prop :=
  ∀ V : ℕ, ∃ D : ℕ, ∀ n : ℕ, n ≤ V → ∀ a : Fin n → ℕ, StrictMono a →
    (∀ i, a i ≤ V) → ∀ B : Matrix (Fin n) (Fin n) ℝ, UnitUpper B →
    ∃ (k : ℕ) (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T2Space X)
      (T : X ≃ₜ X), k ≤ D ∧ CircleTower k X T ∧
        ∃ (x : X) (F : X → ℝ), Continuous F ∧ ∀ d : ℕ, F (T^[d] x) = size (dilate a (d : ℝ) B)

/-- The scalar size observable is needed only along one orbit, so it
suffices to pass to a minimal subsystem through that orbit's basepoint. -/
theorem graph_of_towers (hmodel : TowerModels) :
    GraphInput := by
  intro s k
  obtain ⟨D, hD⟩ := hmodel (k * (k + 1) * (k + 1))
  refine ⟨s.len + D, ?_⟩
  intro L
  obtain ⟨t, hst, hlen, hind⟩ := independent_extension s (s.len + D + L)
  refine ⟨t, hst, ?_⟩
  intro m _ hmk P hP
  obtain ⟨n, hn, a, B, ha, hb, hB, hdec⟩ := bounded_decoder (D := k) P
    (fun i => (degree_le_complexity (P i)).trans (hP i))
  have hm : m * (k + 1) * (k + 1) ≤ k * (k + 1) * (k + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmk)
  obtain ⟨r, X, τ, hc, hmtr, T, hr, hT, x, F, hF, hvalue⟩ :=
    hD n (hn.trans hm) a ha (fun i => (hb i).trans hm) B hB
  obtain ⟨Z, τ', hc', ht', R, g, hg, z, hz⟩ := hT.minimal_model x
  have hval (d : ℕ) : (F ∘ g) (R^[d] z) = size (dilate a (d : ℝ) B) := by
    rw [Function.comp_apply, hg.intertwines.iterate_right, hz, hvalue]
  have hzero : (F ∘ g) z = 0 := by
    simpa only [Function.iterate_zero_apply, Nat.cast_zero, dilate_zero a ha B hB,
      NilSystems.size_one] using hval 0
  obtain ⟨H, π, hH, hπ, hfactor, hfiber⟩ :=
    joint_fiber R hg.minimal (torusPoint t.len t.freq) z
  obtain ⟨W,hw,he⟩ := hT.spectrum hg z hind
  have hspec : SpectrumBound R (torusPoint t.len t.freq) (s.len + D) :=
    ⟨W,hw.trans (Nat.add_le_add_left hr _),he⟩
  obtain ⟨G, hfree, hcount, hgraph⟩ := hspec.graph H hH hπ hfactor
  refine ⟨G, hfree, by omega, ?_⟩
  intro y hy ε hε
  have hδ : 0 < (min (1/2) ε)^2 := by positivity
  obtain ⟨d, hd, hsmall, hw⟩ :=
    approximate_fiber R (hF.comp hg.cont) hzero (hfiber _ (hgraph y hy)) hε hδ
  rw [hval] at hsmall
  exact ⟨d, hd, hdec d hd ε hε hsmall, hw⟩

end NilBohr.Alweiss
end
end

/-! ## NilBohr.PolynomialReduction -/

/-!
# Reducing the coefficients of polynomial matrix orbits

Upon right multiplication by a unitriangular polynomial with integral
coefficients, every entry of a weighted polynomial matrix has coefficients
in the unit interval. This operation preserves the degree bounds and the
size sequence at all integer times. The proof runs up the rows and reduces
all coefficients of a given entry at once.
-/

section
noncomputable section

namespace NilBohr.PolynomialReduction

open Polynomial WeightedMatrices PolynomialRounding SizeFunction TriangularReturns

variable {n : ℕ}

abbrev PMat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ[X]

/-- Reduce all coefficients of a polynomial modulo the integers. -/
theorem coefficient_reduction (p : ℝ[X]) (D : ℕ) (hp : p.natDegree ≤ D) :
    ∃ c : ℝ[X], c.natDegree ≤ D ∧ (∀ z : ℤ, IsIntegralReal (c.eval z)) ∧
      ∀ j : ℕ, (p + c).coeff j ∈ Set.Icc (0 : ℝ) 1 := by
  let v : Fin (D+1) → ℝ := fun j => -(⌊p.coeff j⌋ : ℝ)
  let c := coefficientPolynomial D v
  have hc : c.natDegree ≤ D := coefficientPolynomial_natDegree_le _ _
  refine ⟨c, hc, ?_, ?_⟩
  · intro z
    rw [show c = coefficientPolynomial D v from rfl, coefficientPolynomial_eval]
    apply IsIntegralReal.sum
    intro j _
    exact (IsIntegralReal.intCast _).neg.mul ⟨z ^ (j : ℕ), by push_cast; rfl⟩
  · intro j
    rw [coeff_add]
    by_cases hj : j < D+1
    · have cv : c.coeff j = -(⌊p.coeff j⌋ : ℝ) :=
        coefficientPolynomial_coeff D v ⟨j,hj⟩
      rw [cv]
      constructor <;> linarith [Int.floor_le (p.coeff j), Int.lt_floor_add_one (p.coeff j)]
    · rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < j by omega),
        coeff_eq_zero_of_natDegree_lt (show c.natDegree < j by omega)]
      norm_num

/-- The dependency of an entry in the right product is triangular. -/
theorem split_entry (A B C : PMat n) (hA : UnitUpper A) (i j : Fin n)
    (hmatch : ∀ k, i < k → B k j = C k j) :
    (A * B) i j = ((A * C) i j - C i j) + B i j := by
  have he : (A * B) i j - (A * C) i j = B i j - C i j := by
    simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp [hA.2 i]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hki | hik
      · simp [hA.1 i k hki]
      · simp [hmatch k hik]
    · simp
  rw [sub_eq_iff_eq_add.mp he]
  abel

/-- A polynomial matrix with the specified degree bounds has an equivalent
representative with all strict upper coefficients in the unit interval. -/
theorem bounded_correction (a : Fin n → ℕ) (ha : Monotone a)
    (A : PMat n) (hA : UnitUpper A) (hdA : DegreeBound a A) :
    ∃ C : PMat n, UnitUpper C ∧ DegreeBound a C ∧ IntegerValued C ∧
      ∀ i j, i < j → ∀ k, ((A * C) i j).coeff k ∈ Set.Icc (0 : ℝ) 1 := by
  have stage : ∀ g : ℕ, ∃ C : PMat n, UnitUpper C ∧ DegreeBound a C ∧ IntegerValued C ∧
      ∀ i j, n ≤ i.val + g → i < j →
        ∀ k, ((A * C) i j).coeff k ∈ Set.Icc (0 : ℝ) 1 := by
    intro g
    induction g with
    | zero =>
      refine ⟨1, unitUpper_one, degreeBound_one a, integerValued_one, ?_⟩
      intro i j hrow
      have := i.isLt
      omega
    | succ g ih =>
      obtain ⟨C, hC, hdC, hiC, hc⟩ := ih
      let p (i j : Fin n) := (A * C) i j - C i j
      have hm (i j : Fin n) : (p i j).natDegree ≤ a j - a i :=
        (natDegree_sub_le _ _).trans
          (max_le (degreeBound_mul a ha _ _ hA.1 hC.1 hdA hdC i j) (hdC i j))
      choose c hdeg hint hred using fun i j => coefficient_reduction (p i j) _ (hm i j)
      let B : PMat n := fun i j =>
        if i.val + g + 1 = n ∧ i < j then c i j else C i j
      refine ⟨B, ?_, ?_, ?_, ?_⟩
      · constructor
        · intro i j hji
          simp [B, not_lt_of_ge hji.le, hC.1 i j hji]
        · intro i
          simp [B, hC.2 i]
      · intro i j
        unfold B
        split
        · exact hdeg i j
        · exact hdC i j
      · intro z i j
        change IsIntegralReal ((B i j).eval z)
        unfold B
        split
        · exact hint i j z
        · exact hiC z i j
      · intro i j hrow hij k
        have hmatch (l : Fin n) (hil : i < l) : B l j = C l j := by
          have hil' : i.val < l.val := hil
          have hv : l.val + g + 1 ≠ n := by omega
          simp [B, hv]
        rw [split_entry A B C hA i j hmatch]
        by_cases hnew : i.val + g + 1 = n
        · rw [show B i j = c i j from ite_eq_left ⟨hnew,hij⟩]
          exact hred i j k
        · rw [show B i j = C i j from ite_eq_right (fun h => hnew h.1), sub_add_cancel]
          exact hc i j (by omega) hij k
  obtain ⟨C, hC, hdC, hiC, hc⟩ := stage n
  exact ⟨C, hC, hdC, hiC, fun i j h => hc i j (by omega) h⟩

/-- Coefficient reduction preserves all integer-time sizes. -/
theorem normalize (a : Fin n → ℕ) (ha : Monotone a)
    (A : PMat n) (hA : UnitUpper A) (hdA : DegreeBound a A) :
    ∃ Q : PMat n, UnitUpper Q ∧ DegreeBound a Q ∧
      (∀ i j, i < j → ∀ k, (Q i j).coeff k ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ z : ℤ, size (evalMat A z) = size (evalMat Q z) := by
  obtain ⟨C, hC, hdC, hiC, hc⟩ := bounded_correction a ha A hA hdA
  refine ⟨A * C, unitUpper_mul A C hA hC, degreeBound_mul a ha _ _ hA.1 hC.1 hdA hdC,
    hc, ?_⟩
  intro z
  rw [evalMat_mul]
  exact (size_mul_lattice _ ⟨_, unitUpper_evalMat C hC _, hiC z⟩).symm

end NilBohr.PolynomialReduction
end
end

/-! ## NilBohr.PolynomialGroup -/

/-!
# Weighted polynomial unitriangular groups

The group consists of real polynomial matrices with triangular degree
bounds, with the topology of evaluation at all real times. Integer-valued
matrices form a cocompact lattice. For our tower construction we only need
compactness for subgroups containing the integer-valued matrices.
-/

section
noncomputable section

namespace NilBohr.PolyGroup

open Polynomial WeightedMatrices PolynomialRounding SizeFunction TriangularReturns
open WeightedInverse BoundedStepRounding PolynomialReduction TopologicalSpace

variable {n : ℕ} {a : Fin n → ℕ}

structure G {a : Fin n → ℕ} (h : Monotone a) where
  mat : PMat n
  upper : UnitUpper mat
  bound : DegreeBound a mat

variable {h : Monotone a}

@[ext] theorem G.ext {A B : G h} (e : A.mat = B.mat) : A = B := by
  cases A
  cases B
  cases e
  rfl

instance : Group (G h) where
  one := ⟨1, unitUpper_one, degreeBound_one a⟩
  mul A B := ⟨A.mat * B.mat, unitUpper_mul _ _ A.upper B.upper,
    degreeBound_mul a h _ _ A.upper.1 B.upper.1 A.bound B.bound⟩
  inv A := ⟨inverseSeries A.mat, inverseSeries_unitUpper _ A.upper,
    inverseSeries_degreeBound a h _ A.upper A.bound⟩
  one_mul A := G.ext (one_mul A.mat)
  mul_one A := G.ext (mul_one A.mat)
  mul_assoc A B C := G.ext (mul_assoc A.mat B.mat C.mat)
  inv_mul_cancel A := G.ext (inverseSeries_mul _ A.upper)

def val (A : G h) (t : ℝ) : Mat n := evalMat A.mat t

theorem unit_val (A : G h) (t : ℝ) : UnitUpper (val A t) := unitUpper_evalMat _ A.upper _

@[simp] theorem val_mul (A B : G h) (t : ℝ) :
    val (A * B) t = val A t * val B t := evalMat_mul A.mat B.mat t

@[simp] theorem val_one (t : ℝ) : val (1 : G h) t = 1 := by
  ext i j
  change ((1 : PMat n) i j).eval t = _
  by_cases e : i = j <;> simp [Matrix.one_apply, e]

theorem val_ext {A B : G h} (he : ∀ t, val A t = val B t) : A = B := by
  apply G.ext
  apply Matrix.ext
  intro i j
  exact Polynomial.funext fun t => congrFun (congrFun (he t) i) j

@[simp] theorem val_inv (A : G h) (t : ℝ) :
    val A⁻¹ t = inverseSeries (val A t) := by
  calc
    _ = val A⁻¹ t * (val A t * inverseSeries (val A t)) := by
      rw [mul_inverseSeries _ (unit_val A t), mul_one]
    _ = _ := by rw [← mul_assoc, ← val_mul, inv_mul_cancel, val_one, one_mul]

instance : TopologicalSpace (G h) := induced val inferInstance

theorem continuous_val (t : ℝ) : Continuous (fun A : G h => val A t) :=
  (continuous_apply t).comp (show Continuous (@val n a h) from continuous_induced_dom)

theorem continuous_to_group {X : Type*} [TopologicalSpace X] (f : X → G h)
    (hf : ∀ t : ℝ, Continuous (fun x => val (f x) t)) : Continuous f :=
  continuous_induced_rng.mpr (continuous_pi hf)

instance : IsTopologicalGroup (G h) where
  continuous_mul := by
    apply continuous_to_group
    intro t
    simp only [val_mul]
    exact ((continuous_val t).comp continuous_fst).mul ((continuous_val t).comp continuous_snd)
  continuous_inv := by
    apply continuous_to_group
    intro t
    simp only [val_inv, inverseSeries]
    apply continuous_finsetSum
    intro k _
    exact (continuous_const.sub (continuous_val t)).pow k

def move (b : ℝ) (A : G h) : G h :=
  ⟨affine A.mat b 1, unitUpper_affine _ A.upper _ _, degreeBound_affine a _ A.bound _ _⟩

@[simp] theorem val_move (b t : ℝ) (A : G h) : val (move b A) t = val A (b + t) := by
  unfold move val
  simp only [evalMat_affine, one_mul]

@[simp] theorem move_mul (b : ℝ) (A B : G h) : move b (A * B) = move b A * move b B :=
  val_ext fun t => by simp

theorem continuous_move (b : ℝ) : Continuous (move (h := h) b) :=
  continuous_to_group _ fun t => by simp only [val_move]; exact continuous_val _

def shift : G h ≃ₜ G h where
  toFun := move 1
  invFun := move (-1)
  left_inv A := val_ext fun t => by simp
  right_inv A := val_ext fun t => by simp
  continuous_toFun := continuous_move _
  continuous_invFun := continuous_move _

theorem shift_mul (A B : G h) : shift (A * B) = shift A * shift B := move_mul _ _ _

theorem shift_iterate (A : G h) (d : ℕ) (t : ℝ) :
    val (shift^[d] A) t = val A (d + t) := by
  induction d generalizing t with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    change val (move 1 _) _ = _
    rw [val_move, ih, Nat.cast_add, Nat.cast_one, add_assoc]

abbrev Data (a : Fin n → ℕ) := (i j : Fin n) → Fin (a j - a i + 1) → ℝ

def pack (h : Monotone a) (c : Data a) : G h where
  mat i j := if i < j then coefficientPolynomial _ (c i j) else (1 : PMat n) i j
  upper := by
    constructor
    · intro i j hji
      simp [not_lt_of_ge hji.le, hji.ne']
    · intro i
      simp
  bound := by
    intro i j
    by_cases e : i < j
    · simp only [ite_eq_left e]
      exact coefficientPolynomial_natDegree_le _ _
    · simp only [ite_eq_right e]
      exact degreeBound_one a _ _

theorem continuous_pack (h : Monotone a) : Continuous (pack h) := by
  apply continuous_to_group
  intro t
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases hij : i < j
  · simp only [val, evalMat, pack, ite_eq_left hij, coefficientPolynomial_eval]
    apply continuous_finsetSum
    intro l _
    have hc : Continuous (fun c : Data a => c i) := continuous_apply i
    have hd : Continuous (fun c : Data a => c i j) := (continuous_apply j).comp hc
    have he : Continuous (fun c : Data a => c i j l) := (continuous_apply l).comp hd
    exact he.mul continuous_const
  · simp only [val, evalMat, pack, ite_eq_right hij]
    exact continuous_const

theorem compact_quot (H : Subgroup (G h))
    (hh : ∀ A : G h, IntegerValued A.mat → A ∈ H) : CompactSpace (G h ⧸ H) := by
  classical
  let f : Data a → G h ⧸ H := fun c => (pack h c : G h ⧸ H)
  have hf : Continuous f := QuotientGroup.continuous_mk.comp (continuous_pack h)
  have he : f '' Set.Icc 0 1 = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨C, hC, hdC, hiC, hb⟩ := bounded_correction a h A.mat A.upper A.bound
    let B : G h := ⟨C, hC, hdC⟩
    let Q := A * B
    let c : Data a := fun i j k => if i < j then (Q.mat i j).coeff k else 0
    have hc (i j : Fin n) (k : Fin (a j - a i + 1)) : c i j k ∈ Set.Icc (0 : ℝ) 1 := by
      by_cases e : i < j
      · rw [show c i j k = (Q.mat i j).coeff k from ite_eq_left e]
        exact hb i j e k
      · simp [c, e]
    refine ⟨c, ⟨fun i j k => (hc i j k).1, fun i j k => (hc i j k).2⟩, ?_⟩
    have hpack : pack h c = Q := by
      apply G.ext
      apply Matrix.ext
      intro i j
      rcases lt_trichotomy i j with e | rfl | e
      · have hcoe : c i j = Polynomial.toFn _ (Q.mat i j) := by
          funext k
          exact ite_eq_left e
        simp only [pack, ite_eq_left e, hcoe]
        exact Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le (Q.bound i j))
      · simp [pack, Q.upper.2 i]
      · simp [pack, not_lt_of_ge e.le, Q.upper.1 i j e, e.ne']
    change (pack h c : G h ⧸ H) = (A : G h ⧸ H)
    rw [hpack]
    symm
    apply QuotientGroup.eq.mpr
    rw [show Q = A * B from rfl, inv_mul_cancel_left]
    exact hh _ hiC
  exact ⟨he ▸ isCompact_Icc.image hf⟩

end NilBohr.PolyGroup
end
end

/-! ## NilBohr.CircleKernel -/

/-!
# One circle stage from a character of a subgroup

A closed subgroup of the polynomial group contains all integer-valued
polynomials and is invariant under the shift. Cutting it by the kernel of a
shift-invariant circle character gives one stage of a circle tower. A
continuous lift from the real line suffices to prove continuity of the
circle action, without choosing a continuous section of the circle itself.
-/

section
noncomputable section
namespace NilBohr.PolyGroup

open PolynomialRounding Topology Alweiss

variable {n : ℕ} {a : Fin n → ℕ} {h : Monotone a}

structure Level {a : Fin n → ℕ} (h : Monotone a) where
  H : Subgroup (G h)
  closed : IsClosed (H : Set (G h))
  stable : ∀ A : G h, shift A ∈ H ↔ A ∈ H
  lattice : ∀ A : G h, IntegerValued A.mat → A ∈ H

namespace Level

variable (L : Level h)

abbrev Space := G h ⧸ L.H

theorem compact : CompactSpace L.Space := compact_quot L.H L.lattice

theorem hausdorff : T2Space L.Space := by
  apply (t2Space_iff_of_isOpenQuotientMap (QuotientGroup.isOpenQuotientMap_mk
    (G := G h) (N := L.H))).mpr
  simp only [QuotientGroup.eq]
  exact L.closed.preimage (continuous_fst.inv.mul continuous_snd)

theorem shift_eq (A B : G h) :
    (shift A : L.Space) = (shift B : L.Space) ↔ (A : L.Space) = (B : L.Space) := by
  rw [QuotientGroup.eq, QuotientGroup.eq, ← L.stable (A⁻¹ * B), shift_mul]
  have h1 : shift (1 : G h) = 1 := val_ext fun t => by
    change val (move 1 _) _ = _
    simp
  have hint : shift A⁻¹ = (shift A)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← shift_mul, inv_mul_cancel, h1]
  rw [hint]

/-- The shift descends to a homeomorphism of the coset space. -/
def action : L.Space ≃ₜ L.Space where
  toFun x := Quotient.liftOn' x (fun A : G h => (shift A : L.Space)) fun A B e =>
    (L.shift_eq A B).mpr (Quotient.sound' e)
  invFun x := Quotient.liftOn' x (fun A : G h => (shift.symm A : L.Space)) fun A B e =>
    (L.shift_eq _ _).mp (by simpa only [Homeomorph.apply_symm_apply] using
      (show (A : L.Space) = (B : L.Space) from Quotient.sound' e))
  left_inv := by
    intro x
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective x
    exact congrArg QuotientGroup.mk (shift.symm_apply_apply A)
  right_inv := by
    intro x
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective x
    exact congrArg QuotientGroup.mk (shift.apply_symm_apply A)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk L.H).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp shift.continuous)
  continuous_invFun := (QuotientGroup.isQuotientMap_mk L.H).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp shift.symm.continuous)

theorem action_mk (A : G h) : L.action (A : L.Space) = (shift A : L.Space) := rfl

theorem action_iterate (A : G h) (d : ℕ) :
    L.action^[d] (A : L.Space) = ((shift^[d] A) : L.Space) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', action_mk]

structure Character where
  φ : G h → UnitAddCircle
  cont : Continuous φ
  mul : ∀ A B, A ∈ L.H → B ∈ L.H → φ (A * B) = φ A + φ B
  fixed : ∀ A, A ∈ L.H → φ (shift A) = φ A
  zero : ∀ A : G h, IntegerValued A.mat → φ A = 0
  lift : ℝ → G h
  lift_cont : Continuous lift
  lift_mem : ∀ r, lift r ∈ L.H
  lift_val : ∀ r, φ (lift r) = (r : UnitAddCircle)

namespace Character

variable {L} (P : L.Character)

theorem one : P.φ 1 = 0 := P.zero _ integerValued_one

theorem inv (A : G h) (ha : A ∈ L.H) : P.φ A⁻¹ = -P.φ A := by
  apply eq_neg_of_add_eq_zero_left
  rw [← P.mul _ _ (L.H.inv_mem ha) ha, inv_mul_cancel, P.one]

def next : Level h where
  H := {
    carrier := {A | A ∈ L.H ∧ P.φ A = 0}
    one_mem' := ⟨L.H.one_mem, P.one⟩
    mul_mem' := by
      rintro A B ⟨ha, ea⟩ ⟨hb, eb⟩
      exact ⟨L.H.mul_mem ha hb, by rw [P.mul _ _ ha hb, ea, eb, add_zero]⟩
    inv_mem' := by
      rintro A ⟨ha, ea⟩
      exact ⟨L.H.inv_mem ha, by rw [P.inv _ ha, ea, neg_zero]⟩
  }
  closed := L.closed.inter (isClosed_eq P.cont continuous_const)
  stable := by
    intro A
    constructor
    · rintro ⟨ha, ea⟩
      have h := (L.stable A).mp ha
      exact ⟨h, (P.fixed _ h).symm.trans ea⟩
    · rintro ⟨ha, ea⟩
      exact ⟨(L.stable A).mpr ha, (P.fixed _ ha).trans ea⟩
  lattice := fun A ha => ⟨L.lattice A ha, P.zero A ha⟩

theorem eq_iff (A B : G h) : (A : P.next.Space) = (B : P.next.Space) ↔
    A⁻¹ * B ∈ L.H ∧ P.φ (A⁻¹ * B) = 0 := QuotientGroup.eq

/-- Equality in the smaller coset quotient is measured by one circle
coordinate on the fibers over the preceding quotient. -/
theorem compare (A B U V : G h) (hab : A⁻¹ * B ∈ L.H)
    (hu : U ∈ L.H) (hv : V ∈ L.H) :
    (A * U : P.next.Space) = (B * V : P.next.Space) ↔
      P.φ U = P.φ (A⁻¹ * B) + P.φ V := by
  rw [P.eq_iff, show (A * U)⁻¹ * (B * V) = U⁻¹ * ((A⁻¹ * B) * V) by group]
  rw [and_iff_right (L.H.mul_mem (L.H.inv_mem hu) (L.H.mul_mem hab hv)),
    P.mul _ _ (L.H.inv_mem hu) (L.H.mul_mem hab hv), P.mul _ _ hab hv,
    P.inv _ hu, neg_add_eq_zero]

/-- Define the right action by choosing representatives in both quotients. -/
def rotate (r : UnitAddCircle) (x : P.next.Space) : P.next.Space :=
  ((x.out * P.lift r.out : G h) : P.next.Space)

theorem rotate_mk (r : ℝ) (A : G h) :
    P.rotate (r : UnitAddCircle) (A : P.next.Space) = ((A * P.lift r : G h) : P.next.Space) := by
  have hi := (P.eq_iff _ A).mp (QuotientGroup.out_eq' (A : P.next.Space))
  exact (P.compare _ _ _ _ hi.1 (P.lift_mem _) (P.lift_mem r)).mpr (by
    rw [P.lift_val, P.lift_val, hi.2, zero_add]
    exact QuotientAddGroup.out_eq' (r : UnitAddCircle))

theorem continuous_rotate : Continuous (Function.uncurry P.rotate) := by
  have hx : IsOpenQuotientMap (fun r : ℝ => (r : UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  have hy : IsOpenQuotientMap (fun A : G h => (A : P.next.Space)) :=
    QuotientGroup.isOpenQuotientMap_mk
  apply (hx.prodMap hy).continuous_comp_iff.mp
  have he : Function.uncurry P.rotate ∘ Prod.map (fun r : ℝ => (r : UnitAddCircle))
      (fun A : G h => (A : P.next.Space)) =
      fun z : ℝ × G h => ((z.2 * P.lift z.1 : G h) : P.next.Space) :=
    funext fun z => P.rotate_mk z.1 z.2
  rw [he]
  exact QuotientGroup.continuous_mk.comp (continuous_snd.mul (P.lift_cont.comp continuous_fst))

theorem step : CircleStep P.next.Space L.Space P.next.action L.action := by
  let p : P.next.Space → L.Space := fun x => Quotient.liftOn' x (fun A : G h => (A : L.Space))
    fun A B e => QuotientGroup.eq.mpr ((P.eq_iff A B).mp (Quotient.sound' e)).1
  have hp : Continuous p := (QuotientGroup.isQuotientMap_mk P.next.H).continuous_iff.mpr
    QuotientGroup.continuous_mk
  have idc (A : G h) : A⁻¹ * A ∈ L.H := by rw [inv_mul_cancel]; exact L.H.one_mem
  refine ⟨p, P.rotate, hp, ?_, P.continuous_rotate, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective x
    rfl
  · intro x
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective x
    rw [← AddCircle.coe_zero, P.rotate_mk]
    exact ((P.compare A A _ _ (idc A) (P.lift_mem 0) L.H.one_mem).mpr (by
      rw [P.lift_val, inv_mul_cancel, P.one, zero_add]; rfl)).trans
        (congrArg QuotientGroup.mk (mul_one A))
  · intro a b x
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective b
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective x
    rw [← AddCircle.coe_add, P.rotate_mk, P.rotate_mk, P.rotate_mk, mul_assoc]
    apply (P.compare A A _ _ (idc A) (P.lift_mem _) (L.H.mul_mem (P.lift_mem _) (P.lift_mem _))).mpr
    rw [P.mul _ _ (P.lift_mem _) (P.lift_mem _), inv_mul_cancel, P.one, zero_add,
      P.lift_val, P.lift_val, P.lift_val, AddCircle.coe_add, add_comm]
  · intro a x
    obtain ⟨r,rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective x
    rw [action_mk, P.rotate_mk, P.rotate_mk, action_mk, shift_mul]
    apply (P.compare _ _ _ _ (idc _) (P.lift_mem _) ((L.stable _).mpr (P.lift_mem _))).mpr
    rw [inv_mul_cancel, P.one, zero_add, P.fixed _ (P.lift_mem _)]
  · intro x y
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨B,rfl⟩ := QuotientGroup.mk_surjective y
    intro e
    have hab : A⁻¹ * B ∈ L.H := QuotientGroup.eq.mp e
    obtain ⟨r,hr⟩ := QuotientAddGroup.mk_surjective (P.φ (A⁻¹ * B))
    refine ⟨(r : UnitAddCircle), ?_⟩
    rw [P.rotate_mk]
    exact ((P.compare A B _ _ hab (P.lift_mem _) L.H.one_mem).mpr (by
      rw [P.lift_val, P.one, add_zero]; exact hr)).trans (congrArg QuotientGroup.mk (mul_one B))

end Character
end Level
end NilBohr.PolyGroup
end
end

/-! ## NilBohr.NewtonCharacters -/

/-!
# Characters on successive polynomial subgroups

The coordinates are the Newton coefficients (forward differences at zero),
read modulo one. Once all smaller superdiagonals are integer-valued, a
coordinate on the next superdiagonal is additive modulo one. If the next
higher difference of that entry also vanishes modulo one, the character is
fixed by translation of the time variable. Binomial polynomials give a
continuous real lift which changes just one coordinate.
-/

section
noncomputable section
namespace NilBohr.PolyGroup

open Polynomial WeightedMatrices PolynomialRounding
open Finset
variable {n V : ℕ} {a : Fin n → ℕ} {h : Monotone a}

abbrev Index (n V : ℕ) := Fin n × Fin n × Fin (V+1)

def tests (a : Fin n → ℕ) (V : ℕ) : Finset (Index n V) :=
  univ.filter fun e => e.1 < e.2.1 ∧ e.2.2.val ≤ a e.2.1 - a e.1

def delta (f : ℝ → ℝ) (r : ℕ) : ℝ := ((fwdDiff (1 : ℝ))^[r]) f 0

theorem delta_add (f g : ℝ → ℝ) (r : ℕ) :
    delta (f + g) r = delta f r + delta g r := by
  simp only [delta, fwdDiff_iter_add, Pi.add_apply]

theorem delta_zero (f : ℝ → ℝ) (hzero : ∀ t, f t = 0) (r : ℕ) : delta f r = 0 := by
  simp [delta, fwdDiff_iter_eq_sum_shift, hzero]

def phase (A : G h) (i j : Fin n) (r : ℕ) : UnitAddCircle :=
  (delta (fun t => val A t i j) r : UnitAddCircle)

def coord (e : Index n V) (A : G h) : UnitAddCircle :=
  phase A e.1 e.2.1 e.2.2

theorem circle_zero (x : ℝ) : (x : UnitAddCircle) = 0 ↔ IsIntegralReal x := by
  simp only [AddCircle.coe_eq_zero_iff, IsIntegralReal, zsmul_eq_mul, mul_one]

theorem continuous_phase (i j : Fin n) (r : ℕ) :
    Continuous (fun A : G h => phase A i j r) := by
  apply (AddCircle.continuous_mk' (1 : ℝ)).comp
    (f := fun A : G h => delta (fun t => val A t i j) r)
  simp only [delta, fwdDiff_iter_eq_sum_shift]
  apply continuous_finsetSum
  intro k _
  rw [show (fun A : G h => ((-1 : ℤ) ^ (r - k) * r.choose k) •
    val A (0 + k • (1 : ℝ)) i j) = (fun A : G h =>
      (((-1 : ℤ) ^ (r-k) * r.choose k : ℤ) : ℝ) * val A (0 + k • (1 : ℝ)) i j)
      by simp only [zsmul_eq_mul]]
  exact continuous_const.mul ((continuous_val _).matrix_elem i j)

theorem phase_lattice (A : G h) (hA : IntegerValued A.mat) (i j : Fin n) (r : ℕ) :
    phase A i j r = 0 := by
  apply (circle_zero _).mpr
  apply fwdDiff_iter_integral_of_samples
  intro k _
  simpa only [zero_add, nsmul_eq_mul, mul_one, val, Int.cast_natCast] using hA (k : ℤ) i j

theorem phase_high (A : G h) (i j : Fin n) (r : ℕ) (hr : a j - a i < r) :
    phase A i j r = 0 := by
  change ((((fwdDiff (1 : ℝ))^[r]) (A.mat i j).eval 0 : ℝ) : UnitAddCircle) = 0
  rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt ((A.bound i j).trans_lt hr)]
  rfl

theorem phase_shift (A : G h) (i j : Fin n) (r : ℕ) :
    phase (shift A) i j r = phase A i j (r+1) + phase A i j r := by
  let f : ℝ → ℝ := fun t => val A t i j
  have he : (fun t => val (shift A) t i j) = fun t => f (t+1) := by
    funext t
    change val (move 1 A) t i j = val A _ i j
    rw [val_move, add_comm]
  unfold phase delta
  rw [he, fwdDiff_iter_comp_add, ← AddCircle.coe_add, fwdDiff_iter_succ_apply, sub_add_cancel]

theorem integral_entry (A : G h) (i j : Fin n)
    (hz : ∀ r, r ≤ a j - a i → phase A i j r = 0) (z : ℤ) :
    IsIntegralReal (val A z i j) := by
  apply polynomial_integral_on_int_of_initial_samples _ _ (A.bound i j)
  intro l hl
  have he := shift_eq_sum_fwdDiff_iter (1 : ℝ) (A.mat i j).eval l 0
  simp only [zero_add, nsmul_eq_mul, mul_one] at he
  rw [he]
  apply IsIntegralReal.sum
  intro r hr
  have hint := (circle_zero _).mp (hz r (Nat.le_trans (Nat.le_of_lt_succ (mem_range.mp hr)) hl))
  exact (show IsIntegralReal ((l.choose r : ℕ) : ℝ) from
    ⟨(l.choose r : ℤ), by push_cast; rfl⟩).mul hint

/-- Isolate the two non-cross terms in one entry of a unitriangular product. -/
theorem cross_integral (A B : G h) {i j : Fin n} (hij : i < j)
    (ha : ∀ k, i < k → k < j → ∀ z : ℤ, IsIntegralReal (val A z i k))
    (hb : ∀ k, i < k → k < j → ∀ z : ℤ, IsIntegralReal (val B z k j)) (z : ℤ) :
    IsIntegralReal (val (A * B) z i j - (val A z i j + val B z i j)) := by
  let f (k : Fin n) := val A z i k * val B z k j
  have hi : i ∈ (univ : Finset (Fin n)) := mem_univ _
  have hj : j ∈ (univ : Finset (Fin n)).erase i := mem_erase.mpr ⟨hij.ne', mem_univ _⟩
  have he : val (A * B) z i j =
      ((∑ k ∈ (univ.erase i).erase j, f k) + val A z i j) + val B z i j := by
    rw [val_mul, Matrix.mul_apply]
    change (∑ k, f k) = _
    rw [← sum_erase_add _ f hi, ← sum_erase_add _ f hj]
    simp only [f, (unit_val A _).2 i, (unit_val B _).2 j, one_mul, mul_one]
  rw [he, add_assoc, add_sub_cancel_right]
  apply IsIntegralReal.sum
  intro k hk
  obtain ⟨hkj,hk'⟩ := mem_erase.mp hk
  have hki := (mem_erase.mp hk').1
  rcases lt_or_gt_of_ne hki with hki | hik
  · rw [show f k = 0 by simp [f, (unit_val A _).1 i k hki]]
    exact IsIntegralReal.zero
  rcases lt_or_gt_of_ne hkj with hkj | hjk
  · exact (ha k hik hkj z).mul (hb k hik hkj z)
  rw [show f k = 0 by simp [f, (unit_val B _).1 k j hjk]]
  exact IsIntegralReal.zero

theorem phase_mul (A B : G h) {i j : Fin n} (hij : i < j)
    (ha : ∀ k, i < k → k < j → ∀ z : ℤ, IsIntegralReal (val A z i k))
    (hb : ∀ k, i < k → k < j → ∀ z : ℤ, IsIntegralReal (val B z k j)) (r : ℕ) :
    phase (A * B) i j r = phase A i j r + phase B i j r := by
  let f := fun t => val A t i j
  let g := fun t => val B t i j
  let e := fun t => val (A * B) t i j - (f t + g t)
  have he : (fun t => val (A * B) t i j) = e + (f + g) := by
    funext t
    simp [e]
  have he0 : (delta e r : UnitAddCircle) = 0 := by
    apply (circle_zero _).mpr
    apply fwdDiff_iter_integral_of_samples
    intro k _
    simpa only [e, f, g, zero_add, nsmul_eq_mul, mul_one, Int.cast_natCast] using
      cross_integral A B hij ha hb (k : ℤ)
  unfold phase
  rw [he, delta_add, delta_add, AddCircle.coe_add, he0, zero_add]
  rfl

end NilBohr.PolyGroup
end
end

/-! ## NilBohr.NewtonLifts -/

/-!
# Lifts for Newton coordinates

Real multiples of the binomial polynomial of order r change just the rth
Newton coordinate. Placing one such polynomial above the diagonal gives a
continuous lift for that coordinate in every intermediate quotient in which
the same coordinate has not yet been imposed.
-/

section
noncomputable section
namespace NilBohr.PolyGroup

open Polynomial WeightedMatrices PolynomialRounding Finset

variable {n V : ℕ} {a : Fin n → ℕ} {h : Monotone a}

def binom (r : ℕ) (x : ℝ) : ℝ[X] :=
  Polynomial.C (x / (r.factorial : ℝ)) * descPochhammer ℝ r

theorem binom_degree (r : ℕ) (x : ℝ) : (binom r x).natDegree ≤ r :=
  Polynomial.natDegree_mul_le.trans (by rw [natDegree_C, descPochhammer_natDegree, zero_add])

theorem binom_eval (r : ℕ) (x : ℝ) (l : ℕ) :
    (binom r x).eval (l : ℝ) = x * (l.choose r : ℝ) := by
  rw [binom, eval_mul, eval_C, Nat.cast_choose_eq_descPochhammer_div]
  ring

theorem delta_binom (r : ℕ) (x : ℝ) (k : ℕ) :
    delta (binom r x).eval k = if k = r then x else 0 := by
  rcases lt_trichotomy k r with h | rfl | h
  · rw [ite_eq_right h.ne, delta, fwdDiff_iter_eq_sum_shift]
    apply sum_eq_zero
    intro l hl
    have hlr := (Nat.le_of_lt_succ (mem_range.mp hl)).trans_lt h
    simp only [zero_add, nsmul_eq_mul, mul_one, binom_eval, Nat.choose_eq_zero_of_lt hlr,
      Nat.cast_zero, mul_zero, smul_zero]
  · rw [ite_eq_left rfl, delta, fwdDiff_iter_eq_partial_sum]
    rw [sum_eq_zero, zero_add, zero_add, binom_eval, Nat.choose_self, Nat.cast_one, mul_one]
    intro l hl
    rw [zero_add, binom_eval, Nat.choose_eq_zero_of_lt (mem_range.mp hl),
      Nat.cast_zero, mul_zero, smul_zero]
  · rw [ite_eq_right h.ne', delta,
      Polynomial.fwdDiff_iter_eq_zero_of_degree_lt ((binom_degree _ _).trans_lt h)]
    rfl

variable (h : Monotone a) (e : Index n V) (he : e ∈ tests a V)

include he in
def spike (x : ℝ) : G h where
  mat i j := if i = e.1 ∧ j = e.2.1 then binom e.2.2.val x else (1 : PolynomialReduction.PMat n) i j
  upper := by
    have hij := (mem_filter.mp he).2.1
    constructor
    · intro i j hji
      have hne : ¬ (i = e.1 ∧ j = e.2.1) := by
        rintro ⟨rfl,rfl⟩
        exact lt_asymm hij hji
      simp [hne, hji.ne']
    · intro i
      have hne : ¬ (i = e.1 ∧ i = e.2.1) := fun hv => hij.ne (hv.1.symm.trans hv.2)
      simp [hne]
  bound := by
    intro i j
    by_cases hpos : i = e.1 ∧ j = e.2.1
    · simp only [ite_eq_left hpos]
      rw [hpos.1,hpos.2]
      exact (binom_degree _ _).trans (mem_filter.mp he).2.2
    · simp only [ite_eq_right hpos]
      exact degreeBound_one a i j

theorem continuous_spike : Continuous (spike h e he) := by
  apply continuous_to_group
  intro t
  apply continuous_matrix
  intro i j
  by_cases hij : i = e.1 ∧ j = e.2.1
  · simp only [val, evalMat, spike, ite_eq_left hij, binom, eval_mul, eval_C]
    exact (continuous_id.div_const _).mul continuous_const
  · simp only [val, evalMat, spike, ite_eq_right hij]
    exact continuous_const

theorem coord_spike (x : ℝ) : coord e (spike h e he x) = (x : UnitAddCircle) := by
  unfold coord phase
  have he' : (fun t => val (spike h e he x) t e.1 e.2.1) =
      (binom e.2.2.val x).eval := by
    funext t
    simp [val, spike, evalMat]
  rw [he', delta_binom, ite_eq_left rfl]

theorem coord_spike_other (x : ℝ) (f : Index n V) (hf : f ∈ tests a V) (hne : f ≠ e) :
    coord f (spike h e he x) = 0 := by
  have hlt := (mem_filter.mp hf).2.1
  unfold coord phase
  by_cases hij : f.1 = e.1 ∧ f.2.1 = e.2.1
  · have hdeg : f.2.2.val ≠ e.2.2.val := fun ho =>
      hne (Prod.ext hij.1 (Prod.ext hij.2 (Fin.ext ho)))
    have he' : (fun t => val (spike h e he x) t f.1 f.2.1) =
        (binom e.2.2.val x).eval := by
      funext t
      simp only [val, spike, evalMat, ite_eq_left hij]
    rw [he', delta_binom, ite_eq_right hdeg]
    rfl
  · rw [delta_zero _ (fun t => by simp [val, evalMat, spike, hij, hlt.ne])]
    rfl

end NilBohr.PolyGroup
end
end

/-! ## NilBohr.NewtonTower -/

/-!
# The Newton coordinate tower

The successive characters are taken in order of increasing superdiagonal,
and in decreasing order of differences on any one entry. Every coordinate
used in a cross term is therefore already integral. The resulting tower
has height at most the number of positions times the number of coefficients.
-/

section
noncomputable section
namespace NilBohr.PolyGroup

open Polynomial WeightedMatrices PolynomialRounding SizeFunction Finset Alweiss
open TopologicalSpace

variable {n V : ℕ} {a : Fin n → ℕ} {h : Monotone a}

def gap (e : Index n V) := e.2.1.val - e.1.val

/-- The remaining finite set has a coordinate of least gap, and of
largest order among the remaining coordinates of that gap. -/
theorem first_test (s : Finset (Index n V)) (hs : s.Nonempty) :
    ∃ e ∈ s, (∀ f ∈ s, gap e ≤ gap f) ∧
      ∀ f ∈ s, gap f = gap e → f.2.2.val ≤ e.2.2.val := by
  obtain ⟨u,hu,hmin⟩ := s.exists_min_image gap hs
  let S := s.filter fun f => gap f = gap u
  have hne : S.Nonempty := ⟨u, mem_filter.mpr ⟨hu, rfl⟩⟩
  obtain ⟨e,he,hmax⟩ := S.exists_max_image (fun f => f.2.2.val) hne
  obtain ⟨he,hgap⟩ := mem_filter.mp he
  exact ⟨e,he,fun f hf => hgap.trans_le (hmin f hf),
    fun f hf heq => hmax f (mem_filter.mpr ⟨hf,heq.trans hgap⟩)⟩

variable (L : Level h)

/-- Membership of a group element is specified by the coordinates that
have already been processed. -/
def Imposed (s : Finset (Index n V)) : Prop :=
  ∀ A : G h, A ∈ L.H ↔ ∀ f ∈ tests a V, f ∉ s → coord f A = 0

theorem lower_integral (hv : ∀ i, a i ≤ V)
    {s : Finset (Index n V)} (hs : Imposed L s) (A : G h) (ha : A ∈ L.H)
    (i j : Fin n) (hij : i < j) (hgap : ∀ f ∈ s, j.val - i.val < gap f) :
    ∀ z : ℤ, IsIntegralReal (val A z i j) := by
  apply integral_entry
  intro r hr
  have hrv : r ≤ V := hr.trans ((Nat.sub_le _ _).trans (hv j))
  let f : Index n V := (i,j,⟨r,Nat.lt_succ_of_le hrv⟩)
  exact (hs A).mp ha f (mem_filter.mpr ⟨mem_univ _,hij,hr⟩)
    (fun hmem => (lt_irrefl _ (hgap f hmem)))

/-- Select a character that can be added to the list of imposed conditions. -/
theorem choose_character (hv : ∀ i, a i ≤ V) {s : Finset (Index n V)}
    (hs : Imposed L s) (hsub : s ⊆ tests a V) (hne : s.Nonempty) :
    ∃ e ∈ s, ∃ P : L.Character, P.φ = coord e := by
  obtain ⟨e,he,hmin,hmax⟩ := first_test s hne
  have hit := hsub he
  have hij := (mem_filter.mp hit).2.1
  refine ⟨e,he,{
    φ := coord e
    cont := continuous_phase _ _ _
    mul := ?_
    fixed := ?_
    zero := fun A hA => phase_lattice A hA _ _ _
    lift := spike h e hit
    lift_cont := continuous_spike h e hit
    lift_mem := ?_
    lift_val := coord_spike h e hit
  },rfl⟩
  · intro A B hA hB
    have hval : e.1.val < e.2.1.val := hij
    apply phase_mul A B hij
    · intro k hik hkj
      apply lower_integral L hv hs A hA _ _ hik
      intro f hf
      apply lt_of_lt_of_le _ (hmin f hf)
      change e.1.val < k.val at hik
      change k.val < e.2.1.val at hkj
      unfold gap
      omega
    · intro k hik hkj
      apply lower_integral L hv hs B hB _ _ hkj
      intro f hf
      apply lt_of_lt_of_le _ (hmin f hf)
      change e.1.val < k.val at hik
      change k.val < e.2.1.val at hkj
      unfold gap
      omega
  · intro A hA
    unfold coord
    rw [phase_shift]
    suffices phase A e.1 e.2.1 (e.2.2.val + 1) = 0 by rw [this,zero_add]
    by_cases hh : e.2.2.val + 1 ≤ a e.2.1 - a e.1
    · have ht : e.2.2.val + 1 ≤ V := hh.trans ((Nat.sub_le _ _).trans (hv _))
      let f : Index n V := (e.1,e.2.1,⟨e.2.2.val + 1,Nat.lt_succ_of_le ht⟩)
      exact (hs A).mp hA f (mem_filter.mpr ⟨mem_univ _,hij,hh⟩) (fun hf =>
        Nat.not_succ_le_self _ (hmax f hf rfl))
    · exact phase_high _ _ _ _ (lt_of_not_ge hh)
  · intro x
    apply (hs _).mpr
    intro f hf hnf
    exact coord_spike_other h e hit x f hf (fun hfe => hnf (hfe.symm ▸ he))

theorem finished {V : ℕ} (hv : ∀ i, a i ≤ V) (hs : Imposed L (∅ : Finset (Index n V))) :
    ∀ A ∈ L.H, IntegerValued A.mat := by
  intro A hA z i j
  change IsIntegralReal (val A z i j)
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact lower_integral L hv hs A hA i j hij (by simp) z
  · rw [(unit_val _ _).2]
    exact ⟨1, Int.cast_one⟩
  · rw [(unit_val _ _).1 _ _ hji]
    exact IsIntegralReal.zero

/-- Process the remaining coordinates one at a time, preserving the
tower structure and increasing its height by one per new condition. -/
theorem finish_tower (hv : ∀ i, a i ≤ V) (s : Finset (Index n V))
    (hsub : s ⊆ tests a V) (hs : Imposed L s) {k : ℕ} (ht : CircleTower k L.Space L.action) :
    ∃ M : Level h, CircleTower (k + s.card) M.Space M.action ∧
      ∀ A ∈ M.H, IntegerValued A.mat := by
  induction s using Finset.strongInductionOn generalizing L k with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨L,ht,finished L hv hs⟩
    obtain ⟨e,he,P,hφ⟩ := choose_character L hv hs hsub hne
    have hs' : Imposed P.next (s.erase e) := by
      intro A
      change (A ∈ L.H ∧ P.φ A = 0) ↔ _
      rw [hs A,hφ]
      constructor
      · rintro ⟨ha,h0⟩ f hf hnf
        by_cases heq : f = e
        · exact heq.symm ▸ h0
        · exact ha f hf (fun hfs => hnf (mem_erase.mpr ⟨heq,hfs⟩))
      · intro ha
        exact ⟨fun f hf hnf => ha f hf (fun hfe => hnf (mem_of_mem_erase hfe)),
          ha e (hsub he) (notMem_erase _ _)⟩
    let : CompactSpace L.Space := L.compact
    let : T2Space L.Space := L.hausdorff
    have ht' := CircleTower.step P.step ht
    obtain ⟨M, hm, hint⟩ := ih (s.erase e) (erase_ssubset he) P.next
      ((erase_subset _ _).trans hsub) hs' ht'
    refine ⟨M,?_,hint⟩
    rw [show k + s.card = k + 1 + (s.erase e).card by
      have := card_erase_add_one he
      omega]
    exact hm

def initial (h : Monotone a) : Level h where
  H := ⊤
  closed := isClosed_univ
  stable := fun _ => iff_of_true trivial trivial
  lattice := fun _ _ => trivial

theorem initial_tower (h : Monotone a) :
    CircleTower 0 (initial h).Space (initial h).action := by
  let : Subsingleton (initial h).Space := ⟨by
    intro x y
    obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨B,rfl⟩ := QuotientGroup.mk_surjective y
    exact QuotientGroup.eq.mpr (Subgroup.mem_top _)⟩
  exact CircleTower.base _

theorem full_tower (h : Monotone a) (hv : ∀ i, a i ≤ V) :
    ∃ M : Level h, CircleTower (tests a V).card M.Space M.action ∧
      ∀ A ∈ M.H, IntegerValued A.mat := by
  have hs : Imposed (initial h) (tests a V) := fun _ =>
    ⟨fun _ _ he hne => False.elim (hne he),fun _ => trivial⟩
  simpa only [zero_add] using finish_tower (initial h) hv _ (Finset.Subset.refl _) hs (initial_tower h)

end NilBohr.PolyGroup
end
end

/-! ## NilBohr.AlweissWeightedCircleTower -/

/-!
# Realizing homogeneous dilations on the polynomial circle tower

At the final level, evaluation at zero followed by the size function
descends to the quotient by all integer-valued polynomial matrices.
The number of circles used is bounded by the number of matrix entries
times one plus the largest dilation exponent.
-/

section
noncomputable section
namespace NilBohr.Alweiss

open PolyGroup SizeFunction PolynomialRounding WeightedMatrices ReverseModels

variable {n V : ℕ} {a : Fin n → ℕ} {h : Monotone a}

/-- The observable at the top of the tower, evaluated along the orbit of
the polynomial lift. -/
theorem level_observation (M : Level h) (hM : ∀ A ∈ M.H, IntegerValued A.mat)
    (B : Matrix (Fin n) (Fin n) ℝ) (hB : UnitUpper B) :
    ∃ (x : M.Space) (F : M.Space → ℝ), Continuous F ∧
      ∀ d : ℕ, F (M.action^[d] x) = size (dilate a (d : ℝ) B) := by
  let f (A : G h) := size (val A 0)
  have hf : Continuous f := continuous_size_comp _ (continuous_val 0) (fun A => unit_val A 0)
  have hrel : ∀ A C : G h, QuotientGroup.leftRel M.H A C → f A = f C := by
    intro A C hrel
    have hi := hM _ (QuotientGroup.leftRel_apply.mp hrel) 0
    rw [Int.cast_zero] at hi
    let L : Lattice n := ⟨val (A⁻¹ * C) 0, unit_val _ _, hi⟩
    have he : val C 0 = val A 0 * L.val := by
      change val C 0 = val A 0 * val (A⁻¹ * C) 0
      rw [← val_mul, mul_inv_cancel_left]
    unfold f
    rw [he, size_mul_lattice]
  let F (x : M.Space) := Quotient.liftOn' x f hrel
  let P : G h := ⟨polynomialLift a B, lift_unitUpper a B hB, lift_degreeBound a B⟩
  refine ⟨(P : M.Space), F, hf.quotient_liftOn' hrel, ?_⟩
  intro d
  have hs : Function.Semiconj (fun A : G h => (A : M.Space)) shift M.action :=
    fun A => (M.action_mk A).symm
  change F (M.action^[d] ((fun A : G h => (A : M.Space)) P)) = _
  rw [← hs.iterate_right d P]
  change size (val (shift^[d] P) 0) = _
  rw [shift_iterate, add_zero]
  exact congrArg size (lift_eval a B d)

theorem test_card_bound (hn : n ≤ V) (a : Fin n → ℕ) :
    (tests a V).card ≤ V * (V * (V + 1)) := by
  apply (Finset.card_le_univ _).trans
  simp only [Index, Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul hn (Nat.mul_le_mul_right _ hn)

/-- Uniformity holds over all coefficients and all admissible exponent
lists of the indicated dimensions. -/
theorem weighted_circle_tower : TowerModels := by
  intro V
  refine ⟨V * (V * (V + 1)), ?_⟩
  intro n hn a ha hv B hB
  obtain ⟨M, ht, hM⟩ := full_tower ha.monotone hv
  exact ⟨(tests a V).card, M.Space, inferInstance, M.compact, M.hausdorff,
    M.action, test_card_bound hn a, ht, level_observation M hM B hB⟩

end NilBohr.Alweiss
end
end

/-! ## Katznelson.FreePhases -/

section
noncomputable section
namespace NilBohr.Alweiss
open SizeFunction PolynomialRounding WeightedMatrices ReverseModels

/-- Uniform rank bound for bounded families. For each family the same
real subspace works for every open target it meets, at any tolerance. -/
theorem free_phases (k : ℕ) :
    ∃ D : ℕ, ∀ (N : ℕ) (η : ℝ), 0 < η →
      ∃ θ : Torus N, ‖θ‖ ≤ η ∧
      ∀ m : ℕ, m ≤ k → ∀ P : Fin m → SpecialGP, (∀ i, complexity (P i) ≤ k) →
      ∃ L : Submodule ℝ (Fin N → ℝ), Module.finrank ℝ ((Fin N → ℝ) ⧸ L) ≤ D ∧
      ∀ O : Set (Torus N), IsOpen O → (∃ u ∈ L, (fun i => (u i : UnitAddCircle)) ∈ O) →
      ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, (0 < d ∧ d • θ ∈ O) ∧
        ∀ i, Safe (P i) d ∧ integerDistance ((P i).eval d) < ε := by
  obtain ⟨D,hD⟩ := weighted_circle_tower (k * (k + 1) * (k + 1))
  refine ⟨D,fun N η hη => ?_⟩
  obtain ⟨t,rfl,ht,hind⟩ := tiny_frequency hη N
  refine ⟨torusPoint t.len t.freq,?_,fun m hmk P hP => ?_⟩
  · apply (pi_norm_le_iff_of_nonneg hη.le).mpr
    intro i
    rw [torusPoint,UnitAddCircle.norm_eq]
    exact (round_le _ 0).trans (by simpa using (ht i i.isLt).le)
  obtain ⟨n, hn, a, B, ha, hb, hB, hdec⟩ := bounded_decoder (D := k) P
    (fun i => (degree_le_complexity (P i)).trans (hP i))
  have hm : m * (k + 1) * (k + 1) ≤ k * (k + 1) * (k + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmk)
  obtain ⟨r, X, τ, hc, hmtr, T, hr, hT, x, F, hF, hvalue⟩ :=
    hD n (hn.trans hm) a ha (fun i => (hb i).trans hm) B hB
  obtain ⟨Z, τ', hc', ht', R, g, hg, z, hz⟩ := hT.minimal_model x
  have hval (d : ℕ) : (F ∘ g) (R^[d] z) = size (dilate a (d : ℝ) B) := by
    rw [Function.comp_apply, hg.intertwines.iterate_right, hz, hvalue]
  have hzero : (F ∘ g) z = 0 := by
    simpa only [Function.iterate_zero_apply, Nat.cast_zero, dilate_zero a ha B hB,
      NilSystems.size_one] using hval 0
  obtain ⟨H, π, hH, hπ, hfactor, hfiber⟩ :=
    joint_fiber R hg.minimal (torusPoint t.len t.freq) z
  obtain ⟨W,hw,he⟩ := hT.spectrum hg z hind
  have hr' : Module.finrank ℝ W ≤ D := by simpa [emptyPrefix] using hw.trans (Nat.add_le_add_left hr _)
  have hs (w : Fin t.len → ℤ) (hb' : ∀ b ∈ H, ∑ j, w j • b j = 0) :
      (fun j => (w j : ℝ)) ∈ W := by
    obtain ⟨f,hf⟩ := row_eigen H hπ hfactor w hb'
    exact he w f hf
  obtain ⟨L,hL,hsub⟩ := subspace_from_span H hH W hr' hs
  refine ⟨L,hL,?_⟩
  rintro O hO ⟨u,hu,ho⟩ ε hε
  let U := (F ∘ g) ⁻¹' Set.Iio ((min (1/2) ε)^2)
  have hU : IsOpen U := isOpen_Iio.preimage (hF.comp hg.cont)
  have hm' : z ∈ U := show (F ∘ g) z < (min (1/2) ε)^2 by rw [hzero]; positivity
  obtain ⟨_,⟨h1,h2⟩,d,rfl⟩ :=
    mem_closure_iff.mp (hfiber _ (hsub u hu)) _ (hU.prod hO) ⟨hm',ho⟩
  refine ⟨d+1,⟨Nat.succ_pos _,h2⟩,hdec _ (Nat.succ_pos _) ε hε ?_⟩
  rw [← hval]
  exact h1

end NilBohr.Alweiss
end
end

/-! ## Katznelson.UniformHits -/

section
noncomputable section
namespace NilBohr.Alweiss
open Filter Topology

def HitsAt (S : Set ℕ) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ k → ∀ P : Fin m → SpecialGP, (∀ i, complexity (P i) ≤ k) →
    ∃ d ∈ S, ∀ i, integerDistance ((P i).eval d) < ε

theorem hits_bounded {S : Set ℕ} {k : ℕ} {ε : ℝ}
    (hw : ∀ m : ℕ, 0 < m → m ≤ k → ∀ P : Fin m → SpecialGP, (∀ i, complexity (P i) ≤ k) →
      ∃ d ∈ S, ∀ i, Safe (P i) d ∧ integerDistance ((P i).eval d) < ε) :
    ∃ N : ℕ, HitsAt {d | d ∈ S ∧ d ≤ N} k ε := by
  by_contra hfail
  simp only [HitsAt,Set.mem_ofPred_eq] at hfail
  push Not at hfail
  choose m hm hmk P hbound hn using hfail
  let f := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨r, hr, hrk, hr'⟩ := limit_integer f m k
    (Eventually.of_forall fun n => ⟨hm n, hmk n⟩)
  let test (n : ℕ) (i : Fin r) :=
    if hi : i.val < m n then P n ⟨i.val, hi⟩ else SpecialGP.atom 0 1 one_pos
  have htest (i : Fin r) : ∀ᶠ n in (f : Filter ℕ), complexity (test n i) ≤ k := by
    filter_upwards [hr'] with n hn'
    have hlt : i.val < m n := hn'.symm ▸ i.isLt
    simp only [test, dite_eq_left hlt]
    exact hbound _ _
  choose Q hQ hconv using fun i : Fin r => compact_single f k (fun n => test n i) (htest i)
  obtain ⟨d, hd, hdQ⟩ := hw r hr hrk Q hQ
  have hlim : ∀ᶠ n in (f : Filter ℕ), ∀ i : Fin r,
      integerDistance ((test n i).eval d) < ε := by
    apply eventually_all.mpr
    intro i
    let v := (Q i).eval d
    have hh := (hconv i d (hdQ i).1).sub_const (round v : ℝ)
    have hdist := hh.abs.eventually (gt_mem_nhds (show |v - (round v : ℝ)| <
      ε from (hdQ i).2))
    exact hdist.mono fun n hdn => lt_of_le_of_lt (round_le _ _) hdn
  have hge : ∀ᶠ n in (f : Filter ℕ), d ≤ n :=
    (eventually_ge_atTop d).filter_mono (Ultrafilter.of_le _)
  obtain ⟨n, hnr, hdn, hgood⟩ := (hr'.and (hge.and hlim)).exists
  obtain ⟨j, hj⟩ := hn n d ⟨hd,hdn⟩
  have hy := hgood ⟨j.val, by rw [← hnr]; exact j.isLt⟩
  simp only [test, dite_eq_left j.isLt, Fin.eta] at hy
  exact (not_lt_of_ge hj) hy

end NilBohr.Alweiss
end
end

/-! ## Katznelson.MultipleHits -/

section
noncomputable section
namespace NilBohr.Alweiss
open Finset

variable {S : Set ℕ} {k T : ℕ} {ε : ℝ}

theorem one_coeff {a : ℝ} (ha : |a| ≤ 1) :
    complexity (SpecialGP.atom a 1 one_pos) ≤ 1 := by
  rw [complexity]
  exact max_le (Nat.ceil_le.mpr (by simpa using ha)) le_rfl

theorem multiple_of_short {d : ℕ} (hT : 0 < T)
    (h : integerDistance ((SpecialGP.atom (1/T) 1 one_pos).eval d) < 1/T) : T ∣ d := by
  have hp : 0 < (T : ℝ) := by positivity
  rw [SpecialGP.eval,pow_one,one_div,inv_mul_eq_div,integerDistance] at h
  let z := round ((d:ℝ)/T)
  have he : |(d:ℝ) - T*(z:ℝ)| < 1 := by
    rw [show (d:ℝ) - T*(z:ℝ) = ((d:ℝ)/T - z) * T by field_simp,abs_mul,abs_of_pos hp]
    exact (lt_div_iff₀ hp).mp (by rw [one_div]; exact h)
  have hh : |(d:ℤ) - T*z| < 1 := by exact_mod_cast he
  rw [abs_lt] at hh
  exact Int.natCast_dvd_natCast.mp ⟨z,by omega⟩

theorem HitsAt.multiples (hT : 0 < T)
    (h : HitsAt S (k+1) (min ε (1/T))) :
    HitsAt {d | d ∈ S ∧ T ∣ d} k ε := by
  intro m hm hmk P hP
  let A : SpecialGP := .atom (1/T) 1 one_pos
  let Q : Fin (m+1) → SpecialGP := Fin.cons A P
  have hQ : ∀ i, complexity (Q i) ≤ k+1 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [show Q 0 = A from Fin.cons_zero _ _]
      have hh : (1:ℝ) ≤ T := by exact_mod_cast hT
      apply (one_coeff _).trans (show 1 ≤ k+1 by omega)
      rw [abs_of_pos (by positivity)]
      exact div_le_self zero_le_one hh
    rw [show Q j.succ = P j from Fin.cons_succ _ _ _]
    exact (hP j).trans (Nat.le_succ _)
  obtain ⟨d,hd,hg⟩ := h (m+1) (by omega) (by omega) Q hQ
  refine ⟨d,⟨hd,multiple_of_short hT ?_⟩,fun i => ?_⟩
  · simpa [Q,A] using (hg 0).trans_le (min_le_right _ _)
  simpa [Q] using (hg i.succ).trans_le (min_le_left _ _)

end NilBohr.Alweiss
end
end

/-! ## Katznelson.RealWord -/

section
noncomputable section
namespace Katznelson.Tower
open FiniteRotation Spin NilBohr.Alweiss

/-- Finite uniformly hitting family and a periodic word. The divisibility
modulus may be a multiple of the prescribed slow-motion interval. -/
structure RealWord (T b k : ℕ) (δ ε : ℝ) where
  N : ℕ
  pos : 0 < N
  divides : T ∣ N
  S : Set ℕ
  hits : HitsAt S k ε
  legal : ∀ d ∈ S, T < d ∧ T ∣ d ∧ d < N
  z : ℝ → Spin
  cont : Continuous z
  per : Function.Periodic z N
  slow : ∀ (x : ℝ) (t : ℤ), |(t:ℝ)| ≤ T → dist (z (x+t)) (z x) < δ
  act : ∀ x : ℝ, ∀ d ∈ S, dist (z (x+(d:ℝ))) (rot (root b)*z x) < δ

theorem real_word {T b : ℕ} (hT : 0 < T) (hb : 2 ≤ b) (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) : Nonempty (RealWord T b k δ ε) := by
  obtain ⟨D,hD⟩ := free_phases (k+1)
  obtain ⟨A⟩ := torus_rotations hb D hδ
  obtain ⟨ρ,hρ,hcont⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous A.cont) δ hδ
  have ht : 0 < (T:ℝ) := by positivity
  obtain ⟨θ,hθ,h⟩ := hD A.N (ρ/T/2) (by positivity)
  let W := {d : ℕ | 0 < d ∧ d • θ ∈ A.O}
  let e := min ε (1/((2*T:ℕ):ℝ))
  obtain ⟨B,hB⟩ : ∃ B : ℕ, HitsAt {d | d ∈ W ∧ d ≤ B} (k+1) e := by
    apply hits_bounded
    intro m _ hm P hP
    obtain ⟨L,hL,hw⟩ := h m hm P hP
    exact hw _ A.op (A.hit L hL) e (by unfold e; positivity)
  let S := {d : ℕ | (d ∈ W ∧ d ≤ B) ∧ 2*T ∣ d}
  have hs : HitsAt S k ε := HitsAt.multiples (by positivity : 0 < 2*T) hB
  have ha : ‖θ‖ < ρ/T := hθ.trans_lt (half_lt_self (by positivity))
  obtain ⟨Q,hQ,hdiv,a,ha',hz,hits⟩ := close_grid θ A.op (S := S) (B := B)
    (fun _ hd => ⟨hd.1.2,hd.1.1.2⟩) ha hT
  obtain ⟨w,hw⟩ := drop_onto a
  let p : ℝ →+ (Fin A.N → Katznelson.Torus) :=
    { toFun := fun t => dropT (t • w)
      map_zero' := by ext; simp [dropT]
      map_add' := fun t r => by rw [add_smul,drop_add] }
  have hp : Continuous p := by
    apply continuous_pi
    intro i
    exact QuotientAddGroup.continuous_mk.comp (continuous_id.mul (continuous_const (y := w i)))
  have h1 : p 1 = a := by change dropT ((1:ℝ) • w) = a; rwa [one_smul]
  have ht' (z : ℤ) : p z = z • a := by rw [← h1,← map_zsmul]; simp
  refine ⟨⟨Q,by omega,hdiv,S,hs,?_,fun t => A.f (p t),A.cont.comp hp,?_,?_,?_⟩⟩
  · rintro d ⟨⟨⟨hd,_⟩,hl⟩,hdv⟩
    have := Nat.le_of_dvd hd hdv
    exact ⟨by omega,dvd_trans (dvd_mul_left T 2) hdv,hl.trans_lt hQ⟩
  · intro x
    simp only [map_add,show p ↑Q = 0 by simpa using (ht' Q).trans hz,add_zero]
  · intro x t hle
    apply hcont
    rw [map_add,ht',dist_eq_norm,add_sub_cancel_left]
    have hbound := norm_zsmul_le t a
    rw [Int.norm_eq_abs] at hbound
    exact hbound.trans_lt ((mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans_lt
      (by rw [mul_comm]; exact (lt_div_iff₀ ht).mp ha'))
  intro x d hd
  simp only [map_add,show p ↑d = d • a by simpa using ht' d]
  exact (A.act _ (hits d hd) _).trans_lt (half_lt_self hδ)

end Katznelson.Tower
end
end

/-! ## Katznelson.SimpleTests -/

section
noncomputable section
namespace Katznelson.Tower
open NilBohr NilBohr.Alweiss

theorem hit_simple {S : Set ℕ} {k : ℕ} {η : ℝ} (h : HitsAt S (k+1) η) :
    UniformTest k η ((fun d : ℕ => (d:ℤ)) '' S) := by
  intro x
  have ht (i : Fin k) : ∃ a : ℝ, (a : Torus) = x i ∧ |a| ≤ 1 := by
    obtain ⟨u,hu⟩ : ∃ u : ℝ, (u : Torus) = x i := QuotientAddGroup.mk_surjective _
    exact ⟨u-round u,(torus_sub_integer u _).trans hu,(abs_sub_round u).trans (by norm_num)⟩
  choose a ha he using ht
  let Q : Fin (k+1) → SpecialGP := Fin.cons (.atom 0 1 one_pos)
    (fun i => .atom (a i) 1 one_pos)
  have hQ (i) : complexity (Q i) ≤ k+1 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Q,Fin.cons_zero]
      exact (one_coeff (by norm_num)).trans (by omega)
    simp only [Q,Fin.cons_succ]
    exact (one_coeff (he j)).trans (by omega)
  obtain ⟨d,hd,hx⟩ := h (k+1) (by omega) le_rfl Q hQ
  refine ⟨d,⟨d,hd,rfl⟩,fun i => ?_⟩
  rw [← ha i,natCast_zsmul,← AddCircle.coe_nsmul,nsmul_eq_mul,UnitAddCircle.norm_eq]
  simpa [integerDistance,Q,SpecialGP.eval,mul_comm] using hx i.succ

end Katznelson.Tower
end
end

/-! ## Glasner.Signal -/

/-! The continuous torus word from the new nil-Bohr certificate gives the
real signal directly, with positive shifts. The linear tests are a
special case of the bounded-complexity tests in that construction. -/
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
  obtain ⟨W⟩ := real_word hT hb (d+1) hδ hη
  refine ⟨⟨W.N,W.pos,W.divides,(fun r : ℕ => (r:ℤ)) '' W.S,?_,hit_simple W.hits,
    W.z,W.cont,W.per,W.slow,?_⟩⟩
  · rintro _ ⟨r,hr,rfl⟩
    obtain ⟨h,h₁,h₂⟩ := W.legal r hr
    dsimp only
    refine ⟨by omega,Int.natCast_dvd_natCast.mpr h₁,?_⟩
    rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
    exact_mod_cast h₂
  rintro x _ ⟨r,hr,rfl⟩
  simpa only [Int.cast_natCast] using W.act x r hr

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

/-! ## Palomar.Challenge -/

/-! The assertion uses only Mathlib. There are no dummy proofs. -/
section
namespace Katznelson.Submission
open TopologicalSpace

def GlasnerProblem : Prop :=
    ∃ (G : Type) (_ : TopologicalSpace G) (_ : Group G), IsTopologicalGroup G ∧
      PolishSpace G ∧ (∀ x y : G, x*y = y*x) ∧
      (∀ χ : G →* Circle, Continuous χ → χ = 1) ∧
      ∃ g : G, DenseRange (fun n : ℤ => g ^ n) ∧
        ∃ (X : Type) (_ : TopologicalSpace X), Nonempty X ∧ CompactSpace X ∧
          MetrizableSpace X ∧ ∃ a : G → X → X, Continuous (Function.uncurry a) ∧
            (∀ x, a 1 x = x) ∧ (∀ h k x, a (h*k) x = a h (a k x)) ∧
            ∀ x, a g x ≠ x

end Katznelson.Submission
end

/-! ## Palomar.Solution -/

section
namespace Katznelson.Submission

theorem solution : GlasnerProblem := Katznelson.Glasner.glasner

end Katznelson.Submission
end
