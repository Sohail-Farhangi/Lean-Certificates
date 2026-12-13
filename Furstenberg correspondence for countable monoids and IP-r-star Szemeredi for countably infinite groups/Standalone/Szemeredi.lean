module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.PresentedMonoid.Basic
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Combinatorics.Hindman
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Set.FiniteExhaustion
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Curry
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Minimal
public import Mathlib.Order.Zorn
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Semigroup
public import Mathlib.Topology.Compactification.StoneCech
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! # Furstenberg correspondence and mixed recurrence

Partial formalization. The correspondence theorem and one-action mixed theorem are unconditional.
The all-length theorem is reduced to IdempotentRecurrence k. See the reader guide for scope. -/

@[expose] public section

/-! ## Symbols -/

section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Szemeredi

abbrev Gamma := FreeGroup ℕ

abbrev ShiftSpace (k : ℕ) := (Fin k → Gamma) → Bool

instance gammaCountable : Countable Gamma := inferInstanceAs (Countable (Quot _))

def symShift {k : ℕ} (g : Fin k → Gamma) (x : ShiftSpace k) : ShiftSpace k :=
  fun t => x (t * g)

def prefixMap {G : Type*} [Monoid G] {k : ℕ} (j : Fin (k + 1)) (g : G) : Fin k → G :=
  fun i => if i.val < j.val then g else 1

def mainEvent (k : ℕ) : Set (ShiftSpace k) := {x | x 1 = true}

def cornerEvent (k : ℕ) (g : Gamma) : Set (ShiftSpace k) :=
  {x | ∀ j : Fin (k+1), x (prefixMap j g) = true}

def ShiftInvariant {k : ℕ} (μ : ProbabilityMeasure (ShiftSpace k)) : Prop :=
  ∀ a : Fin k → Gamma, MeasurePreserving (symShift a) (μ : Measure _) μ

attribute [local instance] Ultrafilter.mul

/-- The specialization of Proposition 3.1 used for the compactness reduction. -/
def IdempotentRecurrence (k : ℕ) : Prop :=
  ∀ μ : ProbabilityMeasure (ShiftSpace k), ShiftInvariant μ →
    0 < (μ : Measure _).real (mainEvent k) →
    ∀ p : Ultrafilter Gamma, p * p = p →
      ∃ c : ℝ, 0 < c ∧
        Tendsto (fun g => (μ : Measure _).real (cornerEvent k g)) p (𝓝 c)

theorem continuous_symShift {k : ℕ} (a : Fin k → Gamma) : Continuous (symShift a) :=
  continuous_pi fun t => continuous_apply (t * a)

theorem isClopen_mainEvent (k : ℕ) : IsClopen (mainEvent k) :=
  (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply 1)

theorem isClopen_cornerEvent (k : ℕ) (g : Gamma) : IsClopen (cornerEvent k g) := by
  rw [cornerEvent, ofPred_forall]
  exact isClopen_iInter_of_finite fun j =>
    (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply (prefixMap j g))

end Szemeredi
end
end

/-! ## Systems -/

/-! # Joint actions and their cumulative return correlations -/

section
noncomputable section

open MeasureTheory Set

namespace Szemeredi

/-- A probability-preserving action of the direct product of k copies of G.
Restricting to the factors gives k cross-commuting actions. -/
structure PSystem (k : ℕ) (G : Type*) [Group G] (X : Type*) [MeasurableSpace X] where
  μ : Measure X
  prob : IsProbabilityMeasure μ
  T : (Fin k → G) → X → X
  one : ∀ x, T 1 x = x
  mul : ∀ a b x, T (a * b) x = T a (T b x)
  mp : ∀ a, MeasurePreserving (T a) μ μ

attribute [instance] PSystem.prob

namespace PSystem

variable {k : ℕ} {G : Type*} [Group G] {X : Type*} [MeasurableSpace X]
  (P : PSystem k G X)

def corner (A : Set X) (g : G) : Set X :=
  {x | ∀ j : Fin (k+1), P.T (prefixMap j g) x ∈ A}

def corr (A : Set X) (g : G) : ℝ := P.μ.real (P.corner A g)

theorem measurableSet_corner {A : Set X} (hA : MeasurableSet A) (g : G) :
    MeasurableSet (P.corner A g) := by
  rw [corner, ofPred_forall]
  exact MeasurableSet.iInter fun j => (P.mp (prefixMap j g)).measurable hA

@[simp] theorem corner_one (A : Set X) : P.corner A 1 = A := by
  have e (j : Fin (k + 1)) : prefixMap j (1 : G) = 1 := by
    ext
    simp [prefixMap]
  ext x
  simp [corner, e, P.one]

@[simp] theorem corr_one (A : Set X) : P.corr A 1 = P.μ.real A := by
  simp only [corr, corner_one]

end PSystem
end Szemeredi
end
end

/-! ## Rank -/

/-!
# From idempotent recurrence on a single symbolic space to uniform finite rank

This is the compactness argument of Section 3.1. All groups and spaces used
in the recurrence hypothesis are fixed once k is given. The finite words retain
their order.
-/

section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Szemeredi

private theorem continuous_cylinder {k : ℕ} {E : Set (ShiftSpace k)} (hE : IsClopen E) :
    Continuous (fun μ : ProbabilityMeasure (ShiftSpace k) => (μ : Measure _).real E) := by
  simp only [ProbabilityMeasure.measureReal_eq_coe_coeFn]
  apply NNReal.continuous_coe.comp
  rw [continuous_iff_continuousAt]
  intro μ
  exact ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto tendsto_id hE

theorem isClosed_shiftInvariant (k : ℕ) :
    IsClosed {μ : ProbabilityMeasure (ShiftSpace k) | ShiftInvariant μ} := by
  have heq : {μ : ProbabilityMeasure (ShiftSpace k) | ShiftInvariant μ} =
      ⋂ a : Fin k → Gamma, {μ | μ.map (symShift a) = μ} := by
    ext μ
    simp only [mem_ofPred_eq, mem_iInter, ShiftInvariant]
    exact forall_congr' fun a =>
      ⟨fun h => ProbabilityMeasure.toMeasure_injective h.map_eq,
       fun h => ⟨(continuous_symShift a).measurable, congrArg ProbabilityMeasure.toMeasure h⟩⟩
  rw [heq]
  exact isClosed_iInter fun a =>
    isClosed_eq (ProbabilityMeasure.continuous_map (continuous_symShift a)) continuous_id

/-- The stream definition in Mathlib agrees, in the needed direction, with
nonempty sublists of finite initial segments. -/
theorem finite_word_of_stream {G : Type*} [Monoid G] {a : Stream' G} {g : G}
    (h : Hindman.FP a g) :
    ∃ (n : ℕ) (l : List ℕ), l.Sublist (List.range n) ∧ l ≠ [] ∧ (l.map a.get).prod = g := by
  induction h with
  | head a =>
    exact ⟨1, [0], List.Sublist.refl _, by simp, by rw [List.map_singleton, List.prod_singleton]⟩
  | of_tail a m _ ih =>
    obtain ⟨n, l, hl, hn, he⟩ := ih
    refine ⟨n + 1, l.map Nat.succ, ?_, by simpa using hn, ?_⟩
    · rw [List.range_succ_eq_map]
      exact (hl.map Nat.succ).cons 0
    · rw [List.map_map]
      exact he
  | cons a m _ ih =>
    obtain ⟨n, l, hl, _, he⟩ := ih
    refine ⟨n + 1, 0 :: l.map Nat.succ, ?_, by simp, ?_⟩
    · rw [List.range_succ_eq_map]
      exact (hl.map Nat.succ).cons_cons 0
    · rw [List.map_cons, List.prod_cons, List.map_map]
      exact congrArg (a.head * ·) he

/-- The qualitative recurrence hypothesis gives one increasing word on the generators. -/
theorem symbolic_return {k : ℕ} (h : IdempotentRecurrence k)
    (μ : ProbabilityMeasure (ShiftSpace k)) (hi : ShiftInvariant μ)
    (hm : 0 < (μ : Measure _).real (mainEvent k)) :
    ∃ (n : ℕ) (l : List ℕ), l.Sublist (List.range n) ∧ l ≠ [] ∧
      0 < (μ : Measure _).real (cornerEvent k (l.map FreeGroup.of).prod) := by
  obtain ⟨p, he, hp⟩ := Hindman.exists_idempotent_ultrafilter_le_FP
    (FreeGroup.of : Stream' Gamma)
  obtain ⟨c, hc, ht⟩ := h μ hi hm p he
  obtain ⟨g, hg, hg'⟩ := (hp.and (ht.eventually (lt_mem_nhds hc))).exists
  obtain ⟨n, l, hl, hn, hprod⟩ := finite_word_of_stream hg
  refine ⟨n, l, hl, hn, ?_⟩
  change (l.map FreeGroup.of).prod = g at hprod
  rw [hprod]
  exact hg'

/-- One prescribed infinite sequence in the free group. This is the only
recurrence information needed in the compactness step. -/
def WordReturn (k : ℕ) (δ b : ℝ) : Prop :=
  ∀ μ : ProbabilityMeasure (ShiftSpace k), ShiftInvariant μ →
    δ ≤ (μ : Measure _).real (mainEvent k) →
    ∃ (n : ℕ) (l : List ℕ), l.Sublist (List.range n) ∧ l ≠ [] ∧
      b < (μ : Measure _).real (cornerEvent k (l.map FreeGroup.of).prod)

/-- Compactness gives a uniform threshold strictly above the input b. -/
theorem uniformRankAt {k : ℕ} {δ b : ℝ} (h : WordReturn k δ b) :
    ∃ r : ℕ, 0 < r ∧ ∃ ε : ℝ, b < ε ∧
      ∀ μ : ProbabilityMeasure (ShiftSpace k), ShiftInvariant μ →
        δ ≤ (μ : Measure _).real (mainEvent k) →
        ∃ l : List ℕ, l.Sublist (List.range r) ∧ l ≠ [] ∧
          ε < (μ : Measure _).real (cornerEvent k (l.map FreeGroup.of).prod) := by
  let K := {μ : ProbabilityMeasure (ShiftSpace k) | ShiftInvariant μ} ∩
    {μ | δ ≤ (μ : Measure _).real (mainEvent k)}
  have hK : IsCompact K :=
    ((isClosed_shiftInvariant k).inter
      (isClosed_le continuous_const (continuous_cylinder (isClopen_mainEvent k)))).isCompact
  let I := ℕ × {ε : ℝ // b < ε}
  let U : I → Set (ProbabilityMeasure (ShiftSpace k)) := fun i =>
    {μ | ∃ l : List ℕ, l.Sublist (List.range i.1) ∧ l ≠ [] ∧
      i.2.val < (μ : Measure _).real (cornerEvent k (l.map FreeGroup.of).prod)}
  have ho (i : I) : IsOpen (U i) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro μ ⟨l, hl, hn, hm⟩
    have he := (continuous_cylinder (isClopen_cornerEvent k (l.map FreeGroup.of).prod))
    exact mem_of_superset (he.continuousAt (lt_mem_nhds hm)) fun ν hν => ⟨l, hl, hn, hν⟩
  have hc : K ⊆ ⋃ i, U i := by
    rintro μ ⟨hi, hm⟩
    obtain ⟨n, l, hl, hn, he⟩ := h μ hi hm
    obtain ⟨ε, hε, he'⟩ := exists_between he
    exact mem_iUnion.mpr ⟨(n, ⟨ε, hε⟩), l, hl, hn, he'⟩
  have hd : Directed (· ⊆ ·) U := by
    have mono (i j : I) (hn : i.1 ≤ j.1) (he : j.2.val ≤ i.2.val) : U i ⊆ U j := by
      rintro μ ⟨l, hl, hne, hm⟩
      exact ⟨l, hl.trans (List.range_sublist.mpr hn), hne, he.trans_lt hm⟩
    intro i j
    refine ⟨(max i.1 j.1, ⟨min i.2.val j.2.val, lt_min i.2.property j.2.property⟩),
      mono _ _ (le_max_left _ _) (min_le_left _ _),
      mono _ _ (le_max_right _ _) (min_le_right _ _)⟩
  let : Nonempty I := ⟨(0, ⟨b+1, lt_add_one _⟩)⟩
  obtain ⟨i, hi⟩ := hK.elim_directed_cover U ho hc hd
  refine ⟨i.1 + 1, Nat.succ_pos _, i.2.val, i.2.property, ?_⟩
  intro μ hμ hmass
  obtain ⟨l, hl, hn, he⟩ := hi (show μ ∈ K from ⟨hμ, hmass⟩)
  exact ⟨l, hl.trans (List.range_sublist.mpr (Nat.le_succ _)), hn, he⟩

/-- A directed open cover simultaneously bounds the number of generators and
gives a strict, positive threshold independent of the invariant law. -/
theorem uniformRank {k : ℕ} (h : IdempotentRecurrence k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ r : ℕ, 0 < r ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ μ : ProbabilityMeasure (ShiftSpace k), ShiftInvariant μ →
        δ ≤ (μ : Measure _).real (mainEvent k) →
        ∃ l : List ℕ, l.Sublist (List.range r) ∧ l ≠ [] ∧
          ε < (μ : Measure _).real (cornerEvent k (l.map FreeGroup.of).prod) := by
  exact uniformRankAt (δ := δ) (b := 0)
    (fun μ hi hm => symbolic_return h μ hi (hδ.trans_le hm))

end Szemeredi
end
end

/-! ## Blocks -/

/-!
# Ordered finite products

The finite unions lemma is proved using the infinite partition theorem for
finite products in the free monoid. Working with words retains the order of
the indices, including when different positions carry equal group elements.
-/

section

open Filter
namespace Szemeredi

variable {G : Type*} [Monoid G]

/-- Products of nonempty sublists, in increasing index order. -/
def FP (l : List G) : Set G := {x | ∃ t : List G, t.Sublist l ∧ t ≠ [] ∧ t.prod = x}

/-- Every list of length r has a nonempty product in D. -/
def IPstar (r : ℕ) (D : Set G) : Prop :=
  ∀ l : List G, l.length = r → ∃ x ∈ FP l, x ∈ D

/-- Ordered blocks, with gaps permitted both between and inside blocks. -/
def Blocks (l h : List G) : Prop :=
  ∃ T : List (List G), T.flatten.Sublist l ∧ (∀ t ∈ T, t ≠ []) ∧ T.map List.prod = h

/-- Finite products including the empty product, with duplicates removed. -/
noncomputable def fullFP (l : List G) : Finset G := by
  classical
  exact (l.sublists.map List.prod).toFinset

theorem mem_fullFP_iff {l : List G} {x : G} :
    x ∈ fullFP l ↔ ∃ t : List G, t.Sublist l ∧ t.prod = x := by
  classical
  simp only [fullFP, List.mem_toFinset, List.mem_map, List.mem_sublists]

@[simp] theorem mem_fullFP {l : List G} {x : G} : x ∈ fullFP l ↔ x = 1 ∨ x ∈ FP l := by
  rw [mem_fullFP_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases h : t = []
    · exact Or.inl (by simp [h])
    · exact Or.inr ⟨t, ht, h, rfl⟩
  · rintro (rfl | ⟨t,ht,_,rfl⟩)
    · exact ⟨[], List.nil_sublist _, rfl⟩
    · exact ⟨t, ht, rfl⟩

theorem card_fullFP (l : List G) : (fullFP l).card ≤ 2 ^ l.length := by
  classical
  simpa only [fullFP, List.length_map, List.length_sublists] using
    (l.sublists.map List.prod).toFinset_card_le

theorem IPstar.mono {r : ℕ} {A B : Set G} (ha : IPstar r A) (h : A ⊆ B) : IPstar r B := by
  intro l hl
  obtain ⟨x, hx, hxA⟩ := ha l hl
  exact ⟨x, hx, h hxA⟩

theorem FP_sublist {l l' : List G} (h : l.Sublist l') : FP l ⊆ FP l' := by
  rintro _ ⟨t,ht,ht',rfl⟩
  exact ⟨t, ht.trans h, ht', rfl⟩

theorem IPstar.increase {r s : ℕ} {A : Set G} (ha : IPstar r A) (hrs : r ≤ s) :
    IPstar s A := by
  intro l hl
  obtain ⟨x,hx,hxA⟩ := ha (l.take r) (by rw [List.length_take, hl, min_eq_left hrs])
  exact ⟨x, FP_sublist (List.take_sublist _ _) hx, hxA⟩

theorem Blocks.sublist {l h h' : List G} (hb : Blocks l h) (hs : h'.Sublist h) : Blocks l h' := by
  obtain ⟨T, hT, hne, rfl⟩ := hb
  obtain ⟨V,hV,rfl⟩ := List.sublist_map_iff.mp hs
  exact ⟨V, hV.flatten.trans hT, fun t ht => hne t (hV.subset ht), rfl⟩

theorem Blocks.subset {l h : List G} (hb : Blocks l h) : FP h ⊆ FP l := by
  obtain ⟨T, hT, hne, rfl⟩ := hb
  rintro _ ⟨t,ht,h',rfl⟩
  obtain ⟨V,hV,rfl⟩ := List.sublist_map_iff.mp ht
  refine ⟨V.flatten, hV.flatten.trans hT, ?_, List.prod_flatten⟩
  cases V with
  | nil => exact (h' rfl).elim
  | cons t V =>
    exact List.flatten_ne_nil_iff.mpr ⟨t, List.mem_cons_self,
      hne t (hV.subset List.mem_cons_self)⟩

private theorem snoc_cases {l : List G} {x g : G} (hx : x ∈ FP (l ++ [g])) :
    x ∈ FP l ∨ ∃ a ∈ fullFP l, a * g = x := by
  obtain ⟨t, ht, hne, rfl⟩ := hx
  have hs : t.reverse.Sublist (g :: l.reverse) := by simpa using ht.reverse
  rcases List.sublist_cons_iff.mp hs with h | ⟨r,hr,hs'⟩
  · exact Or.inl ⟨t, by simpa using h.reverse, hne, rfl⟩
  · have eq : t = r.reverse ++ [g] := by simpa using congrArg List.reverse hr
    refine Or.inr ⟨r.reverse.prod, mem_fullFP_iff.mpr ⟨r.reverse, by simpa using hs'.reverse, rfl⟩, ?_⟩
    simp [eq]

/-- Products from a maximal list avoiding D supply a cover.
No cancellation or inversion is needed. -/
theorem IPstar.cover {q : ℕ} {D : Set G} (h : IPstar q D) (hq : 0 < q) :
    ∃ L : Finset G, L.card ≤ 2 ^ (q - 1) ∧ ∀ g, ∃ a ∈ L, a * g ∈ D := by
  classical
  by_contra hbad
  have avoid (n : ℕ) (hn : n ≤ q) : ∃ l : List G, l.length = n ∧ ∀ x ∈ FP l, x ∉ D := by
    induction n with
    | zero =>
      refine ⟨[], rfl, ?_⟩
      rintro _ ⟨t,ht,hne,rfl⟩
      exact (hne (List.sublist_nil.mp ht)).elim
    | succ n ih =>
      obtain ⟨l,hl,ha⟩ := ih (by omega)
      have hc : (fullFP l).card ≤ 2 ^ (q - 1) :=
        (card_fullFP l).trans (Nat.pow_le_pow_right (by decide) (by omega))
      have hex : ∃ g : G, ∀ a ∈ fullFP l, a * g ∉ D := by
        by_contra! hh
        exact hbad ⟨fullFP l, hc, hh⟩
      obtain ⟨g,hg⟩ := hex
      refine ⟨l ++ [g], by simp [hl], ?_⟩
      intro x hx
      rcases snoc_cases hx with h | ⟨a,ha,rfl⟩
      · exact ha x h
      · exact hg a ha
  obtain ⟨l, hl, ha⟩ := avoid q le_rfl
  obtain ⟨x,hx,hxD⟩ := h l hl
  exact ha x hx hxD

/-- Initial segment of a stream. -/
def firstTerms (a : Stream' G) (n : ℕ) : List G := (List.range n).map a.get

omit [Monoid G] in
@[simp] theorem firstTerms_length (a : Stream' G) (n : ℕ) :
    (firstTerms a n).length = n := by simp [firstTerms]

omit [Monoid G] in
theorem firstTerms_succ (a : Stream' G) (n : ℕ) :
    firstTerms a (n+1) = a.head :: firstTerms a.tail n := by
  simp only [firstTerms, List.range_succ_eq_map, List.map_cons, List.map_map]
  rfl

/-- Change between the stream formulation of Mathlib and the list formulation. -/
theorem hindman_iff {a : Stream' G} {x : G} :
    Hindman.FP a x ↔ ∃ n, x ∈ FP (firstTerms a n) := by
  constructor
  · intro hx
    induction hx with
    | head b =>
      exact ⟨1, [b.head], by rw [firstTerms_succ]; simp, by simp, by simp⟩
    | of_tail b m _ ih =>
      obtain ⟨n,t,ht,hn,hp⟩ := ih
      exact ⟨n+1, t, by rw [firstTerms_succ]; exact ht.cons _, hn, hp⟩
    | cons b m _ ih =>
      obtain ⟨n,t,ht,_,rfl⟩ := ih
      exact ⟨n+1, b.head :: t, by rw [firstTerms_succ]; exact List.cons_sublist_cons.mpr ht, by simp,
        by simp⟩
  · rintro ⟨n,hn⟩
    induction n generalizing a x with
    | zero =>
      obtain ⟨t,ht,hne,rfl⟩ := hn
      exact (hne (List.sublist_nil.mp ht)).elim
    | succ n ih =>
      rw [firstTerms_succ] at hn
      obtain ⟨t,ht,hne,rfl⟩ := hn
      rcases List.sublist_cons_iff.mp ht with h | ⟨r,rfl,hr⟩
      · exact .of_tail _ _ (ih ⟨t,h,hne,rfl⟩)
      · by_cases he : r = []
        · simp only [he, List.prod_cons, List.prod_nil, mul_one]
          exact .head _
        · rw [List.prod_cons]
          exact .cons _ _ (ih ⟨r,hr,he,rfl⟩)

private def letters : Stream' (FreeMonoid ℕ) := fun i => FreeMonoid.of i

private theorem word_of_letters {w : FreeMonoid ℕ} (hw : Hindman.FP letters w) :
    w.toList ≠ [] ∧ ∃ n, w.toList.Sublist (List.range n) := by
  obtain ⟨n,t,ht,hne,rfl⟩ := hindman_iff.mp hw
  change t.Sublist ((List.range n).map FreeMonoid.of) at ht
  obtain ⟨v,hv,rfl⟩ := List.sublist_map_iff.mp ht
  have he : FreeMonoid.toList (v.map FreeMonoid.of).prod = v := by
    clear hv hne hw ht
    induction v with
    | nil => simp
    | cons a v ih =>
      rw [List.map_cons, List.prod_cons, FreeMonoid.toList_mul, ih]
      simp
  rw [he]
  exact ⟨fun h => hne (by rw [h, List.map_nil]), n, hv⟩

/-- Index blocks represented in increasing order. Each nonempty union is
represented by concatenation of a nonempty sublist of the blocks. -/
def OrderedUnions (n k : ℕ) (T : List (List ℕ)) : Prop :=
  T.length = k ∧ T.flatten.Sublist (List.range n) ∧ ∀ t ∈ T, t ≠ []

private theorem infinite_unions {m : ℕ} (c : List ℕ → Fin m) (k : ℕ) (hk : 0 < k) :
    ∃ n T, OrderedUnions n k T ∧ ∃ i, ∀ V : List (List ℕ),
      V.Sublist T → V ≠ [] → c V.flatten = i := by
  let cells (i : Fin m) : Set (FreeMonoid ℕ) :=
    {w | Hindman.FP letters w ∧ c w.toList = i}
  have cover : ∀ w, Hindman.FP letters w → w ∈ ⋃₀ Set.range cells :=
    fun w hw => Set.mem_sUnion.mpr ⟨_, ⟨c w.toList,rfl⟩, hw, rfl⟩
  obtain ⟨_, ⟨i,rfl⟩, b, hb⟩ :=
    Hindman.FP_partition_regular letters _ (Set.finite_range cells) cover
  let R := firstTerms b k
  have Rne : R ≠ [] := fun h => by
    have h' : R.length = k := firstTerms_length b k
    rw [h, List.length_nil] at h'
    omega
  have sub (V : List (FreeMonoid ℕ)) (hV : V.Sublist R) (hne : V ≠ []) :
      Hindman.FP letters V.prod ∧ c V.prod.toList = i :=
    hb V.prod (hindman_iff.mpr ⟨k,V,hV,hne,rfl⟩)
  obtain ⟨_,n,hs⟩ := word_of_letters (sub R (.refl _) Rne).1
  rw [FreeMonoid.toList_prod] at hs
  refine ⟨n, R.map FreeMonoid.toList, ⟨by simp [R],hs,?_⟩, i, ?_⟩
  · intro t ht
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
    have hm := sub [w] (List.singleton_sublist.mpr hw) (by simp)
    simpa using (word_of_letters hm.1).1
  · intro V hV hne
    obtain ⟨W,hW,rfl⟩ := List.sublist_map_iff.mp hV
    rw [← FreeMonoid.toList_prod]
    exact (sub W hW (fun h => hne (by simp [h]))).2

/-- Uniform bound for finite unions. The colouring is allowed to be total
on lists, but the conclusion only tests increasing nonempty subsets of
the indicated initial segment. -/
def UniformUnions (n m k : ℕ) : Prop :=
  ∀ c : List ℕ → Fin m, ∃ T, OrderedUnions n k T ∧
    ∃ i, ∀ V : List (List ℕ), V.Sublist T → V ≠ [] → c V.flatten = i

theorem uniform_unions_exists (m k : ℕ) :
    ∃ n, 0 < n ∧ k ≤ n ∧ UniformUnions n m k := by
  classical
  by_cases hk : k = 0
  · subst k
    refine ⟨1,by decide,le_of_lt (by decide),fun c => ⟨[],?_,c [],?_⟩⟩
    · exact ⟨rfl,List.nil_sublist _,by simp⟩
    · exact fun V hV hne => (hne (List.sublist_nil.mp hV)).elim
  by_contra hn
  have bad (n : ℕ) : ∃ c : List ℕ → Fin m, ¬ (∃ T, OrderedUnions (k+n) k T ∧
      ∃ i, ∀ V : List (List ℕ), V.Sublist T → V ≠ [] → c V.flatten = i) := by
    apply Classical.byContradiction
    intro hc
    apply hn
    exact ⟨k+n,by omega,by omega,fun c => Classical.byContradiction fun h => hc ⟨c,h⟩⟩
  choose c hc using bad
  let p := Ultrafilter.of (atTop : Filter ℕ)
  have pointwise (w : List ℕ) : ∃ i, ∀ᶠ n in p, c n w = i :=
    (Ultrafilter.eventually_exists_iff (f := p) (P := fun i n => c n w = i)).mp
      (Eventually.of_forall fun n => ⟨c n w,rfl⟩)
  choose d hd using pointwise
  obtain ⟨N,T,⟨hT,hsub,hne⟩,i,hi⟩ := infinite_unions d k (by omega)
  have big : ∀ᶠ n in p, N ≤ n :=
    (eventually_ge_atTop N).filter_mono (Ultrafilter.of_le _)
  have agree : ∀ᶠ n in p, ∀ V ∈ (↑T.sublists.toFinset : Set (List (List ℕ))),
      c n V.flatten = d V.flatten :=
    (eventually_all_finite T.sublists.toFinset.finite_toSet).mpr (fun V _ => hd V.flatten)
  obtain ⟨n,hn',ha⟩ := (big.and agree).exists
  refine hc n ⟨T, ⟨hT,hsub.trans (List.range_sublist.mpr (by omega)),hne⟩, i, ?_⟩
  intro V hV hv
  exact (ha V (List.mem_toFinset.mpr (List.mem_sublists.mpr hV))).trans (hi V hV hv)

/-- A choice of uniform finite unions numbers, always positive. -/
noncomputable def U (m k : ℕ) : ℕ := Classical.choose (uniform_unions_exists m k)

theorem U_pos (m k : ℕ) : 0 < U m k := (Classical.choose_spec (uniform_unions_exists m k)).1

theorem le_U (m k : ℕ) : k ≤ U m k := (Classical.choose_spec (uniform_unions_exists m k)).2.1

/-- Finite unions lemma. -/
theorem finite_unions (m k : ℕ) : UniformUnions (U m k) m k :=
  (Classical.choose_spec (uniform_unions_exists m k)).2.2

private theorem map_positions (l : List G) :
    (List.range l.length).map (fun i => l[i]?.getD 1) = l := by
  apply List.ext_getElem (by simp)
  intro i _ h
  simp [List.getElem?_eq_getElem h]

/-- For a colouring of the products, extract ordered blocks whose products
are monochromatic. The list length depends only on the number of colours
and the number of desired blocks. -/
theorem monochromatic_blocks {m k : ℕ} (c : G → Fin m) (l : List G)
    (hl : l.length = U m k) :
    ∃ h : List G, Blocks l h ∧ h.length = k ∧ ∃ i, ∀ x ∈ FP h, c x = i := by
  let f (i : ℕ) := l[i]?.getD 1
  obtain ⟨T,⟨hT,hsub,hne⟩,i,hi⟩ := finite_unions m k (fun t => c (t.map f).prod)
  let V := T.map (List.map f)
  refine ⟨V.map List.prod,⟨V,?_,?_,rfl⟩,by simp [V,hT],i,?_⟩
  · have hs := hsub.map f
    rw [List.map_flatten, ← hl, map_positions l] at hs
    exact hs
  · intro t ht
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
    exact fun hh => hne w hw (List.map_eq_nil_iff.mp hh)
  · rintro _ ⟨t,ht,ht',rfl⟩
    obtain ⟨W,hW,rfl⟩ := List.sublist_map_iff.mp ht
    obtain ⟨Z,hZ,rfl⟩ := List.sublist_map_iff.mp hW
    have hz : Z ≠ [] := fun he => ht' (by simp [he])
    simpa only [List.map_flatten, List.prod_flatten] using hi Z hZ hz

/-- A list of length U(2,max(r,s)) has s ordered blocks with all
nonempty products inside the given IP-star set. -/
theorem IPstar.block {r s : ℕ} {A : Set G} (ha : IPstar r A) (l : List G)
    (hl : l.length = U 2 (max r s)) :
    ∃ h : List G, Blocks l h ∧ h.length = s ∧ FP h ⊆ A := by
  classical
  let c (x : G) : Fin 2 := if x ∈ A then 0 else 1
  obtain ⟨h,hb,hh,i,hi⟩ := monochromatic_blocks c l hl
  obtain ⟨x,hx,hxA⟩ := ha.increase (le_max_left r s) h hh
  have hi0 : i = 0 := by rw [← hi x hx]; simp [c,hxA]
  refine ⟨h.take s,hb.sublist (List.take_sublist _ _),?_,?_⟩
  · rw [List.length_take, hh, min_eq_left (le_max_right _ _)]
  · intro y hy
    have he := (hi y (FP_sublist (List.take_sublist _ _) hy)).trans hi0
    by_contra hy'
    simp [c,hy'] at he

/-- Uniform rank for intersections. The index set may be empty. -/
theorem IPstar.inter {u m : ℕ} {ι : Type*} (F : Finset ι) (hm : F.card ≤ m)
    (A : ι → Set G) (ha : ∀ i ∈ F, IPstar u (A i)) :
    IPstar (U m u) {x | ∀ i ∈ F, x ∈ A i} := by
  classical
  intro l hl
  have hx : (FP l).Nonempty := by
    have hne : l ≠ [] := by
      have hn := U_pos m u
      intro h
      rw [h, List.length_nil] at hl
      omega
    exact ⟨l.prod,l,.refl _,hne,rfl⟩
  by_contra hbad
  have missing (x : G) (h : x ∈ FP l) : ∃ i : ↥F, x ∉ A i := by
    by_contra! h'
    exact hbad ⟨x,h,fun i hi => h' ⟨i,hi⟩⟩
  choose f hf using missing
  let e : ↥F → Fin m := fun i => Fin.castLE hm (F.equivFin i)
  have he : Function.Injective e :=
    (Fin.castLE_injective hm).comp F.equivFin.injective
  let c (x : G) := if h : x ∈ FP l then e (f x h) else e (f hx.choose hx.choose_spec)
  obtain ⟨t,hb,ht,j,hj⟩ := monochromatic_blocks c l hl
  have htne : t ≠ [] := by
    intro h
    rw [h, List.length_nil] at ht
    let i := f hx.choose hx.choose_spec
    obtain ⟨_, ⟨v,hv,hne,_⟩,_⟩ := ha i i.property [] ht
    exact hne (List.sublist_nil.mp hv)
  have htp : t.prod ∈ FP t := ⟨t,.refl _,htne,rfl⟩
  let i := f t.prod (hb.subset htp)
  obtain ⟨y,hy,hyA⟩ := ha i i.property t ht
  have eq : f y (hb.subset hy) = i := by
    apply he
    simpa only [c, dite_eq_left (hb.subset hy), dite_eq_left (hb.subset htp), i] using
      (hj y hy).trans (hj t.prod htp).symm
  exact hf y (hb.subset hy) (by rw [eq]; exact hyA)

end Szemeredi
end

/-! ## Bridge -/

/-! # Pulling an arbitrary joint action back to the free symbolic model -/

section
noncomputable section

open MeasureTheory Set

namespace Szemeredi
universe u v
variable {k : ℕ} {G : Type u} [Group G] {X : Type v} [MeasurableSpace X]

namespace PSystem
variable (P : PSystem k G X)

open Classical in
/-- The binary name of the event using the action pulled back along φ in each coordinate. -/
def binaryName (φ : Gamma →* G) (A : Set X) (x : X) : ShiftSpace k :=
  fun g => if P.T (φ ∘ g) x ∈ A then true else false

theorem measurable_binaryName (φ : Gamma →* G) {A : Set X} (hA : MeasurableSet A) :
    Measurable (P.binaryName φ A) := by
  classical
  unfold binaryName
  exact Measurable.of_eval fun g =>
    Measurable.ite ((P.mp (φ ∘ g)).measurable hA) measurable_const measurable_const

theorem binaryName_shift (φ : Gamma →* G) (A : Set X) (a : Fin k → Gamma) :
    symShift a ∘ P.binaryName φ A = P.binaryName φ A ∘ P.T (φ ∘ a) := by
  funext x b
  have he : φ ∘ (b * a) = (φ ∘ b) * (φ ∘ a) := by
    ext i
    simp
  simp only [Function.comp_apply, symShift, binaryName]
  rw [he, P.mul]

theorem preimage_binaryName_mainEvent (φ : Gamma →* G) (A : Set X) :
    P.binaryName φ A ⁻¹' mainEvent k = A := by
  have he : φ ∘ (1 : Fin k → Gamma) = 1 := by
    ext i
    simp
  ext x
  simp only [mem_preimage, mainEvent, mem_ofPred_eq, binaryName]
  rw [he, P.one]
  simp

theorem preimage_binaryName_cornerEvent (φ : Gamma →* G) (A : Set X) (g : Gamma) :
    P.binaryName φ A ⁻¹' cornerEvent k g = P.corner A (φ g) := by
  have he (j : Fin (k+1)) : φ ∘ prefixMap j g = prefixMap j (φ g) := by
    ext i
    simp only [Function.comp_apply, prefixMap]
    split <;> simp
  ext x
  simp [corner, cornerEvent, binaryName, he]

/-- Both the mass and every return correlation are preserved by the same name law. -/
theorem binaryName_law (φ : Gamma →* G) {A : Set X} (hA : MeasurableSet A) :
    ∃ ν : ProbabilityMeasure (ShiftSpace k), ShiftInvariant ν ∧
      (ν : Measure _).real (mainEvent k) = P.μ.real A ∧
      ∀ g, (ν : Measure _).real (cornerEvent k g) = P.corr A (φ g) := by
  have hb := P.measurable_binaryName φ hA
  refine ⟨P.μ.toProbabilityMeasure.map (P.binaryName φ A), ?_, ?_, ?_⟩
  · intro a
    have hm := (continuous_symShift a).measurable
    refine ⟨hm, ?_⟩
    change (P.μ.map (P.binaryName φ A)).map (symShift a) = P.μ.map (P.binaryName φ A)
    rw [Measure.map_map hm hb, P.binaryName_shift,
      ← Measure.map_map hb (P.mp _).measurable, (P.mp _).map_eq]
  · change (P.μ.map (P.binaryName φ A)).real (mainEvent k) = _
    rw [Measure.real, Measure.map_apply hb (isClopen_mainEvent k).isClosed.measurableSet,
      P.preimage_binaryName_mainEvent]
    rfl
  · intro g
    change (P.μ.map (P.binaryName φ A)).real (cornerEvent k g) = _
    rw [Measure.real, Measure.map_apply hb (isClopen_cornerEvent k g).isClosed.measurableSet,
      P.preimage_binaryName_cornerEvent]
    rfl

end PSystem

private theorem generators_of_list (l : List G) :
    ∃ f : ℕ → G, (List.range l.length).map f = l := by
  induction l with
  | nil => exact ⟨fun _ => 1, rfl⟩
  | cons a l ih =>
    obtain ⟨f, hf⟩ := ih
    let g : ℕ → G := fun n => Nat.casesOn n a f
    refine ⟨g, ?_⟩
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    exact congrArg (a :: ·) hf

/-- Transfer of a fixed strict threshold through the free group. -/
theorem uniformIPAt {k : ℕ} {δ b : ℝ} (h : WordReturn k δ b) :
    ∃ r : ℕ, 0 < r ∧ ∃ ε : ℝ, b < ε ∧
      ∀ (G : Type u) [Group G] (X : Type v) [MeasurableSpace X]
        (P : PSystem k G X) (A : Set X), MeasurableSet A → δ ≤ P.μ.real A →
          IPstar r {g | ε < P.corr A g} := by
  obtain ⟨r, hr, ε, hε, hν⟩ := uniformRankAt h
  refine ⟨r, hr, ε, hε, ?_⟩
  intro G _ X _ P A hA hm l hl
  obtain ⟨f, hf⟩ := generators_of_list l
  rw [hl] at hf
  obtain ⟨ν, hi, he, hc⟩ := P.binaryName_law (FreeGroup.lift f) hA
  obtain ⟨w, hw, hn, hp⟩ := hν ν hi (he.symm ▸ hm)
  have hs := hw.map f
  rw [hf] at hs
  refine ⟨(w.map f).prod, ⟨w.map f, hs, by simpa using hn, rfl⟩, ?_⟩
  rw [hc, map_list_prod, List.map_map] at hp
  have hfg : (FreeGroup.lift f) ∘ FreeGroup.of = f := funext fun _ => FreeGroup.lift_apply_of
  rw [hfg] at hp
  exact hp

/-- Uniformity in k and the positive lower mass bound, over all groups,
joint actions, probability spaces and measurable events. -/
theorem uniformIP {k : ℕ} (h : IdempotentRecurrence k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ r : ℕ, 0 < r ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ (G : Type u) [Group G] (X : Type v) [MeasurableSpace X]
        (P : PSystem k G X) (A : Set X), MeasurableSet A → δ ≤ P.μ.real A →
          IPstar r {g | ε < P.corr A g} := by
  exact uniformIPAt (δ := δ) (b := 0)
    (fun μ hi hm => symbolic_return h μ hi (hδ.trans_le hm))

end Szemeredi
end
end

/-! ## Hull -/

/-! # Hereditary right-translate hulls of subsets of monoids -/

section
noncomputable section
open Set MeasureTheory TopologicalSpace
namespace Szemeredi
variable {S : Type*} [Monoid S]

/-- Every finite positive pattern has a common right translate inside B. -/
def hull (B : Set S) : Set (S → Bool) :=
  {x | ∀ F : Finset S, (∀ a ∈ F, x a = true) → ∃ t, ∀ a ∈ F, a * t ∈ B}

theorem hull_closed (B : Set S) : IsClosed (hull B) := by
  let I := {F : Finset S // ¬ ∃ t, ∀ a ∈ F, a * t ∈ B}
  have h : hull B = ⋂ F : I, (⋂ a ∈ F.val, {x : S → Bool | x a = true})ᶜ := by
    ext x
    simp only [mem_iInter, mem_compl_iff, mem_ofPred_eq]
    constructor
    · exact fun hx F hf => F.property (hx F.val hf)
    · intro hx F hf
      by_contra hbad
      exact hx ⟨F, hbad⟩ hf
  rw [h]
  exact isClosed_iInter fun _ => (isClopen_biInter_finset fun a _ =>
    (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply a)).isOpen.isClosed_compl

instance hullCompact (B : Set S) : CompactSpace (hull B) :=
  isCompact_iff_compactSpace.mp (hull_closed B).isCompact

theorem hull_mono {B D : Set S} (h : B ⊆ D) : hull B ⊆ hull D := by
  intro x hx F hF
  obtain ⟨t,ht⟩ := hx F hF
  exact ⟨t, fun a ha => h (ht a ha)⟩

theorem hereditary {B : Set S} {x y : S → Bool} (hx : x ∈ hull B)
    (h : ∀ a, y a = true → x a = true) : y ∈ hull B :=
  fun F hF => hx F fun a ha => h a (hF a ha)

def emptyPoint (B : Set S) : hull B :=
  ⟨fun _ => false, fun _ hf => ⟨1, fun a ha => by cases hf a ha⟩⟩

/-- Right multiplication on the coordinates induces a left action. -/
def shift (B : Set S) (s : S) (x : hull B) : hull B :=
  ⟨fun t => x.val (t * s), by
    classical
    intro F hf
    obtain ⟨u,hu⟩ := x.property (F.image (· * s)) (by
      intro y hy
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
      exact hf a ha)
    refine ⟨s * u, fun a ha => ?_⟩
    rw [← mul_assoc]
    exact hu _ (Finset.mem_image_of_mem _ ha)⟩

@[simp] theorem shift_one (B : Set S) (x : hull B) : shift B 1 x = x := by
  apply Subtype.ext
  funext t
  exact congrArg x.val (mul_one t)

theorem shift_mul (B : Set S) (s t : S) (x : hull B) :
    shift B (s * t) x = shift B s (shift B t x) := by
  apply Subtype.ext
  funext a
  exact congrArg x.val (mul_assoc a s t).symm

theorem continuous_shift (B : Set S) (s : S) : Continuous (shift B s) :=
  (continuous_pi fun t => (continuous_apply (t * s)).comp
    (continuous_subtype_val (p := fun x => x ∈ hull B))).subtype_mk _

def hit (B : Set S) : Set (hull B) := {x | x.val 1 = true}

theorem hit_clopen (B : Set S) : IsClopen (hit B) :=
  (isClopen_discrete ({true} : Set Bool)).preimage
    ((continuous_apply 1).comp continuous_subtype_val)

def Invariant {B : Set S} (μ : ProbabilityMeasure (hull B)) : Prop :=
  ∀ s, MeasurePreserving (shift B s) (μ : Measure (hull B)) μ

def densityValues (B : Set S) : Set ℝ :=
  {d | ∃ μ : ProbabilityMeasure (hull B), Invariant μ ∧ (μ : Measure (hull B)).real (hit B) = d}

/-- Measure-preserving density. The supremum is attained by an ergodic law. -/
def dmp (B : Set S) : ℝ := sSup (densityValues B)

variable [Countable S]

theorem invariant_nonempty (B : Set S) : ∃ μ : ProbabilityMeasure (hull B), Invariant μ := by
  refine ⟨⟨Measure.dirac (emptyPoint B), inferInstance⟩, fun s =>
    ⟨(continuous_shift B s).measurable, ?_⟩⟩
  change Measure.map _ (Measure.dirac _) = Measure.dirac _
  rw [Measure.map_dirac]
  rfl

theorem values_nonempty (B : Set S) : (densityValues B).Nonempty := by
  obtain ⟨μ,hμ⟩ := invariant_nonempty B
  exact ⟨_,μ,hμ,rfl⟩

omit [Countable S] in
theorem values_bounded (B : Set S) : ∀ d ∈ densityValues B, d ≤ 1 := by
  rintro _ ⟨μ,_,rfl⟩
  exact measureReal_le_one

omit [Countable S] in
theorem le_dmp {B : Set S} (μ : ProbabilityMeasure (hull B)) (h : Invariant μ) :
    (μ : Measure (hull B)).real (hit B) ≤ dmp B :=
  le_csSup ⟨1, fun d hd => values_bounded B d hd⟩ ⟨μ,h,rfl⟩

theorem dmp_le_one (B : Set S) : dmp B ≤ 1 :=
  csSup_le (values_nonempty B) (values_bounded B)

theorem dmp_nonneg (B : Set S) : 0 ≤ dmp B := by
  obtain ⟨μ,h⟩ := invariant_nonempty B
  exact measureReal_nonneg.trans (le_dmp μ h)

theorem marginal {B : Set S} {μ : ProbabilityMeasure (hull B)} (h : Invariant μ) (s : S) :
    (μ : Measure (hull B)).real {x : hull B | x.val s = true} = (μ : Measure (hull B)).real (hit B) := by
  have he : shift B s ⁻¹' hit B = {x : hull B | x.val s = true} := by
    ext x
    change x.val (1 * s) = true ↔ _
    rw [one_mul]
    rfl
  rw [← he]
  exact (h s).measureReal_preimage (hit_clopen B).isClosed.measurableSet.nullMeasurableSet

end Szemeredi
end
end

/-! ## Maximize -/

section
noncomputable section

open Set MeasureTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal

namespace Szemeredi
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

private def restrictedLaw {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X)
    (A : Set X) (h : (μ : Measure X) A ≠ 0) : ProbabilityMeasure X :=
  ⟨ProbabilityTheory.cond (μ : Measure X) A, ProbabilityTheory.cond_isProbabilityMeasure h⟩

private theorem restrictedLaw_preserving {X : Type*} [MeasurableSpace X]
    {μ : ProbabilityMeasure X} {A : Set X} (h : (μ : Measure X) A ≠ 0) (hA : MeasurableSet A)
    {t : X → X} (ht : MeasurePreserving t (μ : Measure X) μ)
    (hinv : t ⁻¹' A =ᵐ[(μ : Measure X)] A) :
    MeasurePreserving t (restrictedLaw μ A h : Measure X) (restrictedLaw μ A h) := by
  have hp := ht.restrict_preimage hA
  rw [Measure.restrict_congr_set hinv] at hp
  exact hp.smul_measure (((μ : Measure X) A)⁻¹)

private theorem restrictedLaw_integral {X : Type*} [MeasurableSpace X]
    {μ : ProbabilityMeasure X} {A : Set X} (h : (μ : Measure X) A ≠ 0) (g : X → ℝ) :
    (μ : Measure X).real A * (∫ x, g x ∂(restrictedLaw μ A h : Measure X)) =
      ∫ x in A, g x ∂(μ : Measure X) := by
  rw [measureReal_def, ← smul_eq_mul, ← integral_smul_measure]
  have heq : (μ : Measure X) A • (restrictedLaw μ A h : Measure X) =
      (μ : Measure X).restrict A := by
    change (μ : Measure X) A • (((μ : Measure X) A)⁻¹ • (μ : Measure X).restrict A) = _
    rw [smul_smul, ENNReal.mul_inv_cancel h (measure_ne_top _ _), one_smul]
  rw [heq]

/-- Existence and ergodicity of a maximizing probability for a clopen event.
Ergodicity is stated for invariant sets modulo null sets. -/
theorem exists_ergodic_maximizer {S X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] (T : S → X → X)
    (hT : ∀ s, Continuous (T s)) (E : Set X) (hE : IsClopen E)
    (hne : ∃ μ : ProbabilityMeasure X, ∀ s, MeasurePreserving (T s) (μ : Measure X) μ) :
    ∃ μ : ProbabilityMeasure X, (∀ s, MeasurePreserving (T s) (μ : Measure X) μ) ∧
      (∀ ν : ProbabilityMeasure X, (∀ s, MeasurePreserving (T s) (ν : Measure X) ν) →
        (ν : Measure X).real E ≤ (μ : Measure X).real E) ∧
      (∀ A : Set X, MeasurableSet A → (∀ s, (T s) ⁻¹' A =ᵐ[(μ : Measure X)] A) →
        (μ : Measure X) A = 0 ∨ (μ : Measure X) Aᶜ = 0) := by
  let K := {μ : ProbabilityMeasure X | ∀ s, MeasurePreserving (T s) (μ : Measure X) μ}
  let f := fun (g : X →ᵇ ℝ) (μ : ProbabilityMeasure X) ↦ ∫ x, g x ∂(μ : Measure X)
  have hc : ∀ g, Continuous (f g) :=
    fun g ↦ ProbabilityMeasure.continuous_integral_boundedContinuousFunction g
  have hsep : ∀ μ ν, (∀ g, f g μ = f g ν) → μ = ν :=
    fun _ _ he ↦ ProbabilityMeasure.toMeasure_injective
      (ext_of_forall_integral_eq_of_IsFiniteMeasure he)
  let i₀ := BoundedContinuousFunction.indicator E hE
  obtain ⟨μ, hμ, hmax, hext⟩ :=
    extreme_maximizer K (invariant_laws_closed T hT).isCompact hne f hc hsep i₀
  refine ⟨μ, hμ, ?_, ?_⟩
  · intro ν hν
    have hm : ∀ ρ, f i₀ ρ = (ρ : Measure X).real E :=
      fun ρ ↦ integral_indicator_one hE.isClosed.measurableSet
    rw [← hm ν, ← hm μ]
    exact hmax ν hν
  intro A hA hi
  by_cases h₁ : (μ : Measure X) A = 0
  · exact Or.inl h₁
  by_cases h₂ : (μ : Measure X) Aᶜ = 0
  · exact Or.inr h₂
  have hr : restrictedLaw μ A h₁ ∈ K :=
    fun s ↦ restrictedLaw_preserving h₁ hA (hμ s) (hi s)
  have hr' : restrictedLaw μ Aᶜ h₂ ∈ K :=
    fun s ↦ restrictedLaw_preserving h₂ hA.compl (hμ s) (Filter.EventuallyEqSet.compl (hi s))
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

end Szemeredi
end
end

/-! ## Correspondence -/

/-! # The monoid correspondence principle with a single ergodic witness -/
section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
namespace Szemeredi
universe v
variable {S : Type*} [Monoid S] [Countable S]

def Compatible {X : Type*} (T : S → X → X) (A : Set X) (B : Set S) : Prop :=
  ∀ (x : X) (F : Finset S), (∀ s ∈ F, T s x ∈ A) → ∃ t, ∀ s ∈ F, s * t ∈ B

theorem bool_meas {X : Type*} [MeasurableSpace X] {A : Set X} (hA : MeasurableSet A) :
    Measurable A.boolIndicator := by
  intro V _
  rcases A.preimage_boolIndicator V with h | h | h | h <;>
    rw [h] <;> first | exact hA | exact hA.compl | exact MeasurableSet.empty | exact MeasurableSet.univ

/-- Transfer a probability system into the hereditary hull by its binary names. -/
theorem name_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : S → X → X)
    (h1 : ∀ x, T 1 x = x) (hm : ∀ s t x, T (s * t) x = T s (T t x))
    (mp : ∀ s, MeasurePreserving (T s) μ μ) {A : Set X}
    (hA : MeasurableSet A) {B : Set S} (hc : Compatible T A B) :
    μ.real A ≤ dmp B := by
  let f : X → hull B := fun x => ⟨fun s => A.boolIndicator (T s x),
    fun F hF => hc x F (fun s hs => (A.mem_iff_boolIndicator _).mpr (hF s hs))⟩
  have hf : Measurable f :=
    (Measurable.of_eval fun s => (bool_meas hA).comp (mp s).measurable).subtype_mk
  let ν : ProbabilityMeasure (hull B) := μ.toProbabilityMeasure.map f
  have hfν : MeasurePreserving f μ (ν : Measure (hull B)) := ⟨hf,rfl⟩
  have hi : Invariant ν := by
    intro s
    apply hfν.of_semiconj (mp s) _ (continuous_shift B s).measurable
    intro x
    apply Subtype.ext
    funext a
    exact congrArg A.boolIndicator (hm a s x).symm
  have he : f ⁻¹' hit B = A := by
    ext x
    change A.boolIndicator (T 1 x) = true ↔ x ∈ A
    rw [h1]
    exact (A.mem_iff_boolIndicator x).symm
  have h := hfν.measureReal_preimage (hit_clopen B).isClosed.measurableSet.nullMeasurableSet
  rw [he] at h
  exact h.le.trans (le_dmp ν hi)

theorem pattern_bound {B : Set S} (μ : ProbabilityMeasure (hull B)) (hμ : Invariant μ)
    {P : Type v} (φ : P → S) (F : Finset P) :
    (μ : Measure (hull B)).real (⋂ p ∈ F, shift B (φ p) ⁻¹' hit B) ≤
      dmp {t | ∀ p ∈ F, φ p * t ∈ B} := by
  classical
  refine name_bound (μ : Measure (hull B)) (shift B) (shift_one B) (shift_mul B) hμ
    (MeasurableSet.biInter F.countable_toSet (fun p _ =>
      (hit_clopen B).isClosed.measurableSet.preimage (hμ (φ p)).measurable)) ?_
  intro x L hL
  let u : P × S → S := fun z => φ z.1 * z.2
  obtain ⟨t,ht⟩ := x.property ((F ×ˢ L).image u) (by
    intro a ha
    obtain ⟨⟨p,l⟩,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hp,hl⟩ := Finset.mem_product.mp hp
    have he := mem_iInter₂.mp (hL l hl) p hp
    change x.val (1 * φ p * l) = true at he
    rw [one_mul] at he
    exact he)
  refine ⟨t,fun l hl p hp => ?_⟩
  rw [← mul_assoc]
  exact ht _ (Finset.mem_image.mpr ⟨(p,l),Finset.mem_product.mpr ⟨hp,hl⟩,rfl⟩)

def JointlyErgodic {B : Set S} (μ : ProbabilityMeasure (hull B)) : Prop :=
  ∀ A : Set (hull B), MeasurableSet A →
    (∀ s, (shift B s) ⁻¹' A =ᵐ[(μ : Measure (hull B))] A) →
    (μ : Measure (hull B)) A = 0 ∨ (μ : Measure (hull B)) Aᶜ = 0

theorem attaining (B : Set S) :
    ∃ μ : ProbabilityMeasure (hull B), Invariant μ ∧
      (μ : Measure (hull B)).real (hit B) = dmp B ∧ JointlyErgodic μ := by
  obtain ⟨μ,hi,hmax,he⟩ := exists_ergodic_maximizer (shift B) (continuous_shift B)
    (hit B) (hit_clopen B) (invariant_nonempty B)
  refine ⟨μ,hi,le_antisymm (le_dmp μ hi) (csSup_le (values_nonempty B) ?_),he⟩
  rintro _ ⟨ν,hν,rfl⟩
  exact hmax ν hν

/-- Theorem 2.4. The system is specified explicitly, before the pattern quantifiers. -/
theorem furstenbergCorrespondence (B : Set S) :
    CompactSpace (hull B) ∧ MetrizableSpace (hull B) ∧ BorelSpace (hull B) ∧
    (∀ s, Continuous (shift B s)) ∧ (∀ x, shift B 1 x = x) ∧
    (∀ a b x, shift B (a * b) x = shift B a (shift B b x)) ∧ IsClopen (hit B) ∧
    ∃ μ : ProbabilityMeasure (hull B), Invariant μ ∧ JointlyErgodic μ ∧
      (μ : Measure (hull B)).real (hit B) = dmp B ∧
      ∀ (P : Type v) [Monoid P] (φ : P →* S) (F : Finset P),
        (μ : Measure (hull B)).real (⋂ p ∈ F, shift B (φ p) ⁻¹' hit B) ≤
          dmp {t | ∀ p ∈ F, φ p * t ∈ B} := by
  obtain ⟨μ,hi,hm,he⟩ := attaining B
  exact ⟨inferInstance, inferInstance, inferInstance, continuous_shift B, shift_one B,
    shift_mul B, hit_clopen B, μ, hi, he, hm, fun _ _ φ F => pattern_bound μ hi φ F⟩

end Szemeredi
end
end

/-! ## MixedDefs -/

/-! # Ordered blocks and the set of common right translates -/

section
noncomputable section
open Set MeasureTheory
namespace Szemeredi

theorem dmp_mono {S : Type*} [Monoid S] [Countable S] {A B : Set S} (h : A ⊆ B) :
    dmp A ≤ dmp B := by
  obtain ⟨μ,hi,hm,_⟩ := attaining A
  rw [← hm]
  apply name_bound (μ : Measure (hull A)) (shift A) (shift_one A) (shift_mul A) hi
    (hit_clopen A).isClosed.measurableSet
  intro x F hF
  apply hull_mono h x.property F
  intro s hs
  have hh := hF s hs
  change x.val (1 * s) = true at hh
  rwa [one_mul] at hh

variable {G : Type*} [Group G]

def common (N : Set G) (F : Finset G) : Set G := {g | ∀ a ∈ F, a * g ∈ N}

theorem common_mono {N D : Set G} (h : N ⊆ D) (F : Finset G) :
    common N F ⊆ common D F := fun _ hg a ha => h (hg a ha)

@[simp] theorem common_one (N : Set G) : common N {1} = N := by
  ext g
  simp [common]

/-- Ordered blocks and a single set of good base points for all their products. -/
def Mixed (s r q : ℕ) (γ : ℝ) (N : Set G) : Prop :=
  ∀ l : List G, l.length = r → ∃ h : List G,
    Blocks l h ∧ h.length = s ∧ (↑(fullFP h) : Set G) ⊆ N ∧
    IPstar q (common N (fullFP h)) ∧ γ ≤ dmp (common N (fullFP h))

def Rich (r : ℕ) (η : ℝ) (R Q : ℕ → ℕ) (γ : ℕ → ℝ) (N : Set G) : Prop :=
  IPstar r N ∧ η ≤ dmp N ∧ ∀ s : ℕ, 0 < s → Mixed s (R s) (Q s) (γ s) N

variable [Countable G] {N D : Set G} {r q s : ℕ}

theorem Mixed.mono {γ : ℝ} (hn : Mixed s r q γ N) (h : N ⊆ D) : Mixed s r q γ D := by
  intro l hl
  obtain ⟨t,hb,ht,hs,hi,hd⟩ := hn l hl
  exact ⟨t,hb,ht,hs.trans h,hi.mono (common_mono h _),hd.trans (dmp_mono (common_mono h _))⟩

theorem Rich.mono {η : ℝ} {R Q : ℕ → ℕ} {γ : ℕ → ℝ}
    (hn : Rich r η R Q γ N) (h : N ⊆ D) : Rich r η R Q γ D :=
  ⟨hn.1.mono h, hn.2.1.trans (dmp_mono h), fun s hs => (hn.2.2 s hs).mono h⟩

end Szemeredi
end
end

/-! ## Orbit -/

section
noncomputable section

open MeasureTheory Set

namespace Szemeredi

variable {G : Type*} [Group G]

/-- The hull of the right translates of a real function, with the product topology. -/
def Orbit (c : G → ℝ) : Set (G → ℝ) := closure (range fun g : G => fun a : G => c (a * g))

def orbitPoint (c : G → ℝ) (g : G) : Orbit c :=
  ⟨fun a => c (a * g), subset_closure (mem_range_self g)⟩

def rot (c : G → ℝ) (a : G) (x : Orbit c) : Orbit c := by
  let r : (G → ℝ) → G → ℝ := fun y t => y (t * a)
  have h : Continuous r := continuous_pi fun t => continuous_apply (t * a)
  have hm : MapsTo r (range fun g : G => fun b : G => c (b * g))
      (range fun g : G => fun b : G => c (b * g)) := by
    rintro _ ⟨g, rfl⟩
    exact ⟨a * g, funext fun t => congrArg c (mul_assoc t a g).symm⟩
  exact ⟨r x.val, hm.closure h x.property⟩

theorem rot_apply (c : G → ℝ) (a : G) (x : Orbit c) (t : G) :
    (rot c a x).val t = x.val (t * a) := rfl

theorem rot_continuous (c : G → ℝ) (a : G) : Continuous (rot c a) :=
  (continuous_pi fun t => (continuous_apply (t * a)).comp
    (continuous_subtype_val (p := fun x => x ∈ Orbit c))).subtype_mk _

theorem rot_mul (c : G → ℝ) (a b : G) (x : Orbit c) :
    rot c (a * b) x = rot c a (rot c b x) := by
  apply Subtype.ext
  funext t
  exact congrArg x.val (mul_assoc t a b).symm

theorem rot_one (c : G → ℝ) (x : Orbit c) : rot c 1 x = x := by
  apply Subtype.ext
  funext t
  exact congrArg x.val (mul_one t)

theorem rot_orbitPoint (c : G → ℝ) (a b : G) :
    rot c a (orbitPoint c b) = orbitPoint c (a * b) := by
  apply Subtype.ext
  funext t
  exact congrArg c (mul_assoc t a b)

theorem orbit_isCompact {c : G → ℝ} (hc : ∀ g, c g ∈ Set.Icc 0 1) :
    IsCompact (Orbit c) := by
  have hs : IsCompact {y : G → ℝ | ∀ t, y t ∈ Set.Icc 0 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  apply hs.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hs.isClosed
  rintro _ ⟨g, rfl⟩
  exact fun t => hc (t * g)

end Szemeredi
end
end

/-! ## Common -/

/-! # Invariant orbit laws force a lower bound on common translates -/
section
noncomputable section
open Set MeasureTheory
namespace Szemeredi
variable {G : Type*} [Group G]

def HasOrbitLaw (c : G → ℝ) : Prop :=
  ∃ μ : ProbabilityMeasure (Orbit c), ∀ a, MeasurePreserving (rot c a) (μ : Measure (Orbit c)) μ

def above (c : G → ℝ) (b : ℝ) : Set G := {g | b < c g}

def window (c : G → ℝ) (F : Finset G) (t : ℝ) : Set (Orbit c) :=
  {y | ∀ f ∈ F, t ≤ y.val f}

theorem closed_window (c : G → ℝ) (F : Finset G) (t : ℝ) : IsClosed (window c F t) := by
  simp only [window, ofPred_forall]
  exact isClosed_biInter fun f _ => isClosed_le continuous_const
    ((continuous_apply f).comp continuous_subtype_val)

theorem cover_window {c : G → ℝ} {F L : Finset G} {t : ℝ}
    (h : ∀ g, ∃ a ∈ L, a * g ∈ common (above c t) F) :
    (⋃ a ∈ L, rot c a ⁻¹' window c F t) = univ := by
  let W := ⋃ a ∈ L, ⋂ f ∈ F, {x : G → ℝ | t ≤ x (f * a)}
  have hw : IsClosed W :=
    isClosed_biUnion_finset fun a _ => isClosed_biInter fun f _ =>
      isClosed_le continuous_const (continuous_apply (f * a))
  have sub : Orbit c ⊆ W := by
    apply closure_minimal _ hw
    rintro _ ⟨g,rfl⟩
    obtain ⟨a,ha,hag⟩ := h g
    refine mem_iUnion₂.mpr ⟨a,ha,mem_iInter₂.mpr ?_⟩
    intro f hf
    change t ≤ c (f * a * g)
    rw [mul_assoc]
    exact le_of_lt (hag f hf)
  apply eq_univ_of_forall
  intro x
  obtain ⟨a,ha,he⟩ := mem_iUnion₂.mp (sub x.property)
  exact mem_iUnion₂.mpr ⟨a,ha,fun f hf => mem_iInter₂.mp he f hf⟩

theorem window_compatible (c : G → ℝ) (F : Finset G) {b t : ℝ} (hbt : b < t) :
    Compatible (rot c) (window c F t) (common (above c b) F) := by
  intro x H hH
  let W := ⋂ f ∈ F, ⋂ h ∈ H, {y : G → ℝ | b < y (f * h)}
  have ho : IsOpen W := isOpen_biInter_finset fun f _ => isOpen_biInter_finset fun h _ =>
    isOpen_lt continuous_const (continuous_apply (f * h))
  have hx : x.val ∈ W := mem_iInter₂.mpr fun f hf =>
    mem_iInter₂.mpr fun h hh => hbt.trans_le (hH h hh f hf)
  obtain ⟨_,hy,g,rfl⟩ := mem_closure_iff.mp x.property W ho hx
  refine ⟨g, fun h hh f hf => ?_⟩
  change b < c (f * (h * g))
  rw [← mul_assoc]
  exact mem_iInter₂.mp (mem_iInter₂.mp hy f hf) h hh

def lower (q : ℕ) : ℝ := 1 / (2 : ℝ) ^ (q - 1)

theorem lower_pos (q : ℕ) : 0 < lower q := by
  unfold lower
  positivity

theorem density_common [Countable G] {c : G → ℝ} (hc : HasOrbitLaw c)
    (F : Finset G) {q : ℕ} (hq : 0 < q) {b t : ℝ} (hbt : b < t)
    (h : IPstar q (common (above c t) F)) :
    lower q ≤ dmp (common (above c b) F) := by
  obtain ⟨μ,hi⟩ := hc
  obtain ⟨L,hL,hc⟩ := h.cover hq
  have hm := (closed_window c F t).measurableSet
  refine le_trans ?_ (name_bound (μ : Measure (Orbit c)) (rot c) (rot_one c)
    (rot_mul c) hi hm (window_compatible c F hbt))
  let ν : Measure (Orbit c) := μ
  have hi' (a : G) : ν.real (rot c a ⁻¹' window c F t) = ν.real (window c F t) :=
    (hi a).measureReal_preimage hm.nullMeasurableSet
  unfold lower
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ (q - 1))).mpr
  have hu := measureReal_biUnion_finset_le (μ := ν) L (fun a => rot c a ⁻¹' window c F t)
  rw [cover_window hc, probReal_univ] at hu
  simp only [hi', Finset.sum_const, nsmul_eq_mul] at hu
  rw [mul_comm]
  exact hu.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hL) measureReal_nonneg)

end Szemeredi
end
end

/-! ## Mixed -/

/-! # Mixed recurrence from two uniform finite ranks and the orbit law

The explicit hypotheses in this file separate the idempotent and invariant-law
inputs from the quantitative finite-products argument.
-/

section
noncomputable section
open MeasureTheory Set
namespace Szemeredi
universe u v

variable {G : Type u} [Group G] {X : Type v} [MeasurableSpace X] {k : ℕ}

theorem prefix_mul (a b : G) (j : Fin (k + 1)) :
    prefixMap j (a * b) = prefixMap j a * prefixMap j b := by
  funext i
  simp only [prefixMap, Pi.mul_apply]
  split <;> simp

theorem PSystem.corner_shift (P : PSystem k G X) (A : Set X) (a g : G) :
    P.corner (P.corner A a) g ⊆ P.corner A (a * g) := by
  intro x hx j
  rw [prefix_mul, P.mul]
  exact hx j j

theorem PSystem.corr_shift (P : PSystem k G X) (A : Set X) (a g : G) :
    P.corr (P.corner A a) g ≤ P.corr A (a * g) :=
  measureReal_mono (P.corner_shift A a g)

omit [Group G] in
theorem above_anti (c : G → ℝ) {a b : ℝ} (hab : a ≤ b) : above c b ⊆ above c a :=
  fun _ hg => hab.trans_lt hg

/-- The second rank is used separately for the events indexed by F. -/
theorem rank_common (P : PSystem k G X) {A : Set X} (ha : MeasurableSet A)
    {α t : ℝ} {u m : ℕ} (hu : ∀ B : Set X, MeasurableSet B → α ≤ P.μ.real B →
      IPstar u (above (P.corr B) t)) (F : Finset G) (hm : F.card ≤ m)
    (hf : (↑F : Set G) ⊆ above (P.corr A) α) :
    IPstar (U m u) (common (above (P.corr A) t) F) := by
  refine IPstar.inter F hm (fun a => {g | t < P.corr A (a*g)}) ?_
  intro a haF
  have hma : α ≤ P.μ.real (P.corner A a) := le_of_lt (hf haF)
  exact (hu _ (P.measurableSet_corner ha a) hma).mono
    fun g hg => lt_of_lt_of_le hg (P.corr_shift A a g)

/-- The threshold b is fixed before the order s is chosen. -/
theorem rich_of_ranks [Countable G] (P : PSystem k G X) {A : Set X}
    (ha : MeasurableSet A) (law : HasOrbitLaw (P.corr A))
    {α t b : ℝ} (hb : b < t) (ht : t < α) (hm : α < P.μ.real A)
    {r u : ℕ} (hr : 0 < r) (h₁ : IPstar r (above (P.corr A) α))
    (h₂ : ∀ B : Set X, MeasurableSet B → α ≤ P.μ.real B → IPstar u (above (P.corr B) t)) :
    Rich r (lower r) (fun s => U 2 (max r s)) (fun s => U (2^s) u)
      (fun s => lower (U (2^s) u)) (above (P.corr A) b) := by
  have hsub := above_anti (P.corr A) (hb.trans ht).le
  refine ⟨h₁.mono hsub, ?_, ?_⟩
  · have hd := density_common law {1} hr (hb.trans ht) (by rw [common_one]; exact h₁)
    rwa [common_one] at hd
  intro s _ l hl
  obtain ⟨h,hbl,hlen,hh⟩ := h₁.block (s := s) l hl
  have hf : (↑(fullFP h) : Set G) ⊆ above (P.corr A) α := by
    intro a he
    rcases mem_fullFP.mp he with rfl | he
    · change α < P.corr A 1
      rwa [P.corr_one]
    · exact hh he
  have hi := rank_common P ha h₂ (fullFP h)
    (show (fullFP h).card ≤ 2^s by simpa only [hlen] using card_fullFP h) hf
  exact ⟨h,hbl,hlen,hf.trans hsub,hi.mono (common_mono (above_anti _ hb.le) _),
    density_common law (fullFP h) (U_pos _ _) hb hi⟩

/-- Full uniform quantifiers, including the common threshold for all orders. -/
def UniformMixed (k : ℕ) (δ : ℝ) : Prop :=
  ∃ (r : ℕ) (ε η : ℝ) (R Q : ℕ → ℕ) (γ : ℕ → ℝ),
    0 < r ∧ 0 < ε ∧ 0 < η ∧ (∀ s, s ≤ R s ∧ 0 < Q s ∧ 0 < γ s) ∧
    ∀ (G : Type u) [Group G] [Countable G] (X : Type v) [MeasurableSpace X]
      (P : PSystem k G X) (A : Set X), MeasurableSet A → δ ≤ P.μ.real A →
      Rich r η R Q γ (above (P.corr A) ε)

def CorrelationLaws (k : ℕ) : Prop :=
  ∀ (G : Type u) [Group G] [Countable G] (X : Type v) [MeasurableSpace X]
    (P : PSystem k G X) (A : Set X), MeasurableSet A → HasOrbitLaw (P.corr A)

/-- It suffices to know recurrence along the one list of free generators. -/
theorem mixed_reduction_words (h : ∀ δ : ℝ, 0 < δ → WordReturn k δ 0) (hl : CorrelationLaws.{u,v} k)
    (δ : ℝ) (hδ : 0 < δ) : UniformMixed.{u,v} k δ := by
  obtain ⟨r,hr,a,ha,h₁⟩ := uniformIPAt.{u,v} (h δ hδ)
  obtain ⟨α,hα,hα'⟩ := exists_between (lt_min ha hδ)
  obtain ⟨u,_,t',ht',h₂⟩ := uniformIPAt.{u,v} (h α hα)
  obtain ⟨t,ht,ht₁⟩ := exists_between (lt_min ht' hα)
  obtain ⟨b,hb,hbt⟩ := exists_between ht
  refine ⟨r,b,lower r,fun s => U 2 (max r s),fun s => U (2^s) u,
    fun s => lower (U (2^s) u),hr,hb,lower_pos _,fun s =>
      ⟨(le_max_right r s).trans (le_U _ _),U_pos _ _,lower_pos _⟩,?_⟩
  intro G _ _ X _ P A hA hm
  apply rich_of_ranks P hA (hl G X P A hA) hbt (lt_min_iff.mp ht₁).2
    ((lt_min_iff.mp hα').2.trans_le hm) hr
  · exact (h₁ G X P A hA hm).mono (above_anti _ (lt_min_iff.mp hα').1.le)
  · intro B hB hmass
    exact (h₂ G X P B hB hmass).mono (above_anti _ (lt_min_iff.mp ht₁).1.le)

/-- Theorem 3.3 reduced to recurrence on the free symbolic system
and existence of invariant orbit laws. -/
theorem mixed_reduction (hi : IdempotentRecurrence k) (hl : CorrelationLaws.{u,v} k)
    (δ : ℝ) (hδ : 0 < δ) : UniformMixed.{u,v} k δ := by
  exact mixed_reduction_words (fun _ hd μ hi' hm => symbolic_return hi μ hi' (hd.trans_le hm))
    hl δ hδ

end Szemeredi
end
end

/-! ## WalkMean -/

section
noncomputable section
open MeasureTheory Set
open scoped BoundedContinuousFunction

namespace Szemeredi.Walk
variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- Translations of observables on the discrete group. -/
def left (a : G) : (G →ᵇ ℝ) →ₗ[ℝ] (G →ᵇ ℝ) where
  toFun f := f.compContinuous ⟨fun x => a * x, continuous_of_discreteTopology⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem left_apply (a : G) (f : G →ᵇ ℝ) (x : G) : left a f x = f (a * x) := rfl

private def cob (F : Finset G) : (G →ᵇ ℝ) →ₗ[ℝ] (G →ᵇ ℝ) :=
  (F.card : ℝ) • LinearMap.id - ∑ h ∈ F, left h

private lemma cob_apply (F : Finset G) (f : G →ᵇ ℝ) (x : G) :
    cob F f x = F.card * f x - ∑ h ∈ F, f (h * x) := by
  simp [cob, LinearMap.sum_apply, left_apply]

private def cone (F : Finset G) : PointedCone ℝ (G →ᵇ ℝ) where
  carrier := {v | ∃ f, ∀ x, cob F f x ≤ v x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro u v ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨f + g, fun x => ?_⟩
    rw [map_add]
    exact add_le_add (hf x) (hg x)
  smul_mem' := by
    rintro ⟨r, hr⟩ u ⟨f, hf⟩
    refine ⟨r • f, fun x => ?_⟩
    rw [map_smul]
    exact mul_le_mul_of_nonneg_left (hf x) hr

private def constantSub (G : Type*) [Group G] [TopologicalSpace G] :
    Submodule ℝ (G →ᵇ ℝ) where
  carrier := {f | ∀ x, f x = f 1}
  zero_mem' := fun _ => rfl
  add_mem' := by
    intro x y hx hy g
    exact congrArg₂ (· + ·) (hx g) (hy g)
  smul_mem' := by
    intro c x hx g
    exact congrArg (fun t : ℝ => c * t) (hx g)

structure Stationary (F : Finset G) where
  M : (G →ᵇ ℝ) →ₗ[ℝ] ℝ
  normed : M 1 = 1
  mono : ∀ f g, (∀ x, f x ≤ g x) → M f ≤ M g
  step : ∀ f, ∑ h ∈ F, M (left h f) = F.card * M f

/-- The constants carry a positive linear functional even after adjoining
the coboundaries of the finite random walk to the positive cone. -/
theorem stationary_exists (F : Finset G) (hF : F.Nonempty) : Nonempty (Stationary F) := by
  let e := (BoundedContinuousFunction.evalCLM ℝ (1 : G) (β := ℝ)).toLinearMap.toPMap
    (constantSub G)
  have hn : (0 : ℝ) < F.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hF)
  have hpos : ∀ v : e.domain, (v : G →ᵇ ℝ) ∈ cone F → 0 ≤ e v := by
    rintro v ⟨f, hf⟩
    have hv : ∀ x, v.val x = v.val 1 := v.property
    change 0 ≤ v.val 1
    let b := sSup (range f)
    have hbd : BddAbove (range f) := by
      refine ⟨‖f‖, ?_⟩
      rintro _ ⟨x, rfl⟩
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
    have hb : b ≤ b + v.val 1 / F.card := by
      apply csSup_le (range_nonempty _)
      rintro _ ⟨x, rfl⟩
      have hsum := Finset.sum_le_card_nsmul F (fun h => f (h * x)) b
        (fun h _ => le_csSup hbd (mem_range_self (h * x)))
      rw [nsmul_eq_mul] at hsum
      have h₁ := hf x
      rw [cob_apply, hv] at h₁
      rw [← sub_le_iff_le_add', le_div_iff₀ hn]
      linarith
    have hn' : 0 ≤ v.val 1 / F.card := by linarith only [hb]
    have h₀ := (le_div_iff₀ hn).mp hn'
    simpa only [zero_mul] using h₀
  have hd : ∀ y : G →ᵇ ℝ, ∃ v : e.domain, (v : G →ᵇ ℝ) + y ∈ cone F := by
    intro y
    refine ⟨⟨BoundedContinuousFunction.const G ‖y‖, fun _ => rfl⟩, 0, fun x => ?_⟩
    rw [map_zero]
    change 0 ≤ ‖y‖ + y x
    have h : |y x| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using y.norm_coe_le_norm x
    linarith [(abs_le.mp h).1]
  obtain ⟨M, he, hM⟩ := riesz_extension (cone F) e hpos hd
  refine ⟨M, he ⟨1, fun _ => rfl⟩, ?_, ?_⟩
  · intro f g h
    have hmem : g - f ∈ cone F := by
      refine ⟨0, fun x => ?_⟩
      rw [map_zero]
      exact sub_nonneg.mpr (h x)
    exact sub_nonneg.mp ((map_sub M g f) ▸ hM _ hmem)
  · intro f
    have h₀ : M (cob F f) = 0 := by
      have h₁ := hM (cob F f) ⟨f, fun x => le_rfl⟩
      have h₂ := hM (cob F (-f)) ⟨-f, fun x => le_rfl⟩
      rw [map_neg, map_neg] at h₂
      exact le_antisymm (neg_nonneg.mp h₂) h₁
    simp only [cob, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.sum_apply, map_sub, map_smul, smul_eq_mul, map_sum] at h₀
    exact (sub_eq_zero.mp h₀).symm

end Szemeredi.Walk
end
end

/-! ## Energy -/

section
noncomputable section
open Set

namespace Szemeredi.Walk

variable {G : Type*} [Group G]

/-- Twice a linear statistic minus a Gram quadratic form. -/
def energy (v : G → ℝ) (K : G → G → ℝ) {n : ℕ} (a : Fin n → G) (t : Fin n → ℝ) :=
  2 * ∑ i, t i * v (a i) - ∑ i, ∑ j, t i * t j * K (a i) (a j)

private lemma energy_shift {v : G → ℝ} {K : G → G → ℝ} {F : Finset G}
    (hv : ∀ g, ∑ h ∈ F, v (g*h) = F.card * v g)
    (hK : ∀ a b, ∀ h ∈ F, K (a*h) (b*h) = K a b)
    {n : ℕ} (a : Fin n → G) (t : Fin n → ℝ) :
    ∑ h ∈ F, energy v K (fun i => a i * h) t = F.card * energy v K a t := by
  unfold energy
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hv]
  have hz : ∑ h ∈ F, (∑ i, ∑ j, t i * t j * K (a i * h) (a j * h)) =
      F.card * (∑ i, ∑ j, t i * t j * K (a i) (a j)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun h hh => by simp only [hK _ _ h hh]
  rw [hz, mul_sub, mul_left_comm (F.card : ℝ)]
  simp only [Finset.mul_sum, mul_left_comm (t _) (F.card : ℝ)]

omit [Group G] in
private lemma energy_cons {v : G → ℝ} {K : G → G → ℝ}
    {n : ℕ} (a : Fin n → G) (t : Fin n → ℝ) (g : G) (b : ℝ) :
    energy v K (Fin.cons g a) (Fin.cons b t) =
      energy v K a t + 2 * b * v g - b*b * K g g -
      (∑ j, b * t j * K g (a j)) - ∑ i, t i * b * K (a i) g := by
  simp only [energy, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib]
  ring

/-- A stationary coefficient dominated by a right-invariant Gram form is invariant.
The variational proof uses only finite sums and needs no completion of the Gram space. -/
theorem stationary_coefficient {v : G → ℝ} {K : G → G → ℝ} {F : Finset G}
    (hv : ∀ g, ∑ h ∈ F, v (g*h) = F.card * v g)
    (hK : ∀ a b, ∀ h ∈ F, K (a*h) (b*h) = K a b)
    (hdiag : ∀ a, K a a ≤ 1)
    (hbound : ∀ {n : ℕ} (a : Fin n → G) (t : Fin n → ℝ), energy v K a t ≤ 1)
    (g : G) (h : G) (hh : h ∈ F) : v (g * h) = v g := by
  let A := {s : ℝ | ∃ n : ℕ, ∃ a : Fin n → G, ∃ t : Fin n → ℝ, energy v K a t = s}
  have hn : A.Nonempty := ⟨_, 0, Fin.elim0, Fin.elim0, rfl⟩
  have hb : BddAbove A := by
    refine ⟨1, ?_⟩
    rintro _ ⟨_, a, t, rfl⟩
    exact hbound a t
  let B := sSup A
  have hmax : ∀ {n : ℕ} (a : Fin n → G) (t : Fin n → ℝ), energy v K a t ≤ B :=
    fun {n} a t => le_csSup hb ⟨n, a, t, rfl⟩
  let b := (v (g*h) - v g) / 2
  have hm : B ≤ B - 2 * b^2 / (F.card + 1) := by
    refine csSup_le hn ?_
    rintro _ ⟨n, a, t, rfl⟩
    let a' := fun i => a i * h
    have hs : B - energy v K a' t ≤ F.card * (B - energy v K a t) := by
      have h₁ := Finset.single_le_sum (s := F) (f := fun w => B - energy v K (fun i => a i * w) t)
        (fun w _ => sub_nonneg.mpr (hmax _ _)) hh
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, energy_shift hv hK, ← mul_sub] at h₁
      exact h₁
    have h₁ := hmax (Fin.cons g a) (Fin.cons (-b) t)
    have h₂ := hmax (Fin.cons (g*h) a') (Fin.cons b t)
    rw [energy_cons] at h₁ h₂
    have ha₁ : ∀ j, K (g*h) (a' j) = K g (a j) := fun j => hK g (a j) h hh
    have ha₂ : ∀ i, K (a' i) (g*h) = K (a i) g := fun i => hK (a i) g h hh
    simp only [ha₁, ha₂, hK g g h hh] at h₂
    simp only [mul_neg, neg_mul, neg_neg, Finset.sum_neg_distrib] at h₁
    have he : 2 * b^2 ≤ (B - energy v K a t) + (B - energy v K a' t) := by
      have hd := mul_le_mul_of_nonneg_left (hdiag g) (sq_nonneg b)
      have heq : v (g*h) = v g + 2 * b := by unfold b; ring
      rw [heq] at h₂
      linarith only [h₁, h₂, hd]
    rw [le_sub_comm, div_le_iff₀ (by positivity : 0 < (F.card : ℝ) + 1)]
    linarith only [he, hs]
  have he : 2 * b^2 / (F.card + 1) ≤ 0 := by linarith
  by_contra hne
  have hb' : b ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) (by norm_num)
  exact (not_lt.mpr he) (by positivity)

end Szemeredi.Walk
end
end

/-! ## WalkBound -/

section
noncomputable section
open MeasureTheory Set
open scoped BoundedContinuousFunction

namespace Szemeredi.Walk

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

def event (μ : Measure X) [IsProbabilityMeasure μ] (E : G → Set X) : G →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfDiscrete (fun g => μ.real (E g)) 1 (by
    intro a b
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [measureReal_nonneg (μ := μ) (s := E a),
      measureReal_nonneg (μ := μ) (s := E b), measureReal_le_one (μ := μ) (s := E a),
      measureReal_le_one (μ := μ) (s := E b)])

omit [Group G] in
theorem event_apply (E : G → Set X) (g : G) : event μ E g = μ.real (E g) := rfl

omit [MeasurableSpace X] in
private lemma ind_mul (A B : Set X) (x : X) :
    (A ∩ B).indicator (1 : X → ℝ) x = A.indicator 1 x * B.indicator 1 x := by
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha, hb]

private lemma energy_indicator {n : ℕ} (E : Fin n → Set X) (hE : ∀ i, MeasurableSet (E i))
    {A : Set X} (hA : MeasurableSet A) (t : Fin n → ℝ) :
    2 * ∑ i, t i * μ.real (A ∩ E i) -
      ∑ i, ∑ j, t i * t j * μ.real (E i ∩ E j) ≤ 1 := by
  let f (i : Fin n) := fun x => t i * (A ∩ E i).indicator (1 : X → ℝ) x
  let g (i j : Fin n) := fun x => t i * t j * (E i ∩ E j).indicator (1 : X → ℝ) x
  have hf : ∀ i, Integrable (f i) μ := fun i =>
    ((integrable_const (1 : ℝ)).indicator (hA.inter (hE i))).const_mul _
  have hg : ∀ i j, Integrable (g i j) μ := fun i j =>
    ((integrable_const (1 : ℝ)).indicator ((hE i).inter (hE j))).const_mul _
  have hs : ∀ i, Integrable (fun x => ∑ j, g i j x) μ :=
    fun i => integrable_finsetSum _ (fun j _ => hg i j)
  have hfi := integrable_finsetSum Finset.univ (fun i _ => hf i)
  have hgi := integrable_finsetSum Finset.univ (fun i _ => hs i)
  have h : ∀ x, 2 * ∑ i, f i x - ∑ i, ∑ j, g i j x ≤ 1 := by
    intro x
    let u : Fin n → ℝ := fun i => t i * (E i).indicator 1 x
    have eg : ∀ i j, g i j x = u i * u j := by
      intro i j
      unfold g u
      rw [ind_mul]
      ring
    have ef : ∀ i, f i x = A.indicator 1 x * u i := by
      intro i
      unfold f u
      rw [ind_mul]
      ring
    simp_rw [eg, ef, ← Finset.mul_sum, ← Finset.sum_mul]
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx, Pi.one_apply, one_mul]
      nlinarith [sq_nonneg ((∑ i, u i) - 1)]
    · simp only [indicator_of_notMem hx, zero_mul, mul_zero]
      nlinarith [sq_nonneg (∑ i, u i)]
  have hi := integral_mono ((hfi.const_mul 2).sub hgi) (integrable_const (1 : ℝ)) h
  rw [integral_sub' (hfi.const_mul 2) hgi, integral_const_mul,
    integral_finsetSum _ (fun i _ => hf i), integral_finsetSum _ (fun i _ => hs i)] at hi
  simp_rw [show ∀ i, (∫ x, ∑ j, g i j x ∂μ) = ∑ j, ∫ x, g i j x ∂μ from
    fun i => integral_finsetSum _ (fun j _ => hg i j)] at hi
  simpa only [f, g, integral_const_mul,
    show ∀ i, (∫ x, (A ∩ E i).indicator 1 x ∂μ) = μ.real (A ∩ E i) from
      fun i => integral_indicator_one (hA.inter (hE i)),
    show ∀ i j, (∫ x, (E i ∩ E j).indicator 1 x ∂μ) = μ.real (E i ∩ E j) from
      fun i j => integral_indicator_one ((hE i).inter (hE j)),
    integral_const, probReal_univ, one_smul] using hi

/-- The estimate obtained by integrating a nonnegative square, first against the
system probability and then against the stationary mean. -/
theorem stationary_event {F : Finset G} (m : Stationary F)
    {A : Set X} (hA : MeasurableSet A) (B : G → Set X) (hB : ∀ g, MeasurableSet (B g))
    (hK : ∀ a b, ∀ h ∈ F,
      m.M (left h (event μ (fun g => B (a * g) ∩ B (b * g)))) =
        m.M (event μ (fun g => B (a * g) ∩ B (b * g))))
    (h : G) (hh : h ∈ F) :
    m.M (left h (event μ (fun g => A ∩ B g))) = m.M (event μ (fun g => A ∩ B g)) := by
  let c := event μ (fun g => A ∩ B g)
  let v (a : G) := m.M (left a c)
  let k (a b : G) := event μ (fun g => B (a * g) ∩ B (b * g))
  let K (a b : G) := m.M (k a b)
  have hv : ∀ g, ∑ w ∈ F, v (g*w) = F.card * v g := by
    intro g
    refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) (m.step (left g c))
    exact congrArg m.M (by ext a; simp only [left_apply, mul_assoc])
  have hi : ∀ a b, ∀ w ∈ F, K (a*w) (b*w) = K a b := by
    intro a b w hw
    refine Eq.trans ?_ (hK a b w hw)
    exact congrArg m.M (by ext g; simp only [k, left_apply, event_apply, mul_assoc])
  have hd : ∀ a, K a a ≤ 1 := by
    intro a
    exact (m.mono (k a a) 1 (fun _ => measureReal_le_one)).trans m.normed.le
  have hb : ∀ {n : ℕ} (a : Fin n → G) (t : Fin n → ℝ), energy v K a t ≤ 1 := by
    intro n a t
    let W := (2 : ℝ) • (∑ i, t i • left (a i) c) -
      ∑ i, ∑ j, (t i * t j) • k (a i) (a j)
    have hW : ∀ g, W g ≤ (1 : G →ᵇ ℝ) g := by
      intro g
      simp only [W, sub_apply, smul_apply, sum_apply, smul_eq_mul, left_apply, c, k, event_apply]
      exact energy_indicator (fun i => B (a i * g)) (fun i => hB _) hA t
    have he : m.M W ≤ 1 := (m.mono W 1 hW).trans m.normed.le
    simpa only [W, energy, v, K, map_sub, map_sum, map_smul, smul_eq_mul] using he
  have hc : left 1 c = c := by ext g; simp only [left_apply, one_mul]
  have hr := stationary_coefficient hv hi hd hb 1 h hh
  simp only [v, one_mul, hc] at hr
  exact hr

end Szemeredi.Walk
end
end

/-! ## WalkCorrelation -/

section
noncomputable section
open MeasureTheory Set
open scoped BoundedContinuousFunction

namespace Szemeredi.Walk

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {X : Type*} [MeasurableSpace X] {k : ℕ}

def cells (P : PSystem k G X) (A : Fin (k+1) → Set X) (g : G) : Set X :=
  {x | ∀ j : Fin (k+1), P.T (prefixMap j g) x ∈ A j}

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem cells_meas (P : PSystem k G X) {A : Fin (k+1) → Set X}
    (hA : ∀ j, MeasurableSet (A j)) (g : G) : MeasurableSet (cells P A g) := by
  rw [cells, ofPred_forall]
  exact MeasurableSet.iInter fun j => (P.mp _).measurable (hA j)

private def eraseFirst (P : PSystem (k+1) G X) : PSystem k G X where
  μ := P.μ
  prob := P.prob
  T b := P.T (Fin.cons 1 b)
  one x := by
    have e : Fin.cons (α := fun _ : Fin (k+1) => G) 1 (1 : Fin k → G) = 1 := by
      funext i; cases i using Fin.cases <;> simp
    rw [e, P.one]
  mul a b x := by
    have e : Fin.cons (α := fun _ : Fin (k+1) => G) 1 (a * b) =
        Fin.cons 1 a * Fin.cons 1 b := by
      funext i; cases i using Fin.cases <;> simp
    rw [e, P.mul]
  mp b := P.mp _

omit [TopologicalSpace G] [DiscreteTopology G] in
private theorem prefix_split (j : Fin (k + 1)) (a g : G) :
    prefixMap j.succ (a*g) = prefixMap j.succ a *
      Fin.cons (α := fun _ : Fin (k+1) => G) 1 (prefixMap j g) *
      Fin.cons g (1 : Fin k → G) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [prefixMap]
  | succ i => by_cases e : i.val < j.val <;> simp [prefixMap, e]

private def moving (P : PSystem (k+1) G X) (A : Fin (k+2) → Set X) (g : G) : Set X :=
  {x | ∀ j : Fin (k+1), P.T (prefixMap j.succ g) x ∈ A j.succ}

private def pairCell (P : PSystem (k+1) G X) (A : Fin (k+2) → Set X)
    (a b : G) (j : Fin (k+1)) : Set X :=
  (P.T (prefixMap j.succ a) ⁻¹' A j.succ) ∩ (P.T (prefixMap j.succ b) ⁻¹' A j.succ)

omit [TopologicalSpace G] [DiscreteTopology G] in
private theorem pair_meas (P : PSystem (k+1) G X) {A : Fin (k+2) → Set X}
    (hA : ∀ j, MeasurableSet (A j)) (a b : G) (j : Fin (k+1)) :
    MeasurableSet (pairCell P A a b j) :=
  ((P.mp _).measurable (hA _)).inter ((P.mp _).measurable (hA _))

private lemma lower_kernel (P : PSystem (k+1) G X) {A : Fin (k+2) → Set X}
    (hA : ∀ j, MeasurableSet (A j)) (a b : G) :
    event P.μ (fun g => moving P A (a*g) ∩ moving P A (b*g)) =
      event (eraseFirst P).μ (cells (eraseFirst P) (pairCell P A a b)) := by
  ext g
  let t : Fin (k+1) → G := Fin.cons g 1
  have he : moving P A (a*g) ∩ moving P A (b*g) =
      P.T t ⁻¹' cells (eraseFirst P) (pairCell P A a b) g := by
    ext x
    simp only [moving, mem_inter_iff, mem_ofPred_eq, mem_preimage, cells, eraseFirst,
      pairCell, prefix_split, P.mul, forall_and, t]
  rw [event_apply, event_apply, he]
  exact (P.mp t).measureReal_preimage
    (cells_meas _ (pair_meas P hA a b) g).nullMeasurableSet

/-- Random-walk stationarity implies invariance on multiple correlations of indicators. -/
theorem stationary_correlation {F : Finset G} (m : Stationary F) (P : PSystem k G X)
    (A : Fin (k+1) → Set X) (hA : ∀ j, MeasurableSet (A j)) (h : G) (hh : h ∈ F) :
    m.M (left h (event P.μ (cells P A))) = m.M (event P.μ (cells P A)) := by
  induction k generalizing h with
  | zero =>
    apply congrArg m.M
    ext g
    rw [left_apply, event_apply, event_apply]
    have e : cells P A (h*g) = cells P A g := by
      ext x
      simp only [cells, mem_ofPred_eq]
      apply forall_congr'
      intro j
      rw [Subsingleton.elim (prefixMap j (h*g)) (prefixMap j g)]
    rw [e]
  | succ k ih =>
    have he : cells P A = fun g => A 0 ∩ moving P A g := by
      funext g
      ext x
      change (∀ j : Fin (k+2), P.T (prefixMap j g) x ∈ A j) ↔
        x ∈ A 0 ∧ ∀ j : Fin (k+1), P.T (prefixMap j.succ g) x ∈ A j.succ
      have hz : prefixMap (0 : Fin (k+2)) g = 1 := by ext; simp [prefixMap]
      rw [Fin.forall_fin_succ, hz, P.one]
    rw [he]
    refine stationary_event m (hA 0) (moving P A) ?_ ?_ h hh
    · intro g
      rw [moving, ofPred_forall]
      exact MeasurableSet.iInter fun j => (P.mp _).measurable (hA _)
    · intro a b w hw
      rw [lower_kernel P hA a b]
      exact ih (eraseFirst P) (pairCell P A a b) (pair_meas P hA a b) w hw

end Szemeredi.Walk
end
end

/-! ## Law -/

section
noncomputable section
open MeasureTheory Set
open scoped BoundedContinuousFunction CompactlySupported

namespace Szemeredi.Walk
variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {X : Type*} [MeasurableSpace X] {k : ℕ}

universe u

private def pairSystem {Y : Type*} [MeasurableSpace Y]
    (P : PSystem k G X) (Q : PSystem k G Y) : PSystem k G (X × Y) where
  μ := P.μ.prod Q.μ
  prob := inferInstance
  T a := Prod.map (P.T a) (Q.T a)
  one x := Prod.ext (P.one x.1) (Q.one x.2)
  mul a b x := Prod.ext (P.mul a b x.1) (Q.mul a b x.2)
  mp a := (P.mp a).prod (Q.mp a)

private def coord (c : G → ℝ) (a : G) : C(Orbit c, ℝ) :=
  ⟨fun x => x.val a, (continuous_apply a).comp continuous_subtype_val⟩

omit [TopologicalSpace G] [DiscreteTopology G] in
private theorem coord_monomial {X : Type u} [MeasurableSpace X] (P : PSystem k G X)
    {A : Set X} (hA : MeasurableSet A) {f : C(Orbit (P.corr A), ℝ)}
    (hf : f ∈ Submonoid.closure (range (coord (P.corr A)))) :
    ∃ (Y : Type u) (_iY : MeasurableSpace Y) (Q : PSystem k G Y) (E : Fin (k+1) → Set Y),
      (∀ j, MeasurableSet (E j)) ∧
      ∀ g, f (orbitPoint (P.corr A) g) = Q.μ.real (cells Q E g) := by
  induction hf using Submonoid.closure_induction with
  | mem f hf =>
    obtain ⟨a, rfl⟩ := hf
    refine ⟨X, inferInstance, P, fun j => P.T (prefixMap j a) ⁻¹' A,
      fun j => (P.mp _).measurable hA, ?_⟩
    intro g
    change P.μ.real (P.corner A (a * g)) = _
    apply congrArg P.μ.real
    ext x
    have hp : ∀ j : Fin (k+1), prefixMap j (a*g) = prefixMap j a * prefixMap j g := by
      intro j; funext i
      by_cases h : i.val < j.val <;> simp [prefixMap, h]
    simp only [PSystem.corner, cells, mem_ofPred_eq, hp, P.mul, mem_preimage]
  | one =>
    refine ⟨X, inferInstance, P, fun _ => Set.univ, fun _ => MeasurableSet.univ, ?_⟩
    intro g
    simp [cells]
  | mul f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨Y, iY, Q, E, hE, hf₁⟩ := h₁
    obtain ⟨Z, iZ, R, D, hD, hf₂⟩ := h₂
    refine ⟨Y × Z, inferInstance, pairSystem Q R, fun j => E j ×ˢ D j,
      fun j => (hE j).prod (hD j), ?_⟩
    intro g
    have he : cells (pairSystem Q R) (fun j => E j ×ˢ D j) g =
        cells Q E g ×ˢ cells R D g := by
      ext x
      simp only [cells, pairSystem, mem_ofPred_eq, mem_prod, forall_and]
      rfl
    rw [ContinuousMap.mul_apply, hf₁ g, hf₂ g, he]
    exact (measureReal_prod_prod _ _).symm

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {F : Finset G}

private def pull (e : G → Y) : C(Y, ℝ) →ₗ[ℝ] (G →ᵇ ℝ) where
  toFun f := (BoundedContinuousFunction.mkOfCompact f).compContinuous
    ⟨e, continuous_of_discreteTopology⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

omit [Group G] in
private theorem pull_apply (e : G → Y) (f : C(Y, ℝ)) (a : G) : pull e f a = f (e a) := rfl

private theorem mean_continuous (m : Stationary F) (e : G → Y) :
    Continuous (m.M.comp (pull e)) := by
  refine ((m.M.comp (pull e)).mkContinuous 1 ?_).continuous
  intro f
  have hb : ∀ x, |pull e f x| ≤ ‖f‖ :=
    fun x => by simpa only [Real.norm_eq_abs, pull_apply] using f.norm_coe_le_norm (e x)
  have hb' := m.mono (pull e f) (‖f‖ • (1 : G →ᵇ ℝ))
    (fun x => by simpa using (abs_le.mp (hb x)).2)
  have hb'' := m.mono ((-‖f‖) • (1 : G →ᵇ ℝ)) (pull e f)
    (fun x => by simpa using (abs_le.mp (hb x)).1)
  rw [LinearMap.comp_apply, Real.norm_eq_abs, one_mul, abs_le]
  constructor
  · simpa only [map_smul, m.normed, smul_eq_mul, mul_one] using hb''
  · simpa only [map_smul, m.normed, smul_eq_mul, mul_one] using hb'

private theorem law_of_mean [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] (m : Stationary F)
    (e : G → Y) : ∃ ν : ProbabilityMeasure Y, ∀ f : C(Y, ℝ),
      (∫ x, f x ∂(ν : Measure Y)) = m.M (pull e f) := by
  let Λ : C_c(Y, ℝ) →ₚ[ℝ] ℝ :=
    { toFun f := m.M (pull e f.toContinuousMap)
      map_add' f g := by
        change m.M (pull e (f.toContinuousMap + g.toContinuousMap)) = _
        rw [map_add, map_add]
      map_smul' t f := by
        change m.M (pull e (t • f.toContinuousMap)) = _
        rw [map_smul, map_smul]; rfl
      monotone' f g h := m.mono _ _ (fun x => h (e x)) }
  have he : ∀ f : C(Y, ℝ), (∫ x, f x ∂RealRMK.rieszMeasure Λ) = m.M (pull e f) := by
    intro f
    let g : C_c(Y, ℝ) := { f with hasCompactSupport' := HasCompactSupport.of_compactSpace _ }
    exact RealRMK.integral_rieszMeasure Λ g
  have hp : IsProbabilityMeasure (RealRMK.rieszMeasure Λ) := by
    constructor
    rw [← ENNReal.toReal_eq_one_iff]
    change (RealRMK.rieszMeasure Λ).real univ = 1
    have h := he 1
    have ho : pull e 1 = 1 := by ext; rfl
    simpa only [ho, m.normed, ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one] using h
  exact ⟨⟨_, hp⟩, he⟩

private theorem mean_shift (P : PSystem k G X) {A : Set X} (hA : MeasurableSet A)
    [CompactSpace (Orbit (P.corr A))] (m : Stationary F) (h : G) (hh : h ∈ F)
    (f : C(Orbit (P.corr A), ℝ)) :
    m.M (pull (fun g => orbitPoint (P.corr A) (h * g)) f) =
    m.M (pull (orbitPoint (P.corr A)) f) := by
  let c := P.corr A
  let B := Algebra.adjoin ℝ (range (coord c))
  have hsep : B.SeparatesPoints := by
    intro x y hne
    obtain ⟨a, ha⟩ : ∃ a, x.val a ≠ y.val a := by
      by_contra! h
      exact hne (Subtype.ext (funext h))
    exact ⟨_, ⟨coord c a, Algebra.subset_adjoin (mem_range_self a), rfl⟩, ha⟩
  let L := m.M.comp (pull (fun g => orbitPoint c (h * g)))
  let R := m.M.comp (pull (orbitPoint c))
  have hcl : IsClosed {u | L u = R u} :=
    isClosed_eq (mean_continuous m _) (mean_continuous m _)
  have hm : f ∈ closure (B : Set C(Orbit c, ℝ)) :=
    ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints B hsep f
  refine closure_minimal (t := {u | L u = R u}) ?_ hcl hm
  intro u hu
  change u ∈ (Algebra.adjoin ℝ (range (coord c))).toSubmodule at hu
  rw [Algebra.adjoin_eq_span] at hu
  change L u = R u
  induction hu using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, map_smul, hx]
  | mem u hu =>
    obtain ⟨Y, iY, Q, E, hE, he⟩ := coord_monomial P hA hu
    have er : pull (orbitPoint c) u = event Q.μ (cells Q E) := by
      ext g; exact he g
    have el : pull (fun g => orbitPoint c (h * g)) u = left h (event Q.μ (cells Q E)) := by
      ext g; exact he (h * g)
    simp only [L, R, LinearMap.comp_apply, er, el]
    exact stationary_correlation m Q E hE h hh

/-- Every finite collection of shifts preserves a common law on the correlation hull. -/
private theorem finite_law [Countable G] (P : PSystem k G X) {A : Set X}
    (hA : MeasurableSet A) [CompactSpace (Orbit (P.corr A))]
    (F : Finset G) (hn : F.Nonempty) :
    ∃ μ : ProbabilityMeasure (Orbit (P.corr A)), ∀ h ∈ F,
      μ.map (rot (P.corr A) h) = μ := by
  obtain ⟨m⟩ := stationary_exists F hn
  let c := P.corr A
  obtain ⟨μ, hμ⟩ := law_of_mean m (orbitPoint c)
  refine ⟨μ, fun h hh => ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [ProbabilityMeasure.toMeasure_map, integral_map (rot_continuous c h).measurable.aemeasurable
    f.continuous.aestronglyMeasurable]
  let v : C(Orbit c, ℝ) := f.toContinuousMap
  let w := v.comp ⟨rot c h, rot_continuous c h⟩
  change (∫ x, w x ∂(μ : Measure _)) = ∫ x, v x ∂(μ : Measure _)
  rw [hμ w, hμ v]
  have hw : pull (orbitPoint c) w = pull (fun g => orbitPoint c (h * g)) v := by
    ext g
    change v (rot c h (orbitPoint c g)) = v (orbitPoint c (h * g))
    rw [rot_orbitPoint]
  rw [hw]
  exact mean_shift P hA m h hh v

end Szemeredi.Walk

namespace Szemeredi.PSystem

/-- An invariant law on the orbit closure of the full multiple correlation.
A finite walk is used separately for each finite set of shifts, then compactness
combines these constraints. No amenability assumption enters either step. -/
theorem invariant_orbit_law {G X : Type*} [Group G] [Countable G] [MeasurableSpace X]
    {k : ℕ} (P : PSystem k G X) (A : Set X) (hA : MeasurableSet A) :
    ∃ μ : ProbabilityMeasure (Orbit (P.corr A)), ∀ a,
      MeasurePreserving (rot (P.corr A) a) (μ : Measure _) μ := by
  classical
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  let c := P.corr A
  let : CompactSpace (Orbit c) := isCompact_iff_compactSpace.mp
    (orbit_isCompact (fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩))
  let D := fun a : G => {ν : ProbabilityMeasure (Orbit c) | ν.map (rot c a) = ν}
  have hc : ∀ a, IsClosed (D a) := fun a =>
    isClosed_eq (ProbabilityMeasure.continuous_map (rot_continuous c a)) continuous_id
  have hf : ∀ F : Finset G, (⋂ a ∈ F, D a).Nonempty := by
    intro F
    obtain ⟨ν, hν⟩ := Walk.finite_law P hA (insert 1 F) (Finset.insert_nonempty _ _)
    exact ⟨ν, mem_iInter₂.mpr fun a ha => hν _ (Finset.mem_insert_of_mem ha)⟩
  obtain ⟨μ, hμ⟩ := CompactSpace.iInter_nonempty hc hf
  refine ⟨μ, fun a => ⟨(rot_continuous c a).measurable, ?_⟩⟩
  exact congrArg ProbabilityMeasure.toMeasure
    (show μ.map (rot c a) = μ from mem_iInter.mp hμ a)

end Szemeredi.PSystem
end
end

/-! ## Idempotents -/

section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology
namespace Szemeredi
attribute [local instance] Ultrafilter.mul

variable {X : Type*} [MeasurableSpace X] {G : Type*} [Group G] {k : ℕ}

section SecondMoment
variable {μ : Measure X} [IsProbabilityMeasure μ]

/-- The second moment of the counting function dominates the square of its mean. -/
theorem secondMoment {n : ℕ} (E : Fin n → Set X) (hm : ∀ i, MeasurableSet (E i))
    (d : ℝ) (hd : ∀ i, μ.real (E i) = d) :
    ((n : ℝ) * d)^2 ≤ ∑ i, ∑ j, μ.real (E i ∩ E j) := by
  let I (i : Fin n) := (E i).indicator (1 : X → ℝ)
  let J (i j : Fin n) := (E i ∩ E j).indicator (1 : X → ℝ)
  have hI (i : Fin n) : Integrable (I i) μ :=
    (integrable_const (1 : ℝ)).indicator (hm i)
  have hJ (i j : Fin n) : Integrable (J i j) μ :=
    (integrable_const (1 : ℝ)).indicator ((hm i).inter (hm j))
  have hprod (i j : Fin n) (x : X) : J i j x = I i x * I j x := by
    by_cases hi : x ∈ E i <;> by_cases hj : x ∈ E j <;>
      simp [I,J,hi,hj]
  let m : ℝ := n * d
  have hi : Integrable (fun x => ∑ i, I i x) μ :=
    integrable_finsetSum _ (fun i _ => hI i)
  have hj (i : Fin n) : Integrable (fun x => ∑ j, J i j x) μ :=
    integrable_finsetSum _ (fun j _ => hJ i j)
  have hb : (∫ x, 2 * m * (∑ i, I i x) - m^2 ∂μ) ≤ ∫ x, ∑ i, ∑ j, J i j x ∂μ := by
    apply integral_mono ((hi.const_mul _).sub (integrable_const _))
      (integrable_finsetSum _ (fun i _ => hj i))
    intro x
    have he : (∑ i, ∑ j, J i j x) = (∑ i, I i x)^2 := by
      rw [sq, Finset.sum_mul]
      simp only [Finset.mul_sum, hprod]
    change 2 * m * (∑ i, I i x) - m ^ 2 ≤ ∑ i, ∑ j, J i j x
    rw [he]
    nlinarith [sq_nonneg ((∑ i, I i x) - m)]
  have hIi : (∫ x, (∑ i, I i x) ∂μ) = m := by
    rw [integral_finsetSum _ (fun i _ => hI i)]
    simp [I, fun i => integral_indicator_one (μ := μ) (hm i), hd, m]
  have hJi : (∫ x, ∑ i, ∑ j, J i j x ∂μ) = ∑ i, ∑ j, μ.real (E i ∩ E j) := by
    rw [integral_finsetSum _ (fun i _ => hj i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hJ i j)]
    exact Finset.sum_congr rfl fun j _ => integral_indicator_one ((hm i).inter (hm j))
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul, hIi,
    integral_const, hJi] at hb
  change m ^ 2 ≤ _
  simpa only [probReal_univ, one_smul, show 2 * m * m - m^2 = m^2 by ring] using hb

/-- A finite family of translates of equal mass d has an off-diagonal
intersection of mass greater than b whenever n times the slack exceeds
the diagonal correction. -/
theorem largeIntersection {n : ℕ} (E : Fin n → Set X) (hm : ∀ i, MeasurableSet (E i))
    {d b : ℝ} (hd : ∀ i, μ.real (E i) = d) (hn : 0 < n)
    (h : d - b < n * (d ^ 2 - b)) :
    ∃ i j, i < j ∧ b < μ.real (E i ∩ E j) := by
  by_contra hbad
  have off (i j : Fin n) (hij : i < j) : μ.real (E i ∩ E j) ≤ b :=
    le_of_not_gt fun hgt => hbad ⟨i,j,hij,hgt⟩
  have bound (i j : Fin n) :
      μ.real (E i ∩ E j) ≤ b + (if i = j then d - b else 0) := by
    by_cases hij : i = j
    · subst j
      rw [inter_self,hd,ite_eq_left rfl]
      exact le_of_eq (by ring)
    rw [ite_eq_right hij, add_zero]
    rcases lt_or_gt_of_ne hij with h'|h'
    · exact off i j h'
    · rw [inter_comm]
      exact off j i h'
  have hle := (secondMoment E hm d hd).trans
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => bound i j)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hle
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  linarith [mul_lt_mul_of_pos_left h hn']

end SecondMoment

/-- Every finite-rank star set belongs to every idempotent. -/
theorem IPstar.mem_idempotent {r : ℕ} {D : Set G} (h : IPstar r D)
    (p : Ultrafilter G) (hp : p * p = p) : D ∈ p := by
  by_contra hn
  obtain ⟨a,ha⟩ := Hindman.exists_FP_of_large p hp Dᶜ (Ultrafilter.compl_mem_iff_notMem.mpr hn)
  obtain ⟨g,hg,hgD⟩ := h (firstTerms a r) (firstTerms_length a r)
  exact ha g (hindman_iff.mpr ⟨r,hg⟩) hgD

/-- Consecutive products of a list always lie in its finite-products set. -/
theorem consecutive_product (l : List G) (i j : ℕ) (hij : i < j) (hj : j ≤ l.length) :
    (l.take i).prod⁻¹ * (l.take j).prod ∈ FP l := by
  let t := (l.drop i).take (j - i)
  refine ⟨t,(List.take_sublist _ _).trans (List.drop_sublist _ _),?_,?_⟩
  · intro h
    have hh : t.length = j - i := by
      rw [show t = (l.drop i).take (j - i) from rfl, List.length_take, List.length_drop,
        min_eq_left (by omega)]
    rw [h, List.length_nil] at hh
    omega
  · have he : l.take j = l.take i ++ t := by
      change _ = l.take i ++ (l.drop i).take (j-i)
      rw [← List.take_add, Nat.add_sub_of_le hij.le]
    rw [he,List.prod_append,inv_mul_cancel_left]

theorem prefixMap_mul (j : Fin (k+1)) (a b : G) :
    prefixMap j (a * b) = prefixMap j a * prefixMap j b := by
  funext i
  simp only [prefixMap, Pi.mul_apply]
  split <;> simp

theorem prefixMap_one (j : Fin (k+1)) : prefixMap j (1 : G) = 1 := by
  ext
  simp [prefixMap]

namespace PSystem
variable (P : PSystem k G X) {A : Set X}

/-- The two-point correlation in a cumulative direction. -/
def pairCorr (A : Set X) (j : Fin (k+1)) (g : G) : ℝ :=
  P.μ.real (A ∩ P.T (prefixMap j g) ⁻¹' A)

/-- Finite-rank recurrence along any one cumulative direction. -/
theorem pair_IPstar (hA : MeasurableSet A) (j : Fin (k+1)) {r : ℕ} {b : ℝ}
    (h : P.μ.real A - b < ((r+1 : ℕ) : ℝ) * ((P.μ.real A) ^ 2 - b)) :
    IPstar r {g | b < P.pairCorr A j g} := by
  intro l hl
  let Q (i : Fin (r+1)) := (l.take i.val).prod
  let E (i : Fin (r+1)) := P.T (prefixMap j (Q i)⁻¹) ⁻¹' A
  have hm (i : Fin (r+1)) : MeasurableSet (E i) := (P.mp _).measurable hA
  have hd (i : Fin (r+1)) : P.μ.real (E i) = P.μ.real A :=
    (P.mp _).measureReal_preimage hA.nullMeasurableSet
  obtain ⟨i,t,hit,hgt⟩ := largeIntersection E hm hd (Nat.succ_pos _) h
  refine ⟨(Q i)⁻¹ * Q t,consecutive_product l i.val t.val hit (by omega),?_⟩
  have he : P.T (prefixMap j (Q t)) ⁻¹' (E i ∩ E t) =
      (A ∩ P.T (prefixMap j ((Q i)⁻¹ * Q t)) ⁻¹' A) := by
    ext x
    simp only [E,mem_preimage,mem_inter_iff,← P.mul,← prefixMap_mul,
      inv_mul_cancel,prefixMap_one,P.one]
    exact and_comm
  rw [← (P.mp (prefixMap j (Q t))).measureReal_preimage
    ((hm i).inter (hm t)).nullMeasurableSet,he] at hgt
  exact hgt

/-- In particular the explicit threshold in the one-action example works. -/
theorem pair_IPstar_half (hA : MeasurableSet A) (j : Fin (k+1)) {r : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hd : δ ≤ P.μ.real A) (hr : 2 / δ ≤ ((r+1 : ℕ) : ℝ)) :
    IPstar r {g | δ ^ 2 / 2 < P.pairCorr A j g} := by
  apply P.pair_IPstar hA j
  have hδd := hδ.trans_le hd
  have h1 := (div_le_iff₀ hδ).mp hr
  have hn : 0 ≤ ((r+1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hd hn)
  have h3 := mul_le_mul_of_nonneg_right h2 hδd.le
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hd 2) hn
  linarith [sq_pos_of_pos hδ]

/-- The p-limit of each two-point return correlation is at least μ(A)^2. -/
theorem pair_eventually (hA : MeasurableSet A) (j : Fin (k+1)) {b : ℝ}
    (hb : b < (P.μ.real A)^2) (p : Ultrafilter G) (hp : p * p = p) :
    ∀ᶠ g in p, b < P.pairCorr A j g := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((P.μ.real A - b) / ((P.μ.real A)^2 - b))
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
  have h := (div_lt_iff₀ (sub_pos.mpr hb)).mp (hn.trans_le hle)
  exact (P.pair_IPstar hA j h).mem_idempotent p hp

end PSystem

theorem prefixMap_zero (g : G) : prefixMap (0 : Fin (k+1)) g = 1 := by
  ext
  simp [prefixMap]

namespace PSystem
variable (P : PSystem k G X) {A : Set X}

theorem corner_subset_main (A : Set X) (g : G) : P.corner A g ⊆ A := by
  intro x hx
  simpa only [prefixMap_zero,P.one] using hx 0

/-- A single missed prefix suffices to prevent a corner. -/
theorem corr_loss (hA : MeasurableSet A) (g : G) :
    P.μ.real A - P.corr A g ≤
      ∑ j : Fin k, (P.μ.real A - P.pairCorr A j.succ g) := by
  let E (j : Fin k) := A ∩ P.T (prefixMap j.succ g) ⁻¹' A
  have hsub : A \ P.corner A g ⊆ ⋃ j : Fin k, A \ E j := by
    rintro x ⟨hx,hx'⟩
    by_contra hne
    apply hx'
    change ∀ j : Fin (k+1), P.T (prefixMap j g) x ∈ A
    rw [Fin.forall_fin_succ]
    refine ⟨by simpa only [prefixMap_zero,P.one] using hx, ?_⟩
    intro j
    by_contra h
    exact hne (mem_iUnion.mpr ⟨j,hx,fun hE => h hE.2⟩)
  rw [corr, ← measureReal_sdiff (P.corner_subset_main A g) (P.measurableSet_corner hA g)]
  apply (measureReal_mono hsub).trans
  apply (measureReal_iUnion_fintype_le (μ := P.μ) (fun j => A \ E j)).trans
  apply Finset.sum_le_sum
  intro j _
  rw [measureReal_sdiff (show E j ⊆ A from inter_subset_left)
    (hA.inter ((P.mp _).measurable hA))]
  exact le_rfl

/-- The ultrafilter limit exists for any bounded family of events. -/
theorem limit_event (E : G → Set X) (p : Ultrafilter G) :
    ∃ c : ℝ, Tendsto (fun g => P.μ.real (E g)) p (𝓝 c) := by
  let f (g : G) := P.μ.real (E g)
  have h : (↑(p.map f) : Filter ℝ) ≤ 𝓟 (Icc 0 1) := by
    rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
    exact Eventually.of_forall fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩
  obtain ⟨c,_,hc⟩ := isCompact_Icc.ultrafilter_le_nhds _ h
  rw [Ultrafilter.coe_map] at hc
  exact ⟨c,hc⟩

/-- Pair correlations have the sharp square lower bound along idempotents. -/
theorem pair_limit (hA : MeasurableSet A) (j : Fin (k+1))
    (p : Ultrafilter G) (hp : p * p = p) :
    ∃ c : ℝ, (P.μ.real A)^2 ≤ c ∧ c ≤ P.μ.real A ∧
      Tendsto (P.pairCorr A j) p (𝓝 c) := by
  obtain ⟨c,hc⟩ := P.limit_event (fun g => A ∩ P.T (prefixMap j g) ⁻¹' A) p
  change Tendsto (P.pairCorr A j) p (𝓝 c) at hc
  refine ⟨c,?_,le_of_tendsto hc (Eventually.of_forall fun _ => measureReal_mono
    inter_subset_left),hc⟩
  by_contra! hlt
  obtain ⟨b,hb,hb'⟩ := exists_between hlt
  obtain ⟨_,hs,ht⟩ := ((P.pair_eventually hA j hb' p hp).and
    ((tendsto_order.mp hc).2 b hb)).exists
  exact (lt_asymm hs ht)

/-- A quantitative lower bound valid for all k. It is positive at high density,
and at k = 1 reduces to the sharp lower bound for all densities. -/
theorem idempotent_bound (hA : MeasurableSet A) (p : Ultrafilter G) (hp : p * p = p) :
    ∃ c : ℝ, P.μ.real A - k * (P.μ.real A - (P.μ.real A)^2) ≤ c ∧
      Tendsto (P.corr A) p (𝓝 c) := by
  obtain ⟨c,hc⟩ := P.limit_event (P.corner A) p
  change Tendsto (P.corr A) p (𝓝 c) at hc
  choose b hb _hu ht using fun j : Fin k => P.pair_limit hA j.succ p hp
  let d := P.μ.real A
  have hsum : Tendsto (fun g => ∑ j : Fin k, (d - P.pairCorr A j.succ g)) p
      (𝓝 (∑ j, (d - b j))) :=
    tendsto_finsetSum _ fun j _ => tendsto_const_nhds.sub (ht j)
  have hle : d - c ≤ ∑ j, (d - b j) :=
    le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub hc) hsum (P.corr_loss hA)
  have hbound : (∑ j, (d - b j)) ≤ ∑ _ : Fin k, (d - d^2) :=
    Finset.sum_le_sum fun j _ => sub_le_sub_left (hb j) d
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hbound
  refine ⟨c,?_,hc⟩
  change d - k * (d - d^2) ≤ c
  linarith

theorem idempotent_high_density (hA : MeasurableSet A) (hpos : 0 < P.μ.real A)
    (hd : k * (1 - P.μ.real A) < 1) (p : Ultrafilter G) (hp : p * p = p) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (P.corr A) p (𝓝 c) := by
  obtain ⟨c,hc,ht⟩ := P.idempotent_bound hA p hp
  exact ⟨c, (show 0 < P.μ.real A - k * (P.μ.real A - (P.μ.real A)^2) by
    linarith [mul_lt_mul_of_pos_left hd hpos]).trans_le hc, ht⟩

end PSystem

/-- The shift on the universal symbolic model as a joint action. -/
def symbolicSystem {μ : ProbabilityMeasure (ShiftSpace k)} (hi : ShiftInvariant μ) :
    PSystem k Gamma (ShiftSpace k) where
  μ := μ
  prob := inferInstance
  T := symShift
  one x := by funext a; simp [symShift]
  mul a b x := by funext t; simp [symShift,mul_assoc]
  mp := hi

theorem symbolic_corner {μ : ProbabilityMeasure (ShiftSpace k)} (hi : ShiftInvariant μ)
    (g : Gamma) : (symbolicSystem hi).corner (mainEvent k) g = cornerEvent k g := by
  ext x
  simp [symbolicSystem, PSystem.corner,cornerEvent,mainEvent,symShift]

/-- Proposition 3.1 for one action, without any restriction on the measure. -/
theorem idempotentRecurrence_one : IdempotentRecurrence 1 := by
  intro μ hi hm p hp
  have hd : (1 : ℕ) * (1 - (μ : Measure _).real (mainEvent 1)) < (1 : ℝ) := by
    rw [Nat.cast_one, one_mul]
    exact sub_lt_self _ hm
  obtain ⟨c,hc,ht⟩ := (symbolicSystem hi).idempotent_high_density
    (isClopen_mainEvent 1).isClosed.measurableSet hm hd p hp
  refine ⟨c,hc,?_⟩
  have he : (symbolicSystem hi).corr (mainEvent 1) =
      fun g => (μ : Measure _).real (cornerEvent 1 g) := by
    funext g
    rw [PSystem.corr,symbolic_corner]
    rfl
  rw [he] at ht
  exact ht


namespace PSystem
variable (P : PSystem k G X) {A : Set X}

/-- Finite approximation of an orbit in distance given by measure of symmetric
difference. Only the event under consideration needs to have this property. -/
def CompactAt (A : Set X) (j : Fin (k+1)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ F : Finset (Set X), ∀ g : G, ∃ B ∈ F,
    P.μ.real (B \ P.T (prefixMap j g) ⁻¹' A) +
      P.μ.real ((P.T (prefixMap j g) ⁻¹' A) \ B) < ε

theorem compactAt_of_finite_range {j : Fin (k+1)}
    (h : (Set.range (fun g => P.T (prefixMap j g) ⁻¹' A)).Finite) :
    P.CompactAt A j := by
  classical
  intro ε hε
  refine ⟨h.toFinset,fun g => ⟨P.T (prefixMap j g) ⁻¹' A,?_,?_⟩⟩
  · exact h.mem_toFinset.mpr ⟨g,rfl⟩
  · simpa only [sdiff_self, measureReal_empty, add_zero] using hε

/-- Only the preimage of the event is needed in the compact case. A single
ball around a fixed centre contains p-almost every translate. Idempotence
then puts both t and gt in this same ball for p-almost all g and t. -/
theorem compact_loss {j : Fin (k+1)} (hA : MeasurableSet A) (hc : P.CompactAt A j)
    (p : Ultrafilter G) (hp : p * p = p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in p, P.μ.real A - P.pairCorr A j g < ε := by
  obtain ⟨F, hF⟩ := hc (ε/2) (half_pos hε)
  let E (g : G) := P.T (prefixMap j g) ⁻¹' A
  let close (B : Set X) (g : G) :=
    P.μ.real (B \ E g) + P.μ.real (E g \ B) < ε/2
  obtain ⟨B,_,hB⟩ := (Ultrafilter.eventually_exists_mem_iff
    (f := p) (P := close) F.finite_toSet).mp (Eventually.of_forall hF)
  have hmix : ∀ᶠ g in p, ∀ᶠ t in p, close B (g*t) :=
    (Ultrafilter.eventually_mul p p (close B)).mp (hp.symm ▸ hB)
  filter_upwards [hmix] with g hg
  obtain ⟨t,ht,hgt⟩ := (hB.and hg).exists
  have incl : E t \ E (g*t) ⊆ (E t \ B) ∪ (B \ E (g*t)) := by
    intro x hx
    by_cases hxB : x ∈ B
    · exact Or.inr ⟨hxB,hx.2⟩
    · exact Or.inl ⟨hx.1,hxB⟩
  have hle := (measureReal_mono (μ := P.μ) incl).trans (measureReal_union_le _ _)
  have hpair : P.μ.real (E t \ E (g*t)) < ε := by
    change P.μ.real (B \ E t) + P.μ.real (E t \ B) < ε/2 at ht
    change P.μ.real (B \ E (g*t)) + P.μ.real (E (g*t) \ B) < ε/2 at hgt
    linarith [measureReal_nonneg (μ := P.μ) (s := B \ E t),
      measureReal_nonneg (μ := P.μ) (s := E (g*t) \ B)]
  have he : P.T (prefixMap j t) ⁻¹' (A \ (A ∩ E g)) = E t \ E (g*t) := by
    ext x
    simp only [E, mem_preimage,Set.mem_sdiff,mem_inter_iff,prefixMap_mul,P.mul]
    tauto
  rw [← he, (P.mp _).measureReal_preimage
    (hA.diff (hA.inter ((P.mp _).measurable hA))).nullMeasurableSet,
    measureReal_sdiff inter_subset_left (hA.inter ((P.mp _).measurable hA))] at hpair
  exact hpair

/-- For precompact orbits the idempotent limit is maximal. -/
theorem compact_pair_limit {j : Fin (k+1)} (hA : MeasurableSet A) (hc : P.CompactAt A j)
    (p : Ultrafilter G) (hp : p * p = p) :
    Tendsto (P.pairCorr A j) p (𝓝 (P.μ.real A)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [P.compact_loss hA hc p hp (sub_pos.mpr hb)] with g hg
    linarith
  · intro b hb
    exact Eventually.of_forall fun g =>
      lt_of_le_of_lt (measureReal_mono inter_subset_left) hb

/-- Compact prefixes do not contribute to the loss term. In particular,
one unrestricted direction and any number of compact directions still give
the sharp two-point bound. -/
theorem idempotent_bound_except (hA : MeasurableSet A)
    (F : Finset (Fin k)) (hF : ∀ j ∉ F, P.CompactAt A j.succ)
    (p : Ultrafilter G) (hp : p * p = p) :
    ∃ c : ℝ, P.μ.real A - F.card * (P.μ.real A - (P.μ.real A)^2) ≤ c ∧
      Tendsto (P.corr A) p (𝓝 c) := by
  obtain ⟨c,hc⟩ := P.limit_event (P.corner A) p
  change Tendsto (P.corr A) p (𝓝 c) at hc
  choose b hb _hu ht using fun j : Fin k => P.pair_limit hA j.succ p hp
  let d := P.μ.real A
  have hsum : Tendsto (fun g => ∑ j : Fin k, (d - P.pairCorr A j.succ g)) p
      (𝓝 (∑ j, (d - b j))) :=
    tendsto_finsetSum _ fun j _ => tendsto_const_nhds.sub (ht j)
  have hle : d - c ≤ ∑ j, (d - b j) :=
    le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub hc) hsum (P.corr_loss hA)
  have hbound : (∑ j, (d - b j)) ≤ ∑ j : Fin k, (if j ∈ F then d - d^2 else 0) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j ∈ F
    · rw [ite_eq_left hj]
      exact sub_le_sub_left (hb j) d
    rw [ite_eq_right hj, tendsto_nhds_unique (ht j) (P.compact_pair_limit hA (hF j hj) p hp)]
    exact le_of_eq (sub_self _)
  have hf : Finset.univ.filter (fun j => j ∈ F) = F := by ext; simp
  rw [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul] at hbound
  exact ⟨c,by change d - F.card * (d - d^2) ≤ c; linarith,hc⟩

theorem idempotent_compact (hA : MeasurableSet A)
    (h : ∀ j : Fin k, P.CompactAt A j.succ) (p : Ultrafilter G) (hp : p * p = p) :
    Tendsto (P.corr A) p (𝓝 (P.μ.real A)) := by
  obtain ⟨c,hc,ht⟩ := P.idempotent_bound_except hA ∅ (fun j _ => h j) p hp
  have hle : c ≤ P.μ.real A := le_of_tendsto ht
    (Eventually.of_forall fun g => measureReal_mono (P.corner_subset_main A g))
  have he : c = P.μ.real A := le_antisymm hle (by simpa using hc)
  exact he ▸ ht

end PSystem

end Szemeredi
end
end

/-! ## Corners -/

/-! # From multiple returns to parameters of corners in monoids and groups -/

section
noncomputable section

open MeasureTheory Set

namespace Szemeredi

universe u v
variable {G : Type u} [Group G] {S : Type v} [Monoid S] {k : ℕ}

/-- The base points of the cumulative pattern in B with parameter g. -/
def patternBase (θ : (Fin k → G) →* S) (B : Set S) (g : G) : Set S :=
  {x | ∀ j : Fin (k + 1), θ (prefixMap j g) * x ∈ B}

/-- Parameter density and base-point density live in different ambient monoids. -/
def patternParameters (θ : (Fin k → G) →* S) (B : Set S) (t : ℝ) : Set G :=
  {g | t < dmp (patternBase θ B g)}

def patternSystem (θ : (Fin k → G) →* S) {B : Set S}
    (μ : ProbabilityMeasure (hull B)) (hi : Invariant μ) : PSystem k G (hull B) where
  μ := μ
  prob := inferInstance
  T := fun a => shift B (θ a)
  one := fun x => by rw [map_one, shift_one]
  mul := fun a b x => by rw [map_mul, shift_mul]
  mp := fun a => hi (θ a)

theorem pattern_domination [Countable S] (θ : (Fin k → G) →* S) {B : Set S}
    (μ : ProbabilityMeasure (hull B)) (hi : Invariant μ) (g : G) :
    (patternSystem θ μ hi).corr (hit B) g ≤ dmp (patternBase θ B g) := by
  have h := pattern_bound μ hi (fun j : Fin (k+1) => θ (prefixMap j g)) Finset.univ
  simp only [Finset.mem_univ, forall_const, iInter_true] at h
  rw [PSystem.corr, PSystem.corner, ofPred_forall]
  exact h

/-- System-level conclusion at fixed constants, with no further recurrence
hypotheses required for its transfer to a combinatorial statement. -/
def SystemRich (G : Type u) [Group G] (k : ℕ) (δ ε : ℝ) (r : ℕ) (η : ℝ)
    (R Q : ℕ → ℕ) (γ : ℕ → ℝ) : Prop :=
  ∀ (X : Type v) [MeasurableSpace X] (P : PSystem k G X) (A : Set X),
    MeasurableSet A → δ ≤ P.μ.real A → Rich r η R Q γ {g | ε < P.corr A g}

variable [Countable G] {δ ε η : ℝ} {r : ℕ} {R Q : ℕ → ℕ} {γ : ℕ → ℝ}

/-- Cumulative patterns, with the same constants at every lower threshold. -/
theorem cumulative_patterns [Countable S]
    (hr : SystemRich.{u,v} G k δ ε r η R Q γ)
    (θ : (Fin k → G) →* S) (B : Set S) (hB : δ ≤ dmp B) {t : ℝ} (ht : t ≤ ε) :
    Rich r η R Q γ (patternParameters θ B t) := by
  obtain ⟨μ, hi, hm, _⟩ := attaining B
  have hd : δ ≤ (patternSystem θ μ hi).μ.real (hit B) := hB.trans hm.ge
  have h := hr (hull B) (patternSystem θ μ hi) (hit B)
    (hit_clopen B).isClosed.measurableSet hd
  apply h.mono
  intro g hg
  exact (ht.trans_lt hg).trans_le (pattern_domination θ μ hi g)

/-- The identity-homomorphism specialization in Corollary 1.4. -/
def cornerParameters (B : Set (Fin k → G)) (t : ℝ) : Set G :=
  {g | t < dmp {x : Fin k → G | ∀ j : Fin (k+1),
    (fun i : Fin k => if i.val < j.val then g * x i else x i) ∈ B}}

omit [Countable G] in
theorem corners_as_patterns (B : Set (Fin k → G)) (t : ℝ) :
    cornerParameters B t = patternParameters (MonoidHom.id _) B t := by
  have he (g : G) (x : Fin k → G) (j : Fin (k+1)) :
      (fun i : Fin k => if i.val < j.val then g * x i else x i) = prefixMap j g * x := by
    funext i
    simp only [Pi.mul_apply, prefixMap]
    split <;> simp
  simp only [cornerParameters, patternParameters, patternBase, he, MonoidHom.id_apply]

/-- Simultaneous finite-product, density and mixed conclusions for corners.
This includes the zero-threshold version, with the same ranks and bounds. -/
theorem corners (hr : SystemRich.{u,u} G k δ ε r η R Q γ) (hε : 0 < ε)
    (B : Set (Fin k → G)) (hB : δ ≤ dmp B) :
    Rich r η R Q γ (cornerParameters B ε) ∧ Rich r η R Q γ (cornerParameters B 0) := by
  rw [corners_as_patterns, corners_as_patterns]
  exact ⟨cumulative_patterns hr _ B hB le_rfl, cumulative_patterns hr _ B hB hε.le⟩

omit [Countable G] in
/-- Nonidentity parameters give k+1 distinct vertices. -/
theorem corner_vertices_injective (g : G) (hg : g ≠ 1) (x : Fin k → G) :
    Function.Injective (fun j : Fin (k+1) => prefixMap j g * x) := by
  have hs (i j : Fin (k+1)) (h : i < j) : prefixMap i g * x ≠ prefixMap j g * x := by
    intro he
    have hi : i.val < k := by omega
    have he' := congrFun (mul_right_cancel he) ⟨i.val, hi⟩
    exact hg (by simpa [prefixMap, show i.val < j.val from h] using he'.symm)
  intro i j he
  exact le_antisymm (le_of_not_gt fun h => hs j i h he.symm)
    (le_of_not_gt fun h => hs i j h he)

omit [Countable G] in
/-- In an infinite group, a list of any prescribed length can avoid a finite
set on all its nonempty increasing subproducts. -/
theorem exists_FP_avoiding [Infinite G] (n : ℕ) (D : Finset G) :
    ∃ l : List G, l.length = n ∧ ∀ x ∈ FP l, x ∉ D := by
  classical
  induction n with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    rintro _ ⟨t, ht, hn, _⟩
    exact (hn (List.sublist_nil.mp ht)).elim
  | succ n ih =>
    obtain ⟨l, hl, hbad⟩ := ih
    let F := (D ×ˢ fullFP l).image (fun p => p.1 * p.2⁻¹)
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset F
    refine ⟨a :: l, by simp [hl], ?_⟩
    rintro _ ⟨t, ht, hn, rfl⟩ hD
    rcases List.sublist_cons_iff.mp ht with hs | ⟨u, rfl, hu⟩
    · exact hbad _ ⟨t, hs, hn, rfl⟩ hD
    · have hm : u.prod ∈ fullFP l := mem_fullFP_iff.mpr ⟨u, hu, rfl⟩
      exact ha (Finset.mem_image.mpr ⟨((a :: u).prod, u.prod),
        Finset.mem_product.mpr ⟨hD, hm⟩, by simp⟩)

omit [Countable G] in
theorem IPstar.infinite [Infinite G] {D : Set G} (h : IPstar r D) : D.Infinite := by
  intro hfin
  obtain ⟨l, hl, hbad⟩ := exists_FP_avoiding r hfin.toFinset
  obtain ⟨x, hx, hxD⟩ := h l hl
  exact hbad x hx (hfin.mem_toFinset.mpr hxD)

end Szemeredi
end
end

/-! ## Actions -/

/-! # Joint actions and tuples of cross-commuting left actions -/

section
noncomputable section

open MeasureTheory Set

namespace Szemeredi

/-- Coordinates commute across different indices. No commutativity within a
single action is required. -/
structure CrossActions (k : ℕ) (G : Type*) [Group G] (X : Type*) [MeasurableSpace X] where
  μ : Measure X
  prob : IsProbabilityMeasure μ
  T : Fin k → G → X → X
  one : ∀ i x, T i 1 x = x
  mul : ∀ i g h x, T i (g * h) x = T i g (T i h x)
  mp : ∀ i g, MeasurePreserving (T i g) μ μ
  cross : ∀ i j, i ≠ j → ∀ g h x, T i g (T j h x) = T j h (T i g x)

attribute [instance] CrossActions.prob

variable {k : ℕ} {G : Type*} [Group G] {X : Type*} [MeasurableSpace X]

namespace CrossActions
variable (C : CrossActions k G X)

/-- Apply the indicated coordinates in order of composition. -/
def combine (l : List (Fin k)) (a : Fin k → G) : X → X :=
  l.foldr (fun i f => C.T i (a i) ∘ f) id

@[simp] theorem combine_nil (a : Fin k → G) (x : X) : C.combine [] a x = x := rfl

@[simp] theorem combine_cons (i : Fin k) (l : List (Fin k)) (a : Fin k → G) (x : X) :
    C.combine (i :: l) a x = C.T i (a i) (C.combine l a x) := rfl

theorem combine_one (l : List (Fin k)) (x : X) : C.combine l 1 x = x := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [combine_cons, Pi.one_apply, C.one, ih]

theorem combine_mp (l : List (Fin k)) (a : Fin k → G) :
    MeasurePreserving (C.combine l a) C.μ C.μ := by
  induction l with
  | nil => exact MeasurePreserving.id _
  | cons i l ih => exact (C.mp i (a i)).comp ih

private theorem combine_cross (i : Fin k) (g : G) (l : List (Fin k)) (h : i ∉ l)
    (a : Fin k → G) (x : X) :
    C.T i g (C.combine l a x) = C.combine l a (C.T i g x) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hij : i ≠ j ∧ i ∉ l := by simpa using h
    rw [combine_cons, C.cross i j hij.1, ih hij.2, combine_cons]

theorem combine_mul (l : List (Fin k)) (h : l.Nodup) (a b : Fin k → G) (x : X) :
    C.combine l (a * b) x = C.combine l a (C.combine l b x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨hne, hnd⟩ := List.nodup_cons.mp h
    rw [combine_cons, Pi.mul_apply, C.mul, ih hnd, C.combine_cross i _ l hne,
      combine_cons, combine_cons]

/-- The joint action of the direct product. -/
def joint : PSystem k G X where
  μ := C.μ
  prob := C.prob
  T := C.combine (List.finRange k)
  one := C.combine_one _
  mul := C.combine_mul _ (List.nodup_finRange k)
  mp := C.combine_mp _

/-- Composition of the first j coordinates at parameter g. -/
def cumulative (j : Fin (k+1)) (g : G) : X → X :=
  C.combine ((List.finRange k).filter (fun i => i.val < j.val)) (fun _ => g)

theorem joint_prefix (j : Fin (k + 1)) (g : G) (x : X) :
    C.joint.T (prefixMap j g) x = C.cumulative j g x := by
  change C.combine (List.finRange k) _ x = _
  unfold cumulative
  induction List.finRange k with
  | nil => rfl
  | cons i l ih =>
    by_cases hi : i.val < j.val
    · simp only [combine_cons, prefixMap, hi, ite_true, decide_true,
        List.filter_cons_of_pos, ih]
    · rw [List.filter_cons_of_neg (by simp [hi])]
      simp only [combine_cons, prefixMap, hi, ite_false, C.one, ih]

theorem joint_corr (A : Set X) (g : G) :
    C.joint.corr A g = C.μ.real {x | ∀ j : Fin (k+1), C.cumulative j g x ∈ A} := by
  simp only [PSystem.corr, PSystem.corner, joint_prefix]
  rfl

end CrossActions

namespace PSystem
variable (P : PSystem k G X)

def axis (i : Fin k) (g : G) : Fin k → G := fun j => if j = i then g else 1

/-- Restricting to coordinate subgroups gives a cross-commuting tuple. -/
def coordinates : CrossActions k G X where
  μ := P.μ
  prob := P.prob
  T := fun i g => P.T (axis i g)
  one := by
    intro i x
    have he : axis i (1 : G) = 1 := by ext; simp [axis]
    rw [he, P.one]
  mul := by
    intro i g h x
    have he : axis i (g * h) = axis i g * axis i h := by
      ext j
      by_cases hij : j = i <;> simp [axis, hij]
    rw [he, P.mul]
  mp := fun i g => P.mp (axis i g)
  cross := by
    intro i j hij g h x
    have he : axis i g * axis j h = axis j h * axis i g := by
      ext a
      by_cases hai : a = i
      · simp [axis, hai, hij]
      · simp [axis, hai]
    rw [← P.mul, ← P.mul, he]

private theorem combine_coordinates (l : List (Fin k)) (h : l.Nodup) (a : Fin k → G) (x : X) :
    P.coordinates.combine l a x = P.T (fun i => if i ∈ l then a i else 1) x := by
  induction l with
  | nil =>
    have he : (fun i => if i ∈ ([] : List (Fin k)) then a i else 1) = 1 := by
      ext; simp
    rw [he, P.one]
    rfl
  | cons i l ih =>
    obtain ⟨hne, hnd⟩ := List.nodup_cons.mp h
    rw [CrossActions.combine_cons, ih hnd]
    change P.T (axis i (a i)) (P.T _ x) = _
    rw [← P.mul]
    congr 1
    ext j
    by_cases hji : j = i <;> simp [axis, hji, hne]

theorem joint_coordinates (a : Fin k → G) (x : X) :
    P.coordinates.joint.T a x = P.T a x := by
  change P.coordinates.combine (List.finRange k) a x = _
  rw [P.combine_coordinates _ (List.nodup_finRange k)]
  simp [List.mem_finRange]


/-- Reverse the tuple of coordinate actions. -/
def reordered : PSystem k G X where
  μ := P.μ
  prob := P.prob
  T := fun a => P.T (a ∘ Fin.rev)
  one := P.one
  mul := fun a b => P.mul (a ∘ Fin.rev) (b ∘ Fin.rev)
  mp := fun a => P.mp (a ∘ Fin.rev)

private theorem suffix_identity (j : Fin (k+1)) (g : G) :
    prefixMap j g⁻¹ * (fun _ : Fin k => g) = prefixMap j.rev g ∘ Fin.rev := by
  funext i
  simp only [Pi.mul_apply, prefixMap, Function.comp_apply, Fin.val_rev]
  by_cases h : i.val < j.val
  · rw [ite_eq_left h, ite_eq_right (by omega), inv_mul_cancel]
  · rw [ite_eq_right h, ite_eq_left (by omega), one_mul]

theorem corr_reordered {A : Set X} (hA : MeasurableSet A) (g : G) :
    P.corr A g⁻¹ = P.reordered.corr A g := by
  have he : P.T (fun _ : Fin k => g) ⁻¹' P.corner A g⁻¹ = P.reordered.corner A g := by
    ext x
    change (∀ j, P.T (prefixMap j g⁻¹) (P.T (fun _ => g) x) ∈ A) ↔
      ∀ j, P.T (prefixMap j g ∘ Fin.rev) x ∈ A
    simp only [← P.mul, suffix_identity]
    exact ⟨fun h j => by simpa using h j.rev, fun h j => h j.rev⟩
  have hm := (P.mp (fun _ => g)).measureReal_preimage
    (P.measurableSet_corner hA g⁻¹).nullMeasurableSet
  rw [he] at hm
  exact hm.symm

/-- The direct-image convention from the abstract. -/
theorem direct_image_corr {A : Set X} (hA : MeasurableSet A) (g : G) :
    P.μ.real (⋂ j : Fin (k+1), P.T (prefixMap j g) '' A) = P.reordered.corr A g := by
  have he (j : Fin (k+1)) : P.T (prefixMap j g) '' A = P.T (prefixMap j g⁻¹) ⁻¹' A := by
    have hgi (a : G) : prefixMap j a⁻¹ * prefixMap j a = 1 := by
      ext i
      by_cases hij : i.val < j.val <;> simp [prefixMap, hij]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_preimage, ← P.mul, hgi, P.one]
      exact hy
    · intro hx
      refine ⟨P.T (prefixMap j g⁻¹) x, hx, ?_⟩
      have hinv := hgi g⁻¹
      rw [inv_inv] at hinv
      rw [← P.mul, hinv, P.one]
  simp_rw [he]
  rw [← P.corr_reordered hA, corr, corner, ofPred_forall]
  rfl

end PSystem
end Szemeredi
end
end

/-! ## Results -/

/-! # Exact reduction, one-action theorem and combinatorial consequences -/

section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Szemeredi
universe u v
variable {k : ℕ}

theorem orbit_laws (k : ℕ) : CorrelationLaws.{u,v} k :=
  fun _ _ _ _ _ P A hA => P.invariant_orbit_law A hA

/-- Full mixed conclusion from the idempotent assertion on one binary shift. -/
theorem mixed_of_idempotent (hi : IdempotentRecurrence k) (δ : ℝ) (hd : 0 < δ) :
    UniformMixed.{u,v} k δ :=
  mixed_reduction hi (orbit_laws k) δ hd

/-- No recurrence hypothesis in the one-action theorem. -/
theorem mixed_one (δ : ℝ) (hd : 0 < δ) : UniformMixed.{u,v} 1 δ :=
  mixed_of_idempotent idempotentRecurrence_one δ hd

attribute [local instance] Ultrafilter.mul

theorem idempotent_of_mixed (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → UniformMixed.{0,0} k δ) :
    IdempotentRecurrence k := by
  intro μ hi hm p hp
  let P := symbolicSystem hi
  let A := mainEvent k
  obtain ⟨r,ε,η,R,Q,γ,_,hε,_,_,hr⟩ := h _ hm measureReal_le_one
  have hip : IPstar r (above (P.corr A) ε) :=
    (hr Gamma (ShiftSpace k) P A (isClopen_mainEvent k).isClosed.measurableSet le_rfl).1
  obtain ⟨c, hc⟩ := P.limit_event (P.corner A) p
  change Tendsto (P.corr A) p (𝓝 c) at hc
  have ev : ∀ᶠ g in (p : Filter Gamma), ε < P.corr A g := hip.mem_idempotent p hp
  have hle : ε ≤ c := ge_of_tendsto hc (ev.mono fun _ hx => hx.le)
  have he : P.corr A = fun g => (μ : Measure (ShiftSpace k)).real (cornerEvent k g) := by
    funext g
    rw [PSystem.corr,show P.corner A g = cornerEvent k g from symbolic_corner hi g]
    rfl
  rw [he] at hc
  exact ⟨c,hε.trans_le hle,hc⟩

/-- The only unproved input in the arbitrary-length reduction is also necessary.
The statement uses ordinary small types in the reverse implication. -/
theorem mixed_iff_idempotent (k : ℕ) :
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 → UniformMixed.{0,0} k δ) ↔ IdempotentRecurrence k :=
  ⟨idempotent_of_mixed,fun hi δ hd _ => mixed_of_idempotent hi δ hd⟩

def UniformCorners (k : ℕ) (δ : ℝ) : Prop :=
  ∃ (r : ℕ) (ε η : ℝ) (R Q : ℕ → ℕ) (γ : ℕ → ℝ),
    0 < r ∧ 0 < ε ∧ 0 < η ∧ (∀ s, s ≤ R s ∧ 0 < Q s ∧ 0 < γ s) ∧
    ∀ (G : Type u) [Group G] [Countable G] (B : Set (Fin k → G)), δ ≤ dmp B →
      Rich r η R Q γ (cornerParameters B ε) ∧ Rich r η R Q γ (cornerParameters B 0)

theorem corners_of_mixed {δ : ℝ} (h : UniformMixed.{u,u} k δ) : UniformCorners.{u} k δ := by
  obtain ⟨r,ε,η,R,Q,γ,hr,hε,hη,hγ,hR⟩ := h
  refine ⟨r,ε,η,R,Q,γ,hr,hε,hη,hγ,?_⟩
  intro G _ _ B hB
  exact corners (r := r) (η := η) (R := R) (Q := Q) (γ := γ) (hR G) hε B hB

theorem corners_one (δ : ℝ) (hd : 0 < δ) : UniformCorners.{u} 1 δ :=
  corners_of_mixed (mixed_one δ hd)

variable {G : Type u} [Group G] {N : Set G} {r q s : ℕ} {γ : ℝ}

/-- Products are read from the end of the input list. -/
def DecreasingIP (r : ℕ) (N : Set G) : Prop :=
  ∀ l : List G, l.length = r → ∃ x ∈ FP l.reverse, x ∈ N

theorem IPstar.decreasing (h : IPstar r N) : DecreasingIP r N :=
  fun l hl => h l.reverse (by simpa only [List.length_reverse] using hl)

def DecreasingMixed (s r q : ℕ) (γ : ℝ) (N : Set G) : Prop :=
  ∀ l : List G, l.length = r → ∃ h : List G,
    Blocks l.reverse h ∧ h.length = s ∧ (↑(fullFP h) : Set G) ⊆ N ∧
    DecreasingIP q (common N (fullFP h)) ∧ γ ≤ dmp (common N (fullFP h))

theorem Mixed.decreasing (h : Mixed s r q γ N) : DecreasingMixed s r q γ N := by
  intro l hl
  obtain ⟨t,hb,ht,hs,hi,hd⟩ := h l.reverse (by simpa using hl)
  exact ⟨t,hb,ht,hs,hi.decreasing,hd⟩

end Szemeredi
end
end

/-! ## Threshold -/

/-! # Fixed thresholds and an unconditional all-length density range -/
section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Szemeredi
universe u v
attribute [local instance] Ultrafilter.mul
variable {k : ℕ} {δ b : ℝ}

/-- A fixed return on the increasing words alone gives a larger uniform
threshold and therefore a positive density at the originally specified b. -/
theorem densityRankAt (h : WordReturn k δ b) :
    ∃ r : ℕ, 0 < r ∧ ∀ (G : Type u) [Group G] [Countable G]
      (X : Type v) [MeasurableSpace X] (P : PSystem k G X) (A : Set X),
      MeasurableSet A → δ ≤ P.μ.real A →
      IPstar r (above (P.corr A) b) ∧ lower r ≤ dmp (above (P.corr A) b) := by
  obtain ⟨r,hr,t,ht,hu⟩ := uniformIPAt.{u,v} h
  refine ⟨r,hr,?_⟩
  intro G _ _ X _ P A hA hm
  have hi : IPstar r (above (P.corr A) t) := hu G X P A hA hm
  refine ⟨hi.mono (above_anti _ ht.le),?_⟩
  have hd := density_common (show HasOrbitLaw (P.corr A) from P.invariant_orbit_law A hA)
    {1} hr ht (by rwa [common_one])
  rwa [common_one] at hd

def pairLower (k : ℕ) (d : ℝ) : ℝ := d - k*(d - d^2)

theorem pairLower_mono {d : ℝ} (hd : δ ≤ d) (hδ : 0 ≤ δ)
    (hn : (k:ℝ)*(1-δ) ≤ 1) : pairLower k δ ≤ pairLower k d := by
  have h (t : ℝ) : pairLower k t = t * (1 - k*(1-t)) := by unfold pairLower; ring
  rw [h,h]
  exact mul_le_mul hd (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hd _) (Nat.cast_nonneg _)) _) (sub_nonneg.mpr hn) (hδ.trans hd)

/-- A quantitative specialization of the word return criterion. -/
theorem wordReturn_of_limit {L : ℝ} (hb : b < L)
    (h : ∀ (μ : ProbabilityMeasure (ShiftSpace k)), ShiftInvariant μ →
      δ ≤ (μ : Measure _).real (mainEvent k) → ∀ p : Ultrafilter Gamma, p*p = p →
      ∃ c : ℝ, L ≤ c ∧ Tendsto
        (fun g => (μ : Measure _).real (cornerEvent k g)) p (𝓝 c)) :
    WordReturn k δ b := by
  intro μ hi hm
  obtain ⟨p,hp,hw⟩ := Hindman.exists_idempotent_ultrafilter_le_FP
    (FreeGroup.of : Stream' Gamma)
  obtain ⟨c,hc,ht⟩ := h μ hi hm p hp
  obtain ⟨g,hg,he⟩ := (hw.and (ht.eventually (lt_mem_nhds (hb.trans_le hc)))).exists
  obtain ⟨n,l,hl,hn,hp'⟩ := finite_word_of_stream hg
  change (l.map FreeGroup.of).prod = g at hp'
  exact ⟨n,l,hl,hn,by rw [hp']; exact he⟩

theorem highDensityWord (hδ : 0 ≤ δ) (hn : (k:ℝ)*(1-δ) ≤ 1)
    (hb : b < pairLower k δ) : WordReturn k δ b := by
  apply wordReturn_of_limit hb
  intro μ hi hm p hp
  obtain ⟨c,hc,ht⟩ := (symbolicSystem hi).idempotent_bound
    (isClopen_mainEvent k).isClosed.measurableSet p hp
  refine ⟨c,(pairLower_mono hm hδ hn).trans hc,?_⟩
  have he : (symbolicSystem hi).corr (mainEvent k) =
      fun g => (μ : Measure _).real (cornerEvent k g) := by
    funext g
    rw [PSystem.corr,symbolic_corner]
    rfl
  rwa [he] at ht

/-- Full IP rank and density at every strict threshold below δ² when k=1. -/
theorem sharp_one (hδ : 0 < δ) (hb : b < δ^2) :
    ∃ r : ℕ, 0 < r ∧ ∀ (G : Type u) [Group G] [Countable G]
      (X : Type v) [MeasurableSpace X] (P : PSystem 1 G X) (A : Set X),
      MeasurableSet A → δ ≤ P.μ.real A →
      IPstar r (above (P.corr A) b) ∧ lower r ≤ dmp (above (P.corr A) b) := by
  apply densityRankAt
  apply highDensityWord hδ.le
  · simp [hδ.le]
  · simpa [pairLower] using hb

/-- The one-sequence condition for every positive mass lower bound suffices
for the mixed property, including a common threshold for all block orders. -/
theorem mixed_of_words (h : ∀ δ : ℝ, 0 < δ → WordReturn k δ 0)
    (δ : ℝ) (hδ : 0 < δ) : UniformMixed.{u,v} k δ := by
  exact mixed_reduction_words h (orbit_laws k) δ hδ

theorem words_iff_mixed (k : ℕ) :
    (∀ δ : ℝ, 0 < δ → WordReturn k δ 0) ↔
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 → UniformMixed.{0,0} k δ) := by
  refine ⟨fun h δ hd _ => mixed_of_words h δ hd, ?_⟩
  intro h δ hd μ hi hm
  exact symbolic_return (idempotent_of_mixed h) μ hi (hd.trans_le hm)

end Szemeredi
end
end

/-! ## Density -/

/-! # Maximality, normalization and translation of measure-preserving density -/

section
noncomputable section
open Set MeasureTheory Filter
namespace Szemeredi
variable {S : Type*} [Monoid S] [Countable S]

/-- Proposition 2.3. The compatibility test is needed only for patterns
whose event has positive measure. -/
theorem maximality {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : S → X → X) (h1 : ∀ x, T 1 x = x) (hm : ∀ s t x, T (s*t) x = T s (T t x))
    (mp : ∀ s, MeasurePreserving (T s) μ μ) {A : Set X} (hA : MeasurableSet A)
    {B : Set S} (hc : ∀ F : Finset S, F.Nonempty →
       0 < μ.real (⋂ s ∈ F, T s ⁻¹' A) → ∃ t, ∀ s ∈ F, s * t ∈ B) :
    μ.real A ≤ dmp B := by
  classical
  let I := {F : Finset S // ¬ ∃ t, ∀ a ∈ F, a * t ∈ B}
  let bad (i : I) := ⋂ s ∈ i.val, T s ⁻¹' A
  have hbad (i : I) : μ (bad i) = 0 := by
    have hn : i.val.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
      intro h
      exact i.property ⟨1, by simp [h]⟩)
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    exact le_antisymm (le_of_not_gt fun h => i.property (hc i.val hn h)) measureReal_nonneg
  let good := (⋃ i, bad i)ᶜ
  have hgood : MeasurableSet good :=
    (MeasurableSet.iUnion fun i => MeasurableSet.biInter i.val.countable_toSet
      fun s _ => (mp s).measurable hA).compl
  have hg : ∀ᵐ x ∂μ, x ∈ good := by
    rw [ae_iff]
    change μ goodᶜ = 0
    rw [show goodᶜ = ⋃ i, bad i from compl_compl _]
    exact measure_iUnion_null hbad
  let f (x : X) : hull B := by
    by_cases hx : x ∈ good
    · exact ⟨fun s => A.boolIndicator (T s x), by
        intro F hF
        by_contra hn
        exact hx (mem_iUnion.mpr ⟨⟨F, hn⟩,
          mem_iInter₂.mpr fun s hs => (A.mem_iff_boolIndicator _).mpr (hF s hs)⟩)⟩
    · exact emptyPoint B
  have f_eq (x : X) (hx : x ∈ good) : (f x).val = fun s => A.boolIndicator (T s x) := by
    simp only [f,dite_eq_left hx]
  have hf : Measurable f := by
    have hval : (fun x => (f x).val) = good.piecewise
        (fun x s => A.boolIndicator (T s x)) (fun _ => (emptyPoint B).val) := by
      funext x
      by_cases hx : x ∈ good <;> simp [f, hx]
    have hv : Measurable (fun x => (f x).val) := by
      rw [hval]
      exact Measurable.piecewise hgood (Measurable.of_eval fun s =>
        (bool_meas hA).comp (mp s).measurable) measurable_const
    exact hv.subtype_mk
  let ν := μ.toProbabilityMeasure.map f
  have hi : Invariant ν := by
    intro s
    have hcomm : shift B s ∘ f =ᵐ[μ] f ∘ T s := by
      filter_upwards [hg, (mp s).quasiMeasurePreserving.ae hg] with x hx hs
      apply Subtype.ext
      funext a
      change (f x).val (a * s) = (f (T s x)).val a
      simp only [f_eq x hx, f_eq _ hs, hm]
    have hs := (continuous_shift B s).measurable
    refine ⟨hs, ?_⟩
    change (μ.map f).map (shift B s) = μ.map f
    rw [Measure.map_map hs hf, Measure.map_congr hcomm, ← Measure.map_map hf (mp s).measurable,
      (mp s).map_eq]
  have hev : f ⁻¹' hit B =ᵐ[μ] A := by
    filter_upwards [hg] with x hx
    apply propext
    change (f x).val 1 = true ↔ x ∈ A
    simp only [f_eq x hx, h1]
    exact (A.mem_iff_boolIndicator x).symm
  refine le_trans ?_ (le_dmp ν hi)
  change _ ≤ (μ.map f).real (hit B)
  rw [← measureReal_congr hev, Measure.real, Measure.real,
    Measure.map_apply hf (hit_clopen B).isClosed.measurableSet]


theorem canonical {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : S → X → X) (h1 : ∀ x, T 1 x = x) (hm : ∀ s t x, T (s*t) x = T s (T t x))
    (mp : ∀ s, MeasurePreserving (T s) μ μ) {A : Set X} (hA : MeasurableSet A)
    (d : Set S → ℝ) (h0 : d ∅ = 0) {B : Set S} (hB : d B ≤ μ.real A)
    (hc : ∀ F : Finset S, F.Nonempty → μ.real (⋂ s ∈ F, T s ⁻¹' A) ≤
      d {t | ∀ s ∈ F, s*t ∈ B}) : d B ≤ dmp B := by
  refine hB.trans (maximality μ T h1 hm mp hA ?_)
  intro F hf hp
  by_contra h
  have he : {t | ∀ s ∈ F, s*t ∈ B} = ∅ := eq_empty_iff_forall_notMem.mpr
    fun t ht => h ⟨t,ht⟩
  have hd := hp.trans_le (hc F hf)
  rw [he, h0] at hd
  exact (lt_irrefl _) hd

theorem dmp_right (B : Set S) (s : S) : dmp B ≤ dmp ((· * s) '' B) := by
  obtain ⟨μ,hi,hm,_⟩ := attaining B
  rw [← hm]
  apply name_bound (μ : Measure (hull B)) (shift B) (shift_one B) (shift_mul B) hi
    (hit_clopen B).isClosed.measurableSet
  intro x F hF
  obtain ⟨u,hu⟩ := x.property F (by
    intro a ha
    have hh := hF a ha
    change x.val (1 * a) = true at hh
    rwa [one_mul] at hh)
  exact ⟨u*s,fun a ha => ⟨a*u,hu a ha,mul_assoc a u s⟩⟩

theorem dmp_left (B : Set S) (s : S) : dmp B ≤ dmp ((s * ·) ⁻¹' B) := by
  obtain ⟨μ,hi,hm,_⟩ := attaining B
  have h := pattern_bound μ hi (fun _ : Unit => s) Finset.univ
  simp only [Finset.mem_univ, iInter_const, forall_const] at h
  have he := (hi s).measureReal_preimage (hit_clopen B).isClosed.measurableSet.nullMeasurableSet
  rw [he,hm] at h
  exact h

theorem dmp_right_unit (B : Set S) (s : Sˣ) :
    dmp ((· * (s : S)) '' B) = dmp B := by
  refine le_antisymm ((dmp_right _ (↑s⁻¹ : S)).trans (dmp_mono ?_)) (dmp_right _ _)
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  simpa [mul_assoc] using hx

theorem dmp_left_unit (B : Set S) (s : Sˣ) :
    dmp (((s : S) * ·) ⁻¹' B) = dmp B := by
  refine le_antisymm ((dmp_left _ (↑s⁻¹ : S)).trans (dmp_mono ?_)) (dmp_left _ _)
  intro x hx
  simpa [← mul_assoc] using hx


@[simp] theorem dmp_empty : dmp (∅ : Set S) = 0 := by
  obtain ⟨μ,_,hm,_⟩ := attaining (∅ : Set S)
  have h : hit (∅ : Set S) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨u,hu⟩ := x.property {1} (by simpa using (show x.val 1 = true from hx))
    exact hu 1 (by simp)
  rw [← hm, h, measureReal_empty]

def RightThick (B : Set S) : Prop :=
  ∀ F : Finset S, ∃ t, ∀ a ∈ F, a*t ∈ B

theorem dmp_one_iff (B : Set S) : dmp B = 1 ↔ RightThick B := by
  constructor
  · intro h
    obtain ⟨μ,hi,hm,_⟩ := attaining B
    have he : ∀ᵐ x ∂(μ : Measure (hull B)), ∀ s : S, x.val s = true := by
      apply ae_all_iff.mpr
      intro s
      have hv := (marginal hi s).trans (hm.trans h)
      have hs : MeasurableSet {x : hull B | x.val s = true} :=
        ((isClopen_discrete ({true} : Set Bool)).preimage
          ((continuous_apply s).comp continuous_subtype_val)).isClosed.measurableSet
      have hu := measureReal_add_measureReal_compl (μ := (μ : Measure (hull B))) hs
      rw [hv, probReal_univ, add_eq_left] at hu
      exact ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hu)
    obtain ⟨x,hx⟩ := he.exists
    exact fun F => x.property F fun a _ => hx a
  · intro ht
    let μ := Measure.dirac ()
    have hu : μ.real (univ : Set Unit) = 1 := probReal_univ
    refine le_antisymm (dmp_le_one B) (hu.ge.trans ?_)
    exact name_bound μ (fun _ => id) (fun _ => rfl) (fun _ _ _ => rfl)
      (fun _ => MeasurePreserving.id _) MeasurableSet.univ (fun _ F _ => ht F)

@[simp] theorem dmp_univ : dmp (univ : Set S) = 1 :=
  (dmp_one_iff _).mpr fun _ => ⟨1, fun _ _ => trivial⟩

end Szemeredi
end
end

/-! ## Strict -/

/-! # Strictness of the mixed property
An alternative realization of Example 3.4 on the additive group of integer triples.
Write C for the positive part of the graph z = x*y. Sums of two points
of C lie strictly below this graph. The x-axis supplies the first test list
and lines of slope x in the yz-plane supply the second lists.
-/
section
noncomputable section
open Set
namespace Szemeredi.Strict

abbrev Z3 := Multiplicative (ℤ × ℤ × ℤ)
instance z3_countable : Countable Z3 := inferInstanceAs (Countable (ℤ × ℤ × ℤ))
def pt (a b c : ℤ) : Z3 := Multiplicative.ofAdd (a,b,c)
def C : Set Z3 := {x | 0 < x.toAdd.1 ∧ 0 < x.toAdd.2.1 ∧
  x.toAdd.2.2 = x.toAdd.1 * x.toAdd.2.1}

theorem sum_free (x y : Z3) (hx : x ∈ C) (hy : y ∈ C) : x * y ∉ C := by
  obtain ⟨a,b,c⟩ := hx
  obtain ⟨d,e,f⟩ := hy
  intro h
  have he : x.toAdd.2.2 + y.toAdd.2.2 =
      (x.toAdd.1 + y.toAdd.1) * (x.toAdd.2.1 + y.toAdd.2.1) := h.2.2
  nlinarith [mul_pos a e, mul_pos d b]

theorem two : IPstar 2 Cᶜ := by
  rintro (_|⟨a,(_|⟨b,(_|⟨x,l⟩)⟩)⟩) hl <;> simp at hl
  by_cases ha : a ∈ C
  · by_cases hb : b ∈ C
    · exact ⟨a*b,⟨[a,b],List.Sublist.refl _,by simp,by simp⟩,sum_free a b ha hb⟩
    · exact ⟨b,⟨[b],List.sublist_cons_self _ _,by simp,by simp⟩,hb⟩
  · exact ⟨a,⟨[a], (List.nil_sublist _).cons_cons _, by simp,by simp⟩,ha⟩

theorem thick : dmp Cᶜ = 1 := by
  rw [dmp_one_iff]
  intro F
  obtain ⟨n,hn⟩ := (F.finite_toSet.image (fun x : Z3 => x.toAdd.1)).bddAbove
  refine ⟨pt (-n) 0 0, fun x hx hc => ?_⟩
  have hle : x.toAdd.1 ≤ n := hn ⟨x,hx,rfl⟩
  have hlt : 0 < x.toAdd.1 + -n := hc.1
  omega

theorem product_axis {x : Z3} (l : List Z3)
    (h : ∀ y ∈ l, y = x) : l.prod = x ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, List.length_cons, pow_succ', h a (by simp),
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem linear (x y z : ℤ) (n : ℕ) :
    (pt x y z)^n = pt (n*x) (n*y) (n*z) := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [pow_succ,ih]
    simp only [Nat.cast_succ,add_mul,one_mul]
    rfl

theorem not_mixed (r q : ℕ) (γ : ℝ) : ¬ Mixed 1 r q γ Cᶜ := by
  intro hm
  obtain ⟨h,⟨T,hs,hn,he⟩,hh,_,hi,_⟩ :=
    hm (List.replicate r (pt 1 0 0)) (List.length_replicate ..)
  subst h
  rw [List.length_map] at hh
  obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp hh
  have ht : t ≠ [] := hn t (by simp)
  have ht' : t.prod = pt t.length 0 0 := by
    rw [product_axis (x := pt 1 0 0) t (by
      intro y hy
      exact (List.mem_replicate.mp (hs.subset (by simpa using hy : y ∈ [t].flatten))).2),
      linear]
    simp
  obtain ⟨g,⟨l,hl,hne,rfl⟩,hg⟩ :=
    hi (List.replicate q (pt 0 1 t.length)) (List.length_replicate ..)
  have he' : t.prod ∈ fullFP ([t].map List.prod) :=
    mem_fullFP.mpr (Or.inr ⟨[t.prod],List.Sublist.refl _,by simp,by simp⟩)
  have hh' := hg _ he'
  rw [ht', product_axis (x := pt 0 1 t.length) l
    (fun y hy => (List.mem_replicate.mp (hl.subset hy)).2), linear] at hh'
  apply hh'
  change 0 < (t.length : ℤ) + l.length * 0 ∧ 0 < (0 : ℤ) + l.length * 1 ∧
    (0 : ℤ) + l.length * t.length = (t.length + (l.length : ℤ)*0) * (0 + (l.length : ℤ)*1)
  simp only [mul_zero,add_zero,zero_add,mul_one]
  exact ⟨Int.natCast_pos.mpr (List.length_pos_iff.mpr ht),
    Int.natCast_pos.mpr (List.length_pos_iff.mpr hne),mul_comm _ _⟩

theorem strictness : ∃ N : Set Z3, IPstar 2 N ∧ dmp N = 1 ∧
    ∀ r q : ℕ, ∀ γ : ℝ, ¬ Mixed 1 r q γ N :=
  ⟨Cᶜ, two, thick, not_mixed⟩

end Szemeredi.Strict
end
end

/-! ## Amenable -/

section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology BoundedContinuousFunction CompactlySupported
namespace Szemeredi
namespace Amenable
variable {S : Type*} [Monoid S] [TopologicalSpace S] [DiscreteTopology S]

/-- On the discrete monoid the bounded continuous functions are precisely
the bounded functions. -/
def tr (a : S) (f : S →ᵇ ℝ) : S →ᵇ ℝ :=
  f.compContinuous ⟨fun t => a * t, continuous_of_discreteTopology⟩

theorem tr_apply (a : S) (f : S →ᵇ ℝ) (t : S) : tr a f t = f (a * t) := rfl

structure Mean (S : Type*) [TopologicalSpace S] where
  M : (S →ᵇ ℝ) →ₗ[ℝ] ℝ
  normed : M 1 = 1
  mono : ∀ f g, (∀ x, f x ≤ g x) → M f ≤ M g

/-- A positive normalized left invariant linear functional. -/
structure LeftMean (S : Type*) [Monoid S] [TopologicalSpace S] [DiscreteTopology S]
    extends Mean S where
  left : ∀ a f, M (tr a f) = M f

def ind (B : Set S) : S →ᵇ ℝ := by
  classical
  exact BoundedContinuousFunction.mkOfDiscrete (B.indicator 1) 1 (by
    intro x y
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp [hx,hy])

omit [Monoid S] in
theorem ind_apply (B : Set S) (s : S) : ind B s = B.indicator (1 : S → ℝ) s := rfl

def upperBanach (B : Set S) : ℝ :=
  sSup (Set.range fun m : LeftMean S => m.M (ind B))

theorem le_upperBanach (m : LeftMean S) (B : Set S) : m.M (ind B) ≤ upperBanach B := by
  refine le_csSup ⟨1,?_⟩ (mem_range_self m)
  rintro _ ⟨n,rfl⟩
  exact (n.mono _ 1 (by
    intro x
    by_cases hx : x ∈ B <;> simp [ind_apply,hx])).trans n.normed.le

omit [TopologicalSpace S] [DiscreteTopology S] in
def point (B : Set S) : hull B :=
  ⟨B.boolIndicator,fun F hF =>
    ⟨1, fun a ha => by rw [mul_one]; exact (B.mem_iff_boolIndicator a).mpr (hF a ha)⟩⟩

/-- Pull a continuous function on the hull back to the orbit of B. -/
def sample (B : Set S) (f : hull B →C_c ℝ) : S →ᵇ ℝ :=
  (BoundedContinuousFunction.mkOfCompact f.toContinuousMap).compContinuous
    ⟨fun a => shift B a (point B),continuous_of_discreteTopology⟩

theorem sample_apply (B : Set S) (f : hull B →C_c ℝ) (a : S) :
    sample B f a = f (shift B a (point B)) := rfl

def hullFunctional (m : LeftMean S) (B : Set S) : (hull B →C_c ℝ) →ₚ[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun f => m.M (sample B f)
      map_add' := fun f g => by
        rw [← map_add]
        rfl
      map_smul' := fun c f => by
        simp only [RingHom.id_apply]
        rw [← map_smul]
        rfl }
  monotone' := fun _ _ h => m.mono _ _ fun s => h (shift B s (point B))

variable [Countable S]

/-- Riesz representation on the compact hull sends a left invariant mean
to an invariant probability with exactly its original mass on B. -/
theorem leftMean_le_dmp (m : LeftMean S) (B : Set S) : m.M (ind B) ≤ dmp B := by
  let μ := RealRMK.rieszMeasure (hullFunctional m B)
  have hint (f : hull B → ℝ) (hf : Continuous f) :
      (∫ x, f x ∂μ) = m.M (sample B ⟨⟨f,hf⟩, HasCompactSupport.of_compactSpace f⟩) :=
    RealRMK.integral_rieszMeasure (hullFunctional m B)
      ⟨⟨f,hf⟩, HasCompactSupport.of_compactSpace f⟩
  have hμ : IsProbabilityMeasure μ := by
    rw [isProbabilityMeasure_iff_real]
    have h := hint (fun _ => 1) continuous_const
    rw [integral_const, smul_eq_mul, mul_one] at h
    exact h.trans m.normed
  let ν : ProbabilityMeasure (hull B) := ⟨μ,hμ⟩
  have hi : Invariant ν := by
    intro a
    have hh := continuous_shift B a
    refine ⟨hh.measurable,?_⟩
    change μ.map (shift B a) = μ
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    have hf : Continuous (⇑f) := f.toContinuousMap.continuous
    rw [integral_map (f := ⇑f) hh.measurable.aemeasurable hf.aestronglyMeasurable]
    rw [hint (fun x => f (shift B a x)) (hf.comp hh),hint (⇑f) hf]
    refine Eq.trans ?_ (m.left a (sample B f))
    apply congrArg m.M
    ext t
    change f (shift B a (shift B t (point B))) = f (shift B (a * t) (point B))
    rw [shift_mul]
  have hm : (ν : Measure (hull B)).real (hit B) = m.M (ind B) := by
    change μ.real (hit B) = _
    rw [← integral_indicator_one (hit_clopen B).isClosed.measurableSet,
      hint ((hit B).indicator 1) ((hit_clopen B).continuous_indicator continuous_const)]
    apply congrArg m.M
    ext t
    rw [sample_apply,ind_apply]
    have he : shift B t (point B) ∈ hit B ↔ t ∈ B := by
      change B.boolIndicator (1*t) = true ↔ _
      rw [one_mul]
      exact (B.mem_iff_boolIndicator t).symm
    change (hit B).indicator (1 : hull B → ℝ) (shift B t (point B)) = _
    by_cases ht : t ∈ B
    · simp [ht,he.mpr ht]
    · simp [ht,mt he.mp ht]
  exact hm.ge.trans (le_dmp ν hi)

omit [Countable S] [Monoid S] [DiscreteTopology S] in
theorem Mean.const_value (m : Mean S) (d : ℝ) : m.M (BoundedContinuousFunction.const S d) = d := by
  have h : BoundedContinuousFunction.const S d = d • (1 : S →ᵇ ℝ) := by
    ext
    simp
  rw [h,map_smul,smul_eq_mul,m.normed,mul_one]

omit [Countable S] [Monoid S] [DiscreteTopology S] in
theorem Mean.bound (m : Mean S) (f : S →ᵇ ℝ) : |m.M f| ≤ ‖f‖ := by
  have h (x : S) : |f x| ≤ ‖f‖ := by
    simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x
  apply abs_le.mpr
  exact ⟨(m.const_value (-‖f‖)).ge.trans (m.mono _ _ fun x => (abs_le.mp (h x)).1),
    (m.mono _ _ fun x => (abs_le.mp (h x)).2).trans (m.const_value ‖f‖).le⟩

/-- Average the right-hand variable first, then use the left invariant mean.
The resulting functional is left invariant even when the inner one is not. -/
def smooth (q : Mean S) (f : S →ᵇ ℝ) : S →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfDiscrete (fun a => q.M (tr a f)) (‖f‖+‖f‖) (by
    intro a b
    have h (u : S) : |q.M (tr u f)| ≤ ‖f‖ := by
      have he (x : S) : |tr u f x| ≤ ‖f‖ := by
        simpa only [Real.norm_eq_abs, tr_apply] using f.norm_coe_le_norm (u*x)
      exact abs_le.mpr ⟨(q.const_value (-‖f‖)).ge.trans
        (q.mono _ _ fun x => (abs_le.mp (he x)).1),
        (q.mono _ _ fun x => (abs_le.mp (he x)).2).trans (q.const_value ‖f‖).le⟩
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (add_le_add (h a) (h b)))

omit [Countable S] in
theorem smooth_apply (q : Mean S) (f : S →ᵇ ℝ) (a : S) :
    smooth q f a = q.M (tr a f) := rfl

def convolve (m : LeftMean S) (q : Mean S) : LeftMean S where
  M :=
    { toFun := fun f => m.M (smooth q f)
      map_add' := by
        intro f g
        rw [← map_add]
        apply congrArg m.M
        ext a
        change q.M (tr a (f + g)) = q.M (tr a f) + q.M (tr a g)
        rw [← map_add]
        rfl
      map_smul' := by
        intro d f
        simp only [RingHom.id_apply]
        rw [← map_smul]
        apply congrArg m.M
        ext a
        change q.M (tr a (d • f)) = d • q.M (tr a f)
        rw [← map_smul]
        rfl }
  normed := by
    have h : smooth q 1 = 1 := by
      ext a
      exact q.normed
    exact (congrArg m.M h).trans m.normed
  mono := fun _ _ h => m.mono _ _ fun a => q.mono _ _ fun t => h (a*t)
  left := fun a f => by
    refine Eq.trans ?_ (m.left a (smooth q f))
    apply congrArg m.M
    ext t
    change q.M (tr t (tr a f)) = q.M (tr (a*t) f)
    apply congrArg q.M
    ext u
    simp only [tr_apply,mul_assoc]

omit [Monoid S] [Countable S] [DiscreteTopology S] in
theorem ultralimit_means {ι : Type*} (q : ι → Mean S) (p : Ultrafilter ι) :
    ∃ r : Mean S, ∀ f, Tendsto (fun i => (q i).M f) p (𝓝 (r.M f)) := by
  have h (f : S →ᵇ ℝ) : ∃ a, Tendsto (fun i => (q i).M f) p (𝓝 a) := by
    let g (i : ι) := (q i).M f
    have hb : (↑(p.map g) : Filter ℝ) ≤ 𝓟 (Icc (-‖f‖) ‖f‖) := by
      rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
      exact Eventually.of_forall fun i => abs_le.mp ((q i).bound f)
    obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds _ hb
    rw [Ultrafilter.coe_map] at ha
    exact ⟨a,ha⟩
  choose L hL using h
  let r : Mean S := {
    M :=
      { toFun := L
        map_add' := fun f g =>
          tendsto_nhds_unique_of_eventuallyEq (hL _) ((hL f).add (hL g))
            (Eventually.of_forall fun i => map_add (q i).M f g)
        map_smul' := fun c f =>
          tendsto_nhds_unique_of_eventuallyEq (hL _) (tendsto_const_nhds.smul (hL f))
            (Eventually.of_forall fun i => map_smul (q i).M c f) }
    normed := tendsto_nhds_unique_of_eventuallyEq (hL _) tendsto_const_nhds
      (Eventually.of_forall fun i => (q i).normed)
    mono := fun f g hfg =>
      le_of_tendsto_of_tendsto' (hL f) (hL g) fun i => (q i).mono _ _ hfg }
  exact ⟨r,hL⟩

omit [Countable S] [DiscreteTopology S] in
/-- Pick a witness for a finite list of coordinates. It depends only on the
finite restriction of the binary configuration, so is continuous. -/
theorem select_witness (B : Set S) (F : Finset S) :
    ∃ w : hull B → S, Continuous w ∧
      ∀ x, ∀ a ∈ F, x.val a = true → a * w x ∈ B := by
  classical
  let π (x : hull B) : ↥F → Bool := fun a => x.val a.val
  have hπ : Continuous π := continuous_pi fun a =>
    (continuous_apply a.val).comp continuous_subtype_val
  have good (v : ↥F → Bool) : ∃ t : S, ∀ x, π x = v →
      ∀ a ∈ F, x.val a = true → a*t ∈ B := by
    by_cases hv : v ∈ Set.range π
    · obtain ⟨y,rfl⟩ := hv
      obtain ⟨t,ht⟩ := y.property (F.filter fun a => y.val a = true)
        (fun _ ha => (Finset.mem_filter.mp ha).2)
      refine ⟨t,fun x hx a ha hxa => ht _ (Finset.mem_filter.mpr ⟨ha,?_⟩)⟩
      exact (congrFun hx ⟨a,ha⟩).symm.trans hxa
    · exact ⟨1,fun x hx => (hv ⟨x,hx⟩).elim⟩
  choose w hw using good
  have hwc : Continuous w := continuous_of_discreteTopology
  exact ⟨w ∘ π,hwc.comp hπ,fun x => hw (π x) x rfl⟩

/-- Integrate a function on the monoid against a finite-window witness law. -/
theorem witness_mean {B : Set S} (μ : ProbabilityMeasure (hull B)) (hi : Invariant μ)
    (F : Finset S) :
    ∃ q : Mean S, ∀ a ∈ F, (μ : Measure (hull B)).real (hit B) ≤ q.M (tr a (ind B)) := by
  obtain ⟨w, hw, he⟩ := select_witness B F
  let ν : Measure (hull B) := μ
  have hint (f : S →ᵇ ℝ) : Integrable (fun x => f (w x)) ν :=
    (f.continuous.comp hw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let q : Mean S := {
    M :=
      { toFun := fun f => ∫ x, f (w x) ∂ν
        map_add' := fun f g => integral_add (hint f) (hint g)
        map_smul' := fun d f => integral_const_mul d (fun x => f (w x)) }
    normed := by
      change (∫ _ : hull B, (1 : ℝ) ∂ν) = 1
      rw [integral_const,probReal_univ,one_smul]
    mono := fun f g hfg => integral_mono (hint f) (hint g) (fun x => hfg (w x)) }
  refine ⟨q,?_⟩
  intro a ha
  have hset : MeasurableSet {x : hull B | x.val a = true} :=
    ((continuous_apply a).comp continuous_subtype_val).measurable (measurableSet_singleton _)
  rw [← marginal hi a, ← integral_indicator_one hset]
  apply integral_mono ((integrable_const (1 : ℝ)).indicator hset) (hint (tr a (ind B)))
  intro x
  change {x : hull B | x.val a = true}.indicator 1 x ≤ ind B (a * w x)
  by_cases hx : x.val a = true
  · simp [hx,ind_apply,he x a ha hx]
  · by_cases hax : a * w x ∈ B <;> simp [hx,ind_apply,hax]

/-- Uniform domination of all left-translate masses, without amenability. -/
theorem dominating_mean (B : Set S) :
    ∃ q : Mean S, ∀ a : S, dmp B ≤ q.M (tr a (ind B)) := by
  classical
  obtain ⟨μ,hi,he,_⟩ := attaining B
  choose q hq using witness_mean μ hi
  let p := Ultrafilter.of (atTop : Filter (Finset S))
  obtain ⟨r,hr⟩ := ultralimit_means q p
  refine ⟨r,fun a => ge_of_tendsto (hr _) ?_⟩
  have ha : ∀ᶠ F : Finset S in p, {a} ≤ F :=
    (eventually_ge_atTop {a}).filter_mono (Ultrafilter.of_le _)
  filter_upwards [ha] with F hF
  rw [← he]
  exact hq F a (hF (Finset.mem_singleton_self a))

/-- A witness mean followed by any left invariant mean lifts the maximizing
hull marginal to the monoid. This bypasses the choice of Reiter weights. -/
theorem optimal_leftMean (m : LeftMean S) (B : Set S) :
    ∃ m' : LeftMean S, m'.M (ind B) = dmp B := by
  obtain ⟨q,hq⟩ := dominating_mean B
  refine ⟨convolve m q,le_antisymm (leftMean_le_dmp _ _) ?_⟩
  exact (m.toMean.const_value (dmp B)).ge.trans (m.mono _ _ hq)

/-- Agreement with left upper Banach density, in the invariant-mean definition.
No cancellation is assumed. -/
theorem dmp_eq_upperBanach (ha : Nonempty (LeftMean S)) (B : Set S) :
    dmp B = upperBanach B := by
  obtain ⟨m⟩ := ha
  obtain ⟨m',hm'⟩ := optimal_leftMean m B
  refine le_antisymm (hm'.ge.trans (le_upperBanach m' B)) ?_
  apply csSup_le ⟨_,mem_range_self m⟩
  rintro _ ⟨n,rfl⟩
  exact leftMean_le_dmp n B

/-- The left amenable direction of the subadditivity dichotomy. -/
theorem dmp_subadditive (ha : Nonempty (LeftMean S)) (B D : Set S) :
    dmp (B ∪ D) ≤ dmp B + dmp D := by
  obtain ⟨m⟩ := ha
  obtain ⟨m',hm⟩ := optimal_leftMean m (B ∪ D)
  have h : m'.M (ind (B ∪ D)) ≤ m'.M (ind B + ind D) := by
    apply m'.mono
    intro s
    by_cases hs : s ∈ B <;> by_cases ht : s ∈ D <;>
      simp [ind_apply,hs,ht]
  rw [map_add,hm] at h
  exact h.trans (add_le_add (leftMean_le_dmp m' _) (leftMean_le_dmp m' _))

end Amenable
end Szemeredi
end
end

/-! ## NullCover -/

section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology BoundedContinuousFunction
namespace Szemeredi.Amenable
variable {S : Type*} [Monoid S] [TopologicalSpace S] [DiscreteTopology S]

/-!
# The two-syndetic null cover

This proof uses the support functions of the closed convex orbit hulls
of means. The support function is just the supremum over all translates
of a bounded observable. Minimizing these functions simultaneously
supplies the extremality property needed for nullity.
-/

/-- Composition of means, evaluated by first averaging the right variable. -/
def blend (m q : Mean S) : Mean S where
  M :=
    { toFun := fun f => m.M (smooth q f)
      map_add' := by
        intro f g
        rw [← map_add]
        apply congrArg m.M
        ext a
        change q.M (tr a (f + g)) = q.M (tr a f) + q.M (tr a g)
        rw [← map_add]
        rfl
      map_smul' := by
        intro d f
        simp only [RingHom.id_apply]
        rw [← map_smul]
        apply congrArg m.M
        ext a
        change q.M (tr a (d • f)) = d • q.M (tr a f)
        rw [← map_smul]
        rfl }
  normed := by
    have h : smooth q 1 = 1 := by
      ext a
      exact q.normed
    exact (congrArg m.M h).trans m.normed
  mono := fun _ _ h => m.mono _ _ fun a => q.mono _ _ fun t => h (a*t)

def supportValue (p : Mean S) (f : S →ᵇ ℝ) : ℝ :=
  sSup (range fun s => p.M (tr s f))

theorem le_supportValue (p : Mean S) (f : S →ᵇ ℝ) (s : S) :
    p.M (tr s f) ≤ supportValue p f := by
  refine le_csSup ⟨‖f‖,?_⟩ (mem_range_self s)
  rintro _ ⟨t,rfl⟩
  exact (le_abs_self _).trans ((p.bound _).trans (f.norm_compContinuous_le _))

theorem supportValue_le (p : Mean S) (f : S →ᵇ ℝ) {b : ℝ}
    (h : ∀ s, p.M (tr s f) ≤ b) : supportValue p f ≤ b := by
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨t,rfl⟩
  exact h t

theorem tr_tr (a b : S) (f : S →ᵇ ℝ) : tr b (tr a f) = tr (a*b) f := by
  ext x
  simp only [tr_apply,mul_assoc]

theorem blend_le (m p : Mean S) : supportValue (blend m p) ≤ supportValue p := by
  intro f
  apply supportValue_le
  intro a
  apply le_trans _ (m.const_value (supportValue p f)).le
  apply m.mono
  intro x
  change p.M (tr x (tr a f)) ≤ supportValue p f
  rw [tr_tr]
  exact le_supportValue _ _ _

/-- Zorn's lemma applied to the support functions of orbit hulls. The
limit of means along any descending chain supplies a lower bound. -/
theorem minimal_mean (S : Type*) [Monoid S] [TopologicalSpace S] [DiscreteTopology S] :
    ∃ p : Mean S, ∀ q : Mean S, supportValue p ≤ supportValue (blend q p) := by
  classical
  let m : Mean S := {
    M := (BoundedContinuousFunction.evalCLM ℝ (1 : S) (β := ℝ)).toLinearMap
    normed := rfl
    mono := fun _ _ h => h 1 }
  have h : ∃ v, Minimal (fun v => v ∈ Set.range (supportValue (S := S))) v := by
    apply zorn_ge₀
    intro C hC hc
    rcases C.eq_empty_or_nonempty with h0|h0
    · exact ⟨_,mem_range_self m,by simp [h0]⟩
    have : Nonempty C := h0.to_subtype
    have : IsCodirectedOrder C := ⟨directedOn_iff_directed.mp hc.directedOn⟩
    have hr (i : C) : ∃ q : Mean S, supportValue q = i.val := hC i.property
    choose q hq using hr
    let p := Ultrafilter.of (atBot : Filter C)
    obtain ⟨r,hl⟩ := ultralimit_means q p
    refine ⟨_,mem_range_self r,?_⟩
    intro v hv f
    apply supportValue_le
    intro a
    apply le_of_tendsto (hl _)
    have hle : ∀ᶠ i in p, i ≤ (⟨v,hv⟩ : C) :=
      (eventually_le_atBot _).filter_mono (Ultrafilter.of_le _)
    filter_upwards [hle] with i hi
    refine le_trans (le_supportValue (q i) f a) ?_
    rw [hq]
    exact hi f
  obtain ⟨v,⟨p,rfl⟩,hp⟩ := h
  exact ⟨p,fun q => hp (mem_range_self _) (blend_le q p)⟩

/-- A set on which the observable stays uniformly away from its supremum
has density zero. Averaging against a dominating mean would otherwise
strictly lower this one support value without raising any others. -/
theorem null_below [Countable S] (p : Mean S)
    (hp : ∀ q : Mean S, supportValue p ≤ supportValue (blend q p))
    (B : Set S) (f : S →ᵇ ℝ) (r : ℝ) (hr : r < supportValue p f)
    (hB : ∀ t ∈ B, p.M (tr t f) ≤ r) : dmp B = 0 := by
  obtain ⟨q,hq⟩ := dominating_mean B
  let v := supportValue p f
  have hv : v ≤ v - (v-r) * dmp B := by
    apply (hp q f).trans
    apply supportValue_le
    intro a
    let Z := BoundedContinuousFunction.const S v - (v-r) • tr a (ind B)
    have hle : (blend q p).M (tr a f) ≤ q.M Z := by
      apply q.mono
      intro x
      change p.M (tr x (tr a f)) ≤ v - (v-r) * tr a (ind B) x
      rw [tr_tr,tr_apply,ind_apply]
      by_cases h : a*x ∈ B
      · rw [indicator_of_mem h, Pi.one_apply,mul_one]
        linarith [hB _ h]
      · rw [indicator_of_notMem h,mul_zero,sub_zero]
        exact le_supportValue p f _
    refine hle.trans ?_
    unfold Z
    rw [map_sub,map_smul,q.const_value,smul_eq_mul]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hq a) (sub_nonneg.mpr hr.le)) v
  apply le_antisymm _ (dmp_nonneg B)
  exact le_of_mul_le_mul_left (by rw [mul_zero]; linarith) (sub_pos.mpr hr)

private theorem turn {c : ℕ → ℝ} (h0 : c 0 ≤ 0) (h1 : 0 < c 1) {M : ℝ}
    (hM : ∀ n, c n ≤ M) : ∃ n, c n + c (n+2) < 2 * c (n+1) := by
  by_contra! h
  have hi (n : ℕ) : c 1 ≤ c (n+1) - c n := by
    induction n with
    | zero => linarith
    | succ n ih => linarith [h n]
  have hg (n : ℕ) : (n+1 : ℕ) * c 1 ≤ c (n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast at *
      linarith [hi (n+1)]
  obtain ⟨n,hn⟩ := exists_nat_gt (M / c 1)
  have hgt := (div_lt_iff₀ h1).mp hn
  have hg' := hg n
  rw [Nat.cast_add,Nat.cast_one] at hg'
  linarith [hM (n+1)]

/-- A bounded nonconstant orbit has a translate that separates some
upper level set from itself. Apply discrete concavity to the maximal
increments of the orbit along powers of one monoid element. -/
theorem separated (p : Mean S) (a : S) (u : S →ᵇ ℝ) (hu : p.M (tr a u) < p.M u) :
    ∃ (f : S →ᵇ ℝ) (r : ℝ), r < supportValue p f ∧
      ∀ t : S, p.M (tr t f) + p.M (tr (a*t) f) ≤ 2*r := by
  let w (n : ℕ) := u - tr (a^n) u
  let c (n : ℕ) := supportValue p (w n)
  have he (n : ℕ) (x : S) :
      p.M (tr x (w n)) = p.M (tr x u) - p.M (tr (a^n*x) u) := by
    have hh : tr x (w n) = tr x u - tr x (tr (a^n) u) := rfl
    rw [hh,map_sub,tr_tr]
  have h0 : c 0 ≤ 0 := by
    apply supportValue_le
    intro x
    rw [he,pow_zero,one_mul,sub_self]
  have h1 : 0 < c 1 := by
    apply lt_of_lt_of_le _ (le_supportValue p _ 1)
    rw [he,pow_one,mul_one]
    have h : tr 1 u = u := by ext x; simp [tr_apply]
    rw [h]
    exact sub_pos.mpr hu
  have hM (n : ℕ) : c n ≤ ‖u‖ + ‖u‖ := by
    apply supportValue_le
    intro x
    rw [he]
    have hb (s : S) : |p.M (tr s u)| ≤ ‖u‖ :=
      (p.bound _).trans (u.norm_compContinuous_le _)
    linarith [(abs_le.mp (hb x)).2, (abs_le.mp (hb (a^n*x))).1]
  obtain ⟨n,hn⟩ := turn h0 h1 hM
  refine ⟨w (n+1),(c n + c (n+2))/2,?_,?_⟩
  · change _ < c (n+1)
    linarith
  · intro t
    have hL : p.M (tr (a*t) (w n)) ≤ c n := le_supportValue p _ _
    have hR : p.M (tr t (w (n+2))) ≤ c (n+2) := le_supportValue p _ _
    rw [he,← mul_assoc,← pow_succ] at hL
    rw [he] at hR
    rw [he,he,← mul_assoc,← pow_succ]
    linarith

variable [Countable S]

/-- A non-left-amenable monoid has a left two-syndetic null set whose
complement is null as well. No inverse of a is needed. -/
theorem two_syndetic_null (h : ¬Nonempty (LeftMean S)) :
    ∃ (a : S) (B : Set S), (univ : Set S) = B ∪ ((fun t => a*t) ⁻¹' B) ∧
      dmp B = 0 ∧ dmp Bᶜ = 0 := by
  classical
  obtain ⟨p,hp⟩ := minimal_mean S
  have hmove : ∃ (a : S) (u : S →ᵇ ℝ), p.M (tr a u) < p.M u := by
    by_contra! hn
    apply h
    refine ⟨⟨p,?_⟩⟩
    intro a u
    have hneg := hn a (-u)
    rw [show tr a (-u) = -tr a u from rfl,map_neg,map_neg,neg_le_neg_iff] at hneg
    exact le_antisymm hneg (hn a u)
  obtain ⟨a,u,hu⟩ := hmove
  obtain ⟨f,r,hr,hf⟩ := separated p a u hu
  let B := {t : S | p.M (tr t f) ≤ r}
  refine ⟨a,B,?_,null_below p hp B f r hr (fun _ ht => ht),?_⟩
  · apply Set.eq_of_subset_of_subset _ (subset_univ _)
    intro t _
    by_cases ht : p.M (tr t f) ≤ r
    · exact Or.inl ht
    · exact Or.inr (show p.M (tr (a*t) f) ≤ r by linarith [hf t])
  · apply null_below p hp Bᶜ (-f) (-r)
    · obtain ⟨_,⟨t,rfl⟩,ht⟩ := exists_lt_of_lt_csSup (range_nonempty _) hr
      apply lt_of_lt_of_le _ (le_supportValue p _ (a*t))
      rw [show tr (a*t) (-f) = -tr (a*t) f from rfl,map_neg]
      linarith [hf t]
    · intro t ht
      change ¬p.M (tr t f) ≤ r at ht
      rw [show tr t (-f) = -tr t f from rfl,map_neg]
      exact neg_le_neg (le_of_not_ge ht)

/-- Finite subadditivity characterizes left amenability. -/
theorem subadditive_iff (S : Type*) [Monoid S] [TopologicalSpace S]
    [DiscreteTopology S] [Countable S] :
    (∀ B D : Set S, dmp (B ∪ D) ≤ dmp B + dmp D) ↔ Nonempty (LeftMean S) := by
  refine ⟨?_,dmp_subadditive⟩
  intro h
  by_contra ha
  obtain ⟨_,B,_,hB,hC⟩ := two_syndetic_null ha
  have hh := h B Bᶜ
  rw [union_compl_self,dmp_univ,hB,hC] at hh
  linarith

/-- In the left amenable case any such cover forces mass at least one half. -/
theorem two_syndetic_lower (h : Nonempty (LeftMean S)) (B : Set S) (a b : S)
    (hc : (univ : Set S) = ((fun t => a*t) ⁻¹' B) ∪ ((fun t => b*t) ⁻¹' B)) :
    1/2 ≤ dmp B := by
  obtain ⟨m⟩ := h
  have hle : m.M 1 ≤ m.M (tr a (ind B) + tr b (ind B)) := by
    apply m.mono
    intro x
    have hx : a*x ∈ B ∨ b*x ∈ B := by
      have h' : x ∈ (univ : Set S) := trivial
      rwa [hc] at h'
    by_cases ha : a*x ∈ B <;> by_cases hb : b*x ∈ B <;>
      simp [ind_apply,tr_apply,ha,hb] at *
  rw [m.normed,map_add,m.left,m.left] at hle
  linarith [leftMean_le_dmp m B]

end Szemeredi.Amenable
end
end

/-! ## Pullback -/

/-! # Pullbacks of measure-preserving density by quotient maps

For the reverse inequality we take a cluster point of the translated image
laws. Positive cylinders are monotone along each principal right ideal. This
lets us identify the cluster point without choosing an enumeration of the monoid.
-/

section
noncomputable section

open MeasureTheory Set MeasurableSpace Filter

namespace Szemeredi
variable {S H : Type*} [Monoid S] [Monoid H]

/-- Every two principal right ideals meet. -/
def RightReversible (H : Type*) [Monoid H] : Prop :=
  ∀ a b : H, ∃ x y : H, a * x = b * y

namespace QuotientLaw
variable {B : Set H}

/-- Positive cylinders determine the law on a hereditary hull. -/
def cyl (B : Set H) (F : Finset H) : Set (hull B) :=
  {x | ∀ a ∈ F, x.val a = true}

theorem clopen (F : Finset H) : IsClopen (cyl B F) := by
  have he : cyl B F = ⋂ a ∈ F, {x : hull B | x.val a = true} := by
    ext x
    simp [cyl]
  rw [he]
  exact isClopen_biInter_finset fun a _ =>
    (isClopen_discrete ({true} : Set Bool)).preimage
      ((continuous_apply a).comp continuous_subtype_val)

@[simp] theorem cyl_one (B : Set H) : cyl B {1} = hit B := by
  ext x
  simp [cyl, hit]

theorem cyl_pi (B : Set H) : IsPiSystem (range (cyl B)) := by
  classical
  rintro _ ⟨F, rfl⟩ _ ⟨K, rfl⟩ _
  refine ⟨F ∪ K, ?_⟩
  ext x
  simp only [cyl, mem_ofPred_eq, Finset.mem_union, mem_inter_iff]
  grind

variable [Countable H]

theorem cyl_generates (B : Set H) :
    (inferInstance : MeasurableSpace (hull B)) = generateFrom (range (cyl B)) := by
  apply le_antisymm
  · let m := generateFrom (range (cyl B))
    have hv : @Measurable (hull B) (H → Bool) m _ Subtype.val := by
      let : MeasurableSpace (hull B) := m
      refine Measurable.of_eval fun a => measurable_to_bool ?_
      have he : (fun x : hull B => x.val a) ⁻¹' {true} = cyl B {a} := by
        ext x
        simp [cyl]
      rw [he]
      exact measurableSet_generateFrom (mem_range_self _)
    exact hv.comap_le
  · refine generateFrom_le ?_
    rintro _ ⟨F, rfl⟩
    exact (clopen F).isClosed.measurableSet

/-- Equality on the positive cylinders forces equality on the Borel sigma algebra. -/
theorem cyl_ext (μ ν : ProbabilityMeasure (hull B))
    (h : ∀ F, (μ : Measure _).real (cyl B F) = (ν : Measure _).real (cyl B F)) :
    μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  refine ext_of_generate_finite _ (cyl_generates B) (cyl_pi B) ?_ (by simp)
  rintro _ ⟨F, rfl⟩
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (h F)

def mass (F : Finset H) (μ : ProbabilityMeasure (hull B)) : ℝ :=
  (μ : Measure _).real (cyl B F)

theorem mass_cont (F : Finset H) :
    Continuous (mass (B := B) F) := by
  change Continuous (fun μ : ProbabilityMeasure (hull B) => (μ : Measure _).real (cyl B F))
  simp only [ProbabilityMeasure.measureReal_eq_coe_coeFn]
  apply NNReal.continuous_coe.comp
  rw [continuous_iff_continuousAt]
  intro μ
  exact ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto tendsto_id (clopen F)

def pushed (μ : ProbabilityMeasure (hull B)) (t : H) : ProbabilityMeasure (hull B) :=
  μ.map (shift B t)

theorem mass_push [DecidableEq H] (μ : ProbabilityMeasure (hull B)) (F : Finset H) (t : H) :
    mass F (pushed μ t) = mass (F.image (· * t)) μ := by
  have he : shift B t ⁻¹' cyl B F = cyl B (F.image (· * t)) := by
    ext x
    change (∀ a ∈ F, x.val (a * t) = true) ↔ _
    simp [cyl]
  have hm : MeasurePreserving (shift B t) (μ : Measure _) (pushed μ t) :=
    ⟨(continuous_shift B t).measurable, rfl⟩
  rw [mass, mass, ← he]
  exact (hm.measureReal_preimage (clopen F).isClosed.measurableSet.nullMeasurableSet).symm

theorem push_mul (μ : ProbabilityMeasure (hull B)) (s t : H) :
    pushed (pushed μ t) s = pushed μ (s * t) := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((μ : Measure _).map (shift B t)).map (shift B s) =
    (μ : Measure _).map (shift B (s * t))
  rw [Measure.map_map (continuous_shift B s).measurable (continuous_shift B t).measurable,
    show shift B s ∘ shift B t = shift B (s * t) from funext fun x => (shift_mul B s t x).symm]

/-- A law stochastically dominated by every translate on positive cylinders
admits an invariant law with at least its identity marginal. -/
theorem invariant_above (hH : RightReversible H) (μ : ProbabilityMeasure (hull B))
    (hμ : ∀ t F, mass F μ ≤ mass F (pushed μ t)) :
    (μ : Measure _).real (hit B) ≤ dmp B := by
  classical
  let K : H → Set (ProbabilityMeasure (hull B)) :=
    fun t => closure (range fun u => pushed μ (t * u))
  have ha (t a : H) : K (t * a) ⊆ K t := by
    apply closure_mono
    rintro _ ⟨u, rfl⟩
    exact ⟨a * u, by simp only [mul_assoc]⟩
  have hd : Directed (· ⊇ ·) K := by
    intro s t
    obtain ⟨a, b, he⟩ := hH s t
    exact ⟨s * a, ha s a, he.symm ▸ ha t b⟩
  have hn (t : H) : (K t).Nonempty :=
    ⟨pushed μ (t * 1), subset_closure (mem_range_self 1)⟩
  obtain ⟨ν, hν⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    K hd hn (fun _ => isClosed_closure.isCompact) (fun _ => isClosed_closure)
  have hup (F : Finset H) (t : H) : mass F (pushed μ t) ≤ mass F ν := by
    have sub : K t ⊆ {ρ | mass F (pushed μ t) ≤ mass F ρ} := by
      refine closure_minimal ?_ (isClosed_le continuous_const (mass_cont F))
      rintro _ ⟨u, rfl⟩
      change mass F (pushed μ t) ≤ mass F (pushed μ (t * u))
      rw [← push_mul, mass_push, mass_push]
      exact hμ _ _
    exact sub (mem_iInter.mp hν t)
  have hlo (F : Finset H) (b : ℝ) (hb : ∀ t, mass F (pushed μ t) ≤ b) : mass F ν ≤ b := by
    have sub : K 1 ⊆ {ρ | mass F ρ ≤ b} := by
      refine closure_minimal ?_ (isClosed_le (mass_cont F) continuous_const)
      rintro _ ⟨u, rfl⟩
      exact hb _
    exact sub (mem_iInter.mp hν 1)
  have hinv (s : H) : pushed ν s = ν := by
    apply cyl_ext
    intro F
    change mass F (pushed ν s) = mass F ν
    rw [mass_push]
    apply le_antisymm
    · refine hlo _ _ fun t => ?_
      rw [← mass_push, push_mul]
      exact hup _ _
    · refine hlo _ _ fun t => ?_
      obtain ⟨a, b, he⟩ := hH t s
      calc
        mass F (pushed μ t) ≤ mass F (pushed μ (t*a)) := by
          rw [← push_mul, mass_push, mass_push]
          exact hμ _ _
        _ = mass (F.image (· * s)) (pushed μ b) := by rw [he, ← push_mul, mass_push]
        _ ≤ _ := hup _ _
  have hi : Invariant ν := fun s =>
    ⟨(continuous_shift B s).measurable, congrArg ProbabilityMeasure.toMeasure (hinv s)⟩
  have hle := (hμ 1 {1}).trans (hup _ _)
  simp only [mass, cyl_one] at hle
  exact hle.trans (le_dmp ν hi)

/-- Direct image of a configuration. Every finite subset of the image
can be lifted into the configuration before taking a witness. -/
def project (π : S →* H) (B : Set H) (x : hull (π ⁻¹' B)) : hull B := by
  classical
  refine ⟨(π '' {s : S | x.val s = true}).boolIndicator, ?_⟩
  intro F hF
  have hp (i : ↥F) : ∃ s : S, x.val s = true ∧ π s = i.val :=
    ((π '' {s : S | x.val s = true}).mem_iff_boolIndicator _).mpr (hF i.val i.property)
  choose a ha he using hp
  obtain ⟨t, ht⟩ := x.property (Finset.univ.image a) (by
    intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    exact ha i)
  refine ⟨π t, ?_⟩
  intro i hi
  have hm : π (a ⟨i,hi⟩ * t) ∈ B :=
    ht _ (Finset.mem_image.mpr ⟨⟨i,hi⟩, Finset.mem_univ _, rfl⟩)
  rw [map_mul, he] at hm
  exact hm

omit [Countable H] in
theorem project_iff (π : S →* H) (x : hull (π ⁻¹' B)) (a : H) :
    (project π B x).val a = true ↔ ∃ s, x.val s = true ∧ π s = a :=
  ((π '' {s : S | x.val s = true}).mem_iff_boolIndicator _).symm

omit [Countable H] in
theorem measurable_project [Countable S] (π : S →* H) (B : Set H) :
    Measurable (project π B) := by
  refine Measurable.subtype_mk (f := fun x : hull (π ⁻¹' B) => (project π B x).val)
    (h := fun x => (project π B x).property) ?_
  refine Measurable.of_eval fun a => measurable_to_bool ?_
  have he : (fun x : hull (π ⁻¹' B) => (project π B x).val a) ⁻¹' {true} =
      ⋃ s : {s : S // π s = a}, {x : hull (π ⁻¹' B) | x.val s.val = true} := by
    ext x
    change (project π B x).val a = true ↔ _
    rw [project_iff, mem_iUnion]
    exact ⟨fun ⟨s, hs, ha⟩ => ⟨⟨s, ha⟩, hs⟩, fun ⟨s, hs⟩ => ⟨s.val, hs, s.property⟩⟩
  rw [he]
  refine MeasurableSet.iUnion fun s => ?_
  have hm : Measurable (fun x : hull (π ⁻¹' B) => x.val s.val) := measurable_subtype_coe.eval
  exact hm (measurableSet_singleton true)

theorem image_monotone [Countable S] (π : S →* H) (hπ : Function.Surjective π)
    (μ : ProbabilityMeasure (hull (π ⁻¹' B))) (hμ : Invariant μ)
    (t : H) (F : Finset H) :
    mass F (μ.map (project π B)) ≤ mass F (pushed (μ.map (project π B)) t) := by
  obtain ⟨s, rfl⟩ := hπ t
  let f := project π B
  let ν := μ.map f
  have hm : MeasurePreserving f (μ : Measure _) (ν : Measure _) :=
    ⟨measurable_project π B, rfl⟩
  have ht : MeasurePreserving (shift B (π s)) (ν : Measure _) (pushed ν (π s)) :=
    ⟨(continuous_shift B _).measurable, rfl⟩
  have hF := (clopen (B := B) F).isClosed.measurableSet
  change (ν : Measure _).real (cyl B F) ≤ (pushed ν (π s) : Measure _).real (cyl B F)
  rw [← (hm.comp (hμ s)).measureReal_preimage hF.nullMeasurableSet, ← (ht.comp hm).measureReal_preimage hF.nullMeasurableSet]
  refine measureReal_mono ?_
  intro x hx a ha
  have hx' := hx a ha
  obtain ⟨z, hz, he⟩ := (project_iff π (shift _ s x) a).mp hx'
  exact (project_iff π x (a * π s)).mpr ⟨z*s, hz, by rw [map_mul, he]⟩

end QuotientLaw

open QuotientLaw

variable [Countable S] [Countable H]

theorem dmp_preimage_ge (π : S →* H) (hπ : Function.Surjective π) (B : Set H) :
    dmp B ≤ dmp (π ⁻¹' B) := by
  classical
  obtain ⟨μ, hi, hm, _⟩ := attaining B
  rw [← hm]
  refine name_bound (μ : Measure _) (fun s => shift B (π s)) (A := hit B)
    ?_ ?_ ?_ ?_ ?_
  · intro x
    rw [map_one, shift_one]
  · intro s t x
    rw [map_mul, shift_mul]
  · exact fun s => hi (π s)
  · exact (hit_clopen B).isClosed.measurableSet
  intro x F hF
  obtain ⟨u, hu⟩ := x.property (F.image π) (by
    intro a ha
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
    have he := hF s hs
    change x.val (1 * π s) = true at he
    rwa [one_mul] at he)
  obtain ⟨v, rfl⟩ := hπ u
  refine ⟨v, fun s hs => ?_⟩
  rw [mem_preimage, map_mul]
  exact hu _ (Finset.mem_image_of_mem _ hs)

/-- Equality under surjective maps with a right-reversible target. -/
theorem dmp_preimage_eq (π : S →* H) (hπ : Function.Surjective π)
    (hH : RightReversible H) (B : Set H) : dmp (π ⁻¹' B) = dmp B := by
  obtain ⟨μ, hi, hm, _⟩ := attaining (π ⁻¹' B)
  refine le_antisymm ?_ (dmp_preimage_ge π hπ B)
  rw [← hm]
  refine le_trans ?_ (invariant_above hH (μ.map (project π B)) (image_monotone π hπ μ hi))
  have hp : MeasurePreserving (project π B) (μ : Measure _) (μ.map (project π B)) :=
    ⟨measurable_project π B, rfl⟩
  rw [← hp.measureReal_preimage (hit_clopen B).isClosed.measurableSet.nullMeasurableSet]
  exact measureReal_mono fun x hx => (project_iff π x 1).mpr ⟨1, hx, map_one π⟩

theorem dmp_group_quotient {G : Type*} [Group G] [Countable G]
    (π : S →* G) (hπ : Function.Surjective π) (B : Set G) : dmp (π ⁻¹' B) = dmp B :=
  dmp_preimage_eq π hπ (fun a b => ⟨a⁻¹, b⁻¹, by simp⟩) B

open Amenable

omit [Countable H] in
theorem rightReversible_of_leftMean [TopologicalSpace H] [DiscreteTopology H]
    (ha : Nonempty (LeftMean H)) : RightReversible H := by
  obtain ⟨m⟩ := ha
  intro a b
  let A := Set.range (a * ·)
  have h1 : tr a (ind A) = 1 := by
    ext x
    have h : a * x ∈ A := mem_range_self x
    simp [tr_apply, ind_apply, h]
  by_contra h
  have h0 : tr b (ind A) = 0 := by
    ext y
    have h' : b * y ∉ A := fun ⟨x, hx⟩ => h ⟨x, y, hx⟩
    simp [tr_apply, ind_apply, h']
  have hab := (m.left a (ind A)).trans (m.left b (ind A)).symm
  rw [h1, h0, map_zero, m.normed] at hab
  exact one_ne_zero hab

theorem dmp_amenable_quotient [TopologicalSpace H] [DiscreteTopology H]
    (π : S →* H) (hπ : Function.Surjective π) (ha : Nonempty (LeftMean H)) (B : Set H) :
    dmp (π ⁻¹' B) = dmp B :=
  dmp_preimage_eq π hπ (rightReversible_of_leftMean ha) B

end Szemeredi
end
end

/-! ## Envelope -/

/-!
# The nonparadoxical envelope in the orbit-closure formulation

An ordinary orbit closure records both zero and one entries. A measure on that
closed subspace is represented by a law on the hereditary hull giving the
ordinary orbit closure full measure.
-/

section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace Szemeredi
namespace Envelope

variable {G : Type*} [Group G]

/-- A pattern with both its positive and negative coordinates specified. -/
def exactOrbit (D : Set G) : Set (G → Bool) :=
  {x | ∀ F : Finset G, ∃ t : G, ∀ a ∈ F, x a = D.boolIndicator (a * t)}

/-- The formulation using finite windows agrees with the ordinary orbit closure. -/
theorem exactOrbit_eq (D : Set G) : exactOrbit D =
    closure (range (fun t : G => fun a => D.boolIndicator (a * t))) := by
  classical
  apply Subset.antisymm
  · intro x hx
    choose t ht using hx
    have he : Tendsto (fun F : Finset G => fun a => D.boolIndicator (a * t F))
        atTop (𝓝 x) := by
      rw [tendsto_pi_nhds]
      intro a
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ({a} : Finset G)] with F hF
      exact ht F a (hF (Finset.mem_singleton_self _))
    exact mem_closure_of_tendsto he (Eventually.of_forall fun F => mem_range_self _)
  · intro x hx F
    let W := {y : G → Bool | ∀ a ∈ F, y a = x a}
    have ho : IsOpen W := by
      have hw : W = ⋂ a ∈ F, {y : G → Bool | y a = x a} := by ext y; simp [W]
      rw [hw]
      exact isOpen_biInter_finset fun a _ =>
        (isClopen_discrete ({x a} : Set Bool)).isOpen.preimage
          (show Continuous (fun y : G → Bool => y a) from continuous_apply a)
    obtain ⟨_, hy, t, rfl⟩ := mem_closure_iff.mp hx W ho (fun _ _ => rfl)
    exact ⟨t, fun a ha => (hy a ha).symm⟩

theorem exactOrbit_closed (D : Set G) : IsClosed (exactOrbit D) :=
  (exactOrbit_eq D).symm ▸ isClosed_closure

theorem exactOrbit_subset (D : Set G) : exactOrbit D ⊆ hull D := by
  intro y hy F hF
  obtain ⟨t, ht⟩ := hy F
  exact ⟨t, fun a ha => (D.mem_iff_boolIndicator _).mpr ((ht a ha).symm.trans (hF a ha))⟩

private theorem avoid {B : Set G} (x : hull B)
    (h : ¬ ∃ t : G, ∀ a, x.val a = true → a * t ∈ B) (F L : Finset G) :
    ∃ t : G, t ∉ L ∧ ∀ a ∈ F, x.val a = true → a * t ∈ B := by
  classical
  push Not at h
  choose b hb hbad using h
  obtain ⟨t,ht⟩ := x.property (F.filter (fun a => x.val a = true) ∪ L.image b) (by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · exact (Finset.mem_filter.mp ha).2
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ha
      exact hb s)
  exact ⟨t, fun htL => hbad t (ht _ (Finset.mem_union_right _
    (Finset.mem_image_of_mem b htL))),
    fun a ha hx => ht a (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,hx⟩))⟩

variable [Countable G]

/-- In the absence of one global witness, positive patterns have witnesses
outside any finite set. The translated windows can therefore be kept disjoint. -/
theorem exact_realization {B : Set G} (x : hull B) :
    ∃ D ⊆ B, x.val ∈ exactOrbit D := by
  classical
  by_cases hx : ∃ t : G, ∀ a, x.val a = true → a * t ∈ B
  · obtain ⟨t, ht⟩ := hx
    let D := (· * t) '' {a | x.val a = true}
    refine ⟨D, ?_, fun F => ⟨t, fun a _ => ?_⟩⟩
    · rintro _ ⟨a,ha,rfl⟩
      exact ht a ha
    · apply Bool.eq_iff_iff.mpr
      rw [← Set.mem_iff_boolIndicator]
      simp [D]
  obtain ⟨f, hf⟩ := exists_surjective_nat (Finset G)
  let V (n : ℕ) := (Finset.range (n+1)).biUnion f
  let P (j : ℕ × G) := ∀ a ∈ V j.1, x.val a = true → a * j.2 ∈ B
  let R (i j : ℕ × G) := i.1 < j.1 ∧
    ∀ a ∈ V i.1, ∀ b ∈ V j.1, a * i.2 ≠ b * j.2
  have step (s : Finset (ℕ × G)) (_ : ∀ i ∈ s, P i) :
      ∃ j, P j ∧ ∀ i ∈ s, R i j := by
    let n := s.sup Prod.fst + 1
    let L := s.biUnion (fun i =>
      (V i.1 ×ˢ V n).image (fun p => p.2⁻¹ * (p.1 * i.2)))
    obtain ⟨t, ht, hp⟩ := avoid x hx (V n) L
    refine ⟨(n,t), hp, fun i hi => ⟨Nat.lt_succ_of_le (Finset.le_sup hi), ?_⟩⟩
    intro a ha b hb he
    change a * i.2 = b * t at he
    exact ht (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr
      ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, by simp [he]⟩⟩)
  obtain ⟨p, hp, hR⟩ := exists_seq_of_forall_finset_exists P R step
  have hmono : StrictMono (fun n => (p n).1) := fun i j hij => (hR i j hij).1
  let D := {y : G | ∃ n : ℕ, ∃ a ∈ V (p n).1, x.val a = true ∧ a * (p n).2 = y}
  refine ⟨D, ?_, ?_⟩
  · rintro _ ⟨n, a, ha, hxa, rfl⟩
    exact hp n a ha hxa
  intro F
  obtain ⟨n, rfl⟩ := hf F
  refine ⟨(p n).2, ?_⟩
  intro a ha
  have hV : a ∈ V (p n).1 := Finset.mem_biUnion.mpr
    ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le (hmono.id_le n)), ha⟩
  apply Bool.eq_iff_iff.mpr
  rw [← Set.mem_iff_boolIndicator]
  refine ⟨fun h => ⟨n, a, hV, h, rfl⟩, ?_⟩
  rintro ⟨m, b, hb, hxb, he⟩
  rcases lt_trichotomy m n with h | rfl | h
  · exact ((hR m n h).2 b hb a hV he).elim
  · exact (mul_right_cancel he : b = a) ▸ hxb
  · exact ((hR n m h).2 a hV b hb he.symm).elim

/-- A patch is seen by the orbit of almost every point if its measure is positive. -/
private theorem visits {B : Set G} {μ : ProbabilityMeasure (hull B)}
    (he : JointlyErgodic μ) {A : Set (hull B)} (ha : MeasurableSet A) :
    ∀ᵐ x ∂(μ : Measure (hull B)), ∀ᵐ y ∂(μ : Measure (hull B)), y ∈ A → ∃ t : G, shift B t x ∈ A := by
  let U := ⋃ t : G, shift B t ⁻¹' A
  have hu : MeasurableSet U := MeasurableSet.iUnion fun t =>
    ha.preimage (continuous_shift B t).measurable
  have hi (s : G) : shift B s ⁻¹' U = U := by
    ext x
    simp only [U, mem_preimage, mem_iUnion]
    exact ⟨fun ⟨a, ha'⟩ => ⟨a*s, by rwa [shift_mul]⟩,
      fun ⟨a, ha'⟩ => ⟨a*s⁻¹, by rwa [← shift_mul, inv_mul_cancel_right]⟩⟩
  rcases he U hu (fun s => by rw [hi s]) with h | h
  · have h0 : (μ : Measure (hull B)) A = 0 :=
      measure_mono_null (fun x hx => mem_iUnion.mpr ⟨1, by rwa [mem_preimage, shift_one]⟩) h
    exact Eventually.of_forall fun _ =>
      (show ∀ᵐ y ∂(μ : Measure (hull B)), y ∉ A from ae_iff.mpr (by simpa using h0)).mono
        fun _ hy hy' => (hy hy').elim
  · have hall : ∀ᵐ x ∂(μ : Measure (hull B)), x ∈ U := ae_iff.mpr h
    exact hall.mono fun _ hx => Eventually.of_forall fun _ _ => mem_iUnion.mp hx

/-- Ergodicity gives a point whose orbit realizes every finite window of
almost every configuration. -/
theorem typical {B : Set G} {μ : ProbabilityMeasure (hull B)}
    (he : JointlyErgodic μ) :
    ∃ x : hull B, ∀ᵐ y ∂(μ : Measure (hull B)), ∀ F : Finset G, ∃ t : G,
      ∀ a ∈ F, y.val a = x.val (a * t) := by
  let patch (F : Finset G) (p : ↥F → Bool) :=
    {x : hull B | ∀ a : ↥F, x.val a.val = p a}
  have hm (F : Finset G) (p : ↥F → Bool) : MeasurableSet (patch F p) := by
    rw [show patch F p = ⋂ a : ↥F, {x : hull B | x.val a.val = p a} from by ext; simp [patch]]
    apply MeasurableSet.iInter
    intro a
    have hv : Measurable (fun x : hull B => x.val a.val) := measurable_subtype_coe.eval
    exact hv (measurableSet_singleton _)
  have good : ∀ᵐ x ∂(μ : Measure (hull B)), ∀ (F : Finset G) (p : ↥F → Bool),
      ∀ᵐ y ∂(μ : Measure (hull B)), y ∈ patch F p → ∃ t : G, shift B t x ∈ patch F p :=
    ae_all_iff.mpr fun F => ae_all_iff.mpr fun p => visits he (hm F p)
  obtain ⟨x,hx⟩ := good.exists
  refine ⟨x, ae_all_iff.mpr fun F => ?_⟩
  filter_upwards [ae_all_iff.mpr (hx F)] with y hy
  obtain ⟨t, ht⟩ := hy (fun a => y.val a.val) (fun _ => rfl)
  exact ⟨t, fun a ha => (ht ⟨a,ha⟩).symm⟩

theorem supported {B : Set G} {μ : ProbabilityMeasure (hull B)}
    (he : JointlyErgodic μ) :
    ∃ D ⊆ B, ∀ᵐ y ∂(μ : Measure (hull B)), y.val ∈ exactOrbit D := by
  classical
  obtain ⟨x,hx⟩ := typical he
  obtain ⟨D, hD, hd⟩ := exact_realization x
  refine ⟨D, hD, ?_⟩
  filter_upwards [hx] with y hy F
  obtain ⟨t,ht⟩ := hy F
  obtain ⟨u,hu⟩ := hd (F.image (· * t))
  refine ⟨t*u, fun a ha => ?_⟩
  rw [ht a ha, ← mul_assoc]
  exact hu (a*t) (Finset.mem_image_of_mem _ ha)

/-- Nonparadoxical density in the orbit-closure formulation, with value zero
when there are no invariant probability measures on the orbit closure. -/
def npValues (D : Set G) : Set ℝ :=
  {r | ∃ ν : ProbabilityMeasure (hull D), Invariant ν ∧
    (∀ᵐ x ∂(ν : Measure (hull D)), x.val ∈ exactOrbit D) ∧ (ν : Measure (hull D)).real (hit D) = r}

def dnp (D : Set G) : ℝ := sSup (insert 0 (npValues D))

theorem dnp_le (D : Set G) : dnp D ≤ dmp D := by
  apply csSup_le ⟨0, mem_insert _ _⟩
  rintro r (rfl | ⟨ν, hv, _, rfl⟩)
  · exact dmp_nonneg _
  · exact le_dmp ν hv

omit [Countable G] in
theorem le_dnp {D : Set G} {r : ℝ} (hr : r ∈ npValues D) : r ≤ dnp D := by
  refine le_csSup ⟨1, ?_⟩ (mem_insert_of_mem _ hr)
  rintro x (rfl | ⟨ν, _, _, rfl⟩)
  · exact zero_le_one
  · exact measureReal_le_one

/-- Regard a probability carried by the ordinary orbit closure of D
as a law on the smaller hereditary hull of D. -/
theorem restrict_law {B D : Set G} (μ : ProbabilityMeasure (hull B)) (hi : Invariant μ)
    (hd : ∀ᵐ x ∂(μ : Measure (hull B)), x.val ∈ exactOrbit D) :
    (μ : Measure (hull B)).real (hit B) ∈ npValues D := by
  classical
  let f : hull B → hull D :=
    fun x => if hx : x.val ∈ hull D then ⟨x.val,hx⟩ else emptyPoint D
  have fv (x : hull B) (hx : x.val ∈ hull D) : (f x).val = x.val := by
    simp [f,hx]
  have hf : Measurable f := by
    have hfm : (fun x => (f x).val) =
        (fun x : hull B => if x.val ∈ hull D then x.val else (emptyPoint D).val) := by
      funext x
      unfold f
      split <;> rfl
    have hfv : Measurable (fun x => (f x).val) := by
      rw [hfm]
      exact Measurable.ite ((hull_closed D).measurableSet.preimage measurable_subtype_coe)
        measurable_subtype_coe measurable_const
    exact hfv.subtype_mk
  let ν := μ.map f
  have he : ∀ᵐ x ∂(μ : Measure (hull B)), (f x).val = x.val :=
    hd.mono fun x hx => fv x (exactOrbit_subset D hx)
  have hv : Invariant ν := by
    intro s
    have hs := (continuous_shift D s).measurable
    refine ⟨hs, ?_⟩
    have hrel : shift D s ∘ f =ᵐ[(μ : Measure (hull B))] f ∘ shift B s := by
      filter_upwards [he] with x hx
      have hdx : (shift B s x).val ∈ hull D := by
        have h := (shift D s (f x)).property
        change (fun a => (f x).val (a * s)) ∈ hull D at h
        rw [hx] at h
        exact h
      apply Subtype.ext
      simp only [Function.comp_apply, fv _ hdx]
      exact congrArg (fun y : G → Bool => fun a => y (a * s)) hx
    change ((μ : Measure (hull B)).map f).map (shift D s) = (μ : Measure (hull B)).map f
    rw [Measure.map_map hs hf, Measure.map_congr hrel,
      ← Measure.map_map hf (hi s).measurable, (hi s).map_eq]
  refine ⟨ν, hv, ?_, ?_⟩
  · change ∀ᵐ x ∂((μ : Measure (hull B)).map f), x.val ∈ exactOrbit D
    apply ae_map_iff hf.aemeasurable
      ((exactOrbit_closed D).measurableSet.preimage measurable_subtype_coe) |>.mpr
    filter_upwards [hd,he] with x hx hx'
    exact hx'.symm ▸ hx
  · change ((μ : Measure (hull B)).map f).real (hit D) = _
    rw [Measure.real, Measure.map_apply hf (hit_clopen D).isClosed.measurableSet, Measure.real]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [he] with x hx
    apply propext
    change ((f x).val 1 = true) ↔ (x.val 1 = true)
    rw [hx]

/-- The orbit-closure envelope theorem. The supremum is attained by a subset
of B and by an invariant probability carried by that subset's orbit closure. -/
theorem envelope_attained (B : Set G) :
    ∃ D ⊆ B, dmp B ∈ npValues D ∧ dnp D = dmp B := by
  obtain ⟨μ, hi, hm, he⟩ := attaining B
  obtain ⟨D, hD, hd⟩ := supported he
  have hr := restrict_law μ hi hd
  rw [hm] at hr
  exact ⟨D, hD, hr, le_antisymm ((dnp_le D).trans (dmp_mono hD)) (le_dnp hr)⟩

theorem envelope_max (B : Set G) :
    IsGreatest {r | ∃ D ⊆ B, dnp D = r} (dmp B) := by
  obtain ⟨D, hD, _, hm⟩ := envelope_attained B
  refine ⟨⟨D, hD, hm⟩, ?_⟩
  rintro _ ⟨E, hE, rfl⟩
  exact (dnp_le E).trans (dmp_mono hE)

theorem envelope_sup (B : Set G) :
    dmp B = sSup {r | ∃ D ⊆ B, dnp D = r} :=
  (envelope_max B).csSup_eq.symm

theorem least_monotone_majorant (f : Set G → ℝ) (hm : Monotone f)
    (hf : ∀ D, dnp D ≤ f D) (B : Set G) : dmp B ≤ f B := by
  obtain ⟨D, hD, _, he⟩ := envelope_attained B
  exact he.ge.trans ((hf D).trans (hm hD))

theorem positive_iff (B : Set G) :
    0 < dmp B ↔ ∃ D ⊆ B, ∃ r ∈ npValues D, 0 < r := by
  constructor
  · intro hb
    obtain ⟨D, hD, hr, _⟩ := envelope_attained B
    exact ⟨D, hD, _, hr, hb⟩
  · rintro ⟨D, hD, _, hr, hp⟩
    exact hp.trans_le ((le_dnp hr).trans ((dnp_le D).trans (dmp_mono hD)))

end Envelope
end Szemeredi
end
end

/-! ## Stationary -/

/-!
# Stationary projections
Use a minimal closed left ideal in the operator image. This avoids taking a
strong limit of alternating projections. Only continuity of right translations
in the image is needed. For the graph operators one takes the semigroup with
operator composition, because the original map reverses multiplication.
-/
section
noncomputable section
open Set
namespace Szemeredi.Stationary
variable {M H : Type*} [Semigroup M] [TopologicalSpace M] [T2Space M]

theorem minimal_left [CompactSpace M] [Nonempty M] (hc : ∀ a : M, Continuous (· * a)) :
    ∃ e : M, e * e = e ∧ ∀ a : M, ∃ b : M, b * (a * e) = e := by
  let family : Set (Set M) :=
    {L | IsClosed L ∧ L.Nonempty ∧ ∀ a : M, ∀ b ∈ L, a * b ∈ L}
  have hmin : ∃ L, Minimal (· ∈ family) L := by
    apply zorn_superset
    intro c hs hh
    refine ⟨⋂₀ c, ⟨isClosed_sInter (fun _ h => (hs h).1), ?_, ?_⟩,
      fun _ h => sInter_subset_of_mem h⟩
    · rcases c.eq_empty_or_nonempty with rfl | hn
      · rw [sInter_empty]; exact univ_nonempty
      rw [sInter_eq_iInter]
      let := hn.coe_sort
      exact IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        (fun i : c => i.val) (DirectedOn.directed_val (IsChain.directedOn hh.symm))
        (fun i => (hs i.property).2.1) (fun i => (hs i.property).1.isCompact)
        (fun i => (hs i.property).1)
    · exact fun a b hb => mem_sInter.mpr fun _ h =>
        (hs h).2.2 _ _ (mem_sInter.mp hb _ h)
  obtain ⟨L,hL⟩ := hmin
  obtain ⟨he,hn,hl⟩ := hL.prop
  obtain ⟨e,heL,hee⟩ := exists_idempotent_in_compact_subsemigroup hc L hn
    he.isCompact fun a _ b hb => hl a b hb
  refine ⟨e,hee,fun a => ?_⟩
  have eq : range (fun b => b * (a * e)) = L := by
    apply hL.eq_of_subset
    · refine ⟨(isCompact_range (hc (a*e))).isClosed,range_nonempty _,?_⟩
      rintro c _ ⟨b,rfl⟩
      exact ⟨c*b,mul_assoc _ _ _⟩
    · rintro _ ⟨b,rfl⟩
      exact hl b _ (hl a _ heL)
  exact (show e ∈ range (fun b => b * (a * e)) by rw [eq]; exact heL)

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem fixed_of_norm (P : H →ₗ[ℝ] H) (hc : ∀ x, ‖P x‖ ≤ ‖x‖)
    (hi : ∀ x, P (P x) = P x) (x : H) (hx : ‖x‖ ≤ ‖P x‖) : P x = x := by
  have hb := hc (P x + x)
  rw [map_add,hi,← two_smul ℝ,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hb
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ‖P x‖) hb 2
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [parallelogram_law_with_norm ℝ (P x) x, norm_nonneg (P x - x)]

/-- The range of one idempotent is exactly the intersection of the ranges of all
idempotents in the compact semigroup of contractions. -/
theorem minimum_projection [CompactSpace M] [Nonempty M]
    (hc : ∀ a : M, Continuous (· * a)) (K : M → H →ₗ[ℝ] H)
    (hm : ∀ a b x, K (a*b) x = K a (K b x)) (hn : ∀ a x, ‖K a x‖ ≤ ‖x‖) :
    ∃ e : M, e*e = e ∧ ∀ x, K e x = x ↔ ∀ a : M, a*a = a → K a x = x := by
  obtain ⟨e,he,h⟩ := minimal_left hc
  refine ⟨e,he,fun x => ⟨?_,fun hx => hx e he⟩⟩
  intro hx a ha
  obtain ⟨b,hb⟩ := h a
  apply fixed_of_norm (K a) (hn a) (fun y => by rw [← hm, ha])
  calc
    ‖x‖ = ‖K b (K a x)‖ := by
      conv_lhs => rw [← hx, ← hb, hm, hm]
      rw [hx]
    _ ≤ _ := hn b _

omit [TopologicalSpace M] [T2Space M] in
/-- An exterior symmetry which permutes the family of idempotents preserves
the common range. -/
theorem external_invariance (K : M → H →ₗ[ℝ] H) (e : M)
    (he : ∀ x, K e x = x ↔ ∀ a : M, a*a = a → K a x = x)
    (U : H → H) (hu : ∀ a : M, a*a = a → ∃ b : M, b*b = b ∧
      ∀ x, K a (U x) = U (K b x)) (x : H) (hx : K e x = x) : K e (U x) = U x := by
  apply (he _).mpr
  intro a ha
  obtain ⟨b,hb,h⟩ := hu a ha
  rw [h,(he x).mp hx b hb]

end Szemeredi.Stationary
end
end

/-! ## Admissible -/

/-! # Composition and idempotent extraction for scalar tests -/
section
noncomputable section
open Set Filter
open scoped Topology
namespace Szemeredi.Stationary
attribute [local instance] Ultrafilter.semigroup
variable {M G I J L : Type*} [Semigroup M] [Semigroup G]

def atLimit (f : M → ℝ) (x : ℝ) : Set (Ultrafilter M) :=
  {p | Tendsto f (p : Filter M) (𝓝 x)}

omit [Semigroup M] in
theorem atLimit_closed (f : M → ℝ) (x : ℝ) : IsClosed (atLimit f x) := by
  have h : atLimit f x = ⋂ U ∈ 𝓝 x, {p : Ultrafilter M | f ⁻¹' U ∈ p} := by
    ext p
    simp only [atLimit,mem_ofPred_eq,mem_iInter,Tendsto,Filter.le_def,Filter.mem_map]
    rfl
  rw [h]
  exact isClosed_biInter fun _ _ => ultrafilter_isClosed_basic _

/-- Index every compatibility error by I and every moment by J.
L indexes input laws and includes the reference law. -/
structure Tests (M G I J L : Type*) [Semigroup M] [Semigroup G] where
  time : M →ₙ* G
  error : I → M → ℝ
  nonneg : ∀ i s, 0 ≤ error i s
  triangle : ∀ i s, ∃ j, ∀ t, error i (s*t) ≤ error i s + error j t
  evaluate : L → J → M → ℝ
  reference : L
  target : J → ℝ
  compose : ∀ j s, ∃ k, (∀ l t, evaluate l j (s*t) = evaluate l k t) ∧
    target k = evaluate reference j s

namespace Tests
variable (D : Tests M G I J L)

def admissible (p : Ultrafilter G) : Set (Ultrafilter M) :=
  {q | q.map D.time = p} ∩ (⋂ i, atLimit (D.error i) 0) ∩
    (⋂ l, ⋂ j, atLimit (D.evaluate l j) (D.target j))

theorem closed (p : Ultrafilter G) : IsClosed (D.admissible p) := by
  have ht : {q : Ultrafilter M | q.map D.time = p} =
      ⋂ A ∈ (p : Filter G), {q : Ultrafilter M | D.time ⁻¹' A ∈ q} := by
    ext q
    simp only [mem_iInter,mem_ofPred_eq]
    constructor
    · intro h A ha
      change A ∈ q.map D.time
      rw [h]
      exact ha
    · intro h
      apply Ultrafilter.coe_le_coe.mp
      exact fun _ ha => h _ ha
  rw [admissible,ht]
  exact ((isClosed_biInter fun _ _ => ultrafilter_isClosed_basic _).inter
    (isClosed_iInter fun _ => atLimit_closed _ _)).inter
      (isClosed_iInter fun _ => isClosed_iInter fun _ => atLimit_closed _ _)

theorem mul {p : Ultrafilter G} (hp : p*p = p) {q r : Ultrafilter M}
    (hq : q ∈ D.admissible p) (hr : r ∈ D.admissible p) : q*r ∈ D.admissible p := by
  rcases hq with ⟨⟨hq,hqe⟩,hqv⟩
  rcases hr with ⟨⟨hr,hre⟩,hrv⟩
  change q.map D.time = p at hq
  change r.map D.time = p at hr
  refine ⟨⟨?_, mem_iInter.mpr fun i => ?_⟩,mem_iInter₂.mpr fun l j => ?_⟩
  · change (q*r).map D.time = p
    have he : (q*r).map D.time = q.map D.time * r.map D.time := by
      apply Ultrafilter.coe_inj.mp
      apply Filter.ext'
      intro P
      change (∀ᶠ x in ↑(q*r), P (D.time x)) ↔ _
      rw [Ultrafilter.eventually_mul]
      simp only [map_mul]
      rfl
    rw [he,hq,hr,hp]
  · have h₁ : Tendsto (D.error i) (q : Filter M) (𝓝 0) := mem_iInter.mp hqe i
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    rw [Ultrafilter.eventually_mul]
    filter_upwards [h₁.eventually (gt_mem_nhds (half_pos hε))] with s hs
    obtain ⟨j,hj⟩ := D.triangle i s
    have h₂ : Tendsto (D.error j) (r : Filter M) (𝓝 0) := mem_iInter.mp hre j
    filter_upwards [h₂.eventually (gt_mem_nhds (half_pos hε))] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (D.nonneg i _)]
    linarith [hj t]
  · have h₁ : Tendsto (D.evaluate D.reference j) (q : Filter M) (𝓝 (D.target j)) :=
      mem_iInter₂.mp hqv _ _
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    rw [Ultrafilter.eventually_mul]
    filter_upwards [Metric.tendsto_nhds.mp h₁ _ (half_pos hε)] with s hs
    obtain ⟨k,hk,he⟩ := D.compose j s
    have h₂ : Tendsto (D.evaluate l k) (r : Filter M) (𝓝 (D.target k)) :=
      mem_iInter₂.mp hrv _ _
    filter_upwards [Metric.tendsto_nhds.mp h₂ _ (half_pos hε)] with t ht
    rw [hk]
    rw [← he] at hs
    exact lt_of_le_of_lt (dist_triangle _ (D.target k) _) (by linarith)

theorem extract {p : Ultrafilter G} (hp : p*p = p) (hne : (D.admissible p).Nonempty) :
    ∃ q ∈ D.admissible p, q*q = q :=
  exists_idempotent_in_compact_subsemigroup Ultrafilter.continuous_mul_left _
    hne (D.closed p).isCompact fun _ hq _ hr => D.mul hp hq hr

end Tests
end Szemeredi.Stationary
end
end

/-! ## SeedBox -/

section
noncomputable section

open MeasureTheory Set MeasurableSpace ProbabilityTheory Filter
open scoped Topology ENNReal

namespace Szemeredi.Seeds

variable {J Ω : Type*} [Fintype J] [m₀ : MeasurableSpace Ω]
  (m : J → MeasurableSpace Ω) (hm : ∀ j, m j ≤ m₀)
  (cg : ∀ j, @CountablyGenerated Ω (m j))

/-- The sigma field of the seeds in a set of nodes. -/
abbrev localField (S : Set J) : MeasurableSpace Ω := ⨆ j ∈ S, m j

omit [Fintype J] in
theorem localField_le (hm : ∀ j, m j ≤ m₀) (S : Set J) : localField m S ≤ m₀ :=
  iSup_le fun j => iSup_le fun _ => hm j

omit [Fintype J] m₀ in
theorem le_localField {S : Set J} {j : J} (hj : j ∈ S) : m j ≤ localField m S :=
  le_iSup_of_le j (le_iSup_of_le hj le_rfl)

/-- Level n of the canonical finite partition of a single seed. -/
abbrev level (n : ℕ) (j : J) : MeasurableSpace Ω :=
  generateFrom (@countablePartition Ω (m j) (cg j) n)

def atom (n : ℕ) (x : Ω) (j : J) : Set Ω :=
  @countablePartitionSet Ω (m j) (cg j) n x

def box (S : Set J) (n : ℕ) (x : Ω) : Set Ω :=
  ⋂ j ∈ S, atom m cg n x j

omit [Fintype J] m₀ in
theorem level_le (n : ℕ) (j : J) : level m cg n j ≤ m j :=
  @generateFrom_countablePartition_le Ω (m j) (cg j) n

omit [Fintype J] m₀ in
theorem atom_meas (n : ℕ) (x : Ω) (j : J) : MeasurableSet[level m cg n j] (atom m cg n x j) :=
  measurableSet_generateFrom (@countablePartitionSet_mem Ω (m j) (cg j) n x)

/-- The filtration generated by the indicated local product partitions. -/
def filtration (hm : ∀ j, m j ≤ m₀) (S : Set J) : Filtration ℕ m₀ where
  seq n := localField (level m cg n) S
  mono' := monotone_nat_of_le_succ fun n => iSup_mono fun j => iSup_mono fun _ =>
    @generateFrom_countablePartition_le_succ Ω (m j) (cg j) n
  le' n := localField_le _ (fun j => (level_le m cg n j).trans (hm j)) S

omit [Fintype J] in
theorem filtration_le (hm : ∀ j, m j ≤ m₀) (S : Set J) (n : ℕ) :
    filtration m cg hm S n ≤ localField m S :=
  iSup_mono fun j => iSup_mono fun _ => level_le m cg n j

omit [Fintype J] in
theorem filtration_full (hm : ∀ j, m j ≤ m₀) (S : Set J) :
    (⨆ n, filtration m cg hm S n) = localField m S := by
  refine le_antisymm (iSup_le (filtration_le m cg hm S)) (iSup_le fun j => iSup_le fun hj => ?_)
  refine le_trans (@generateFrom_iUnion_countablePartition Ω (m j) (cg j)).ge ?_
  apply generateFrom_le
  intro s hs
  obtain ⟨n, hn⟩ := mem_iUnion.mp hs
  have hle : level m cg n j ≤ ⨆ l, filtration m cg hm S l :=
    le_iSup_of_le n (le_localField _ hj)
  exact hle s (measurableSet_generateFrom hn)

omit m₀ in
theorem box_meas (S : Set J) (n : ℕ) (x : Ω) :
    MeasurableSet[localField (level m cg n) S] (box m cg S n x) :=
  MeasurableSet.biInter (to_countable S) fun j hj =>
    le_localField _ hj _ (atom_meas m cg n x j)

omit m₀ in
theorem box_local (S : Set J) (n : ℕ) (x : Ω) :
    MeasurableSet[localField m S] (box m cg S n x) :=
  MeasurableSet.biInter (to_countable S) fun j hj =>
    le_localField _ hj _ (level_le m cg n j _ (atom_meas m cg n x j))

/-- Sigma field of sets unable to separate two specified points. -/
private abbrev indist (x y : Ω) : MeasurableSpace Ω where
  MeasurableSet' s := x ∈ s ↔ y ∈ s
  measurableSet_empty := by simp
  measurableSet_compl _ h := not_congr h
  measurableSet_iUnion _ h := by simp only [mem_iUnion]; exact exists_congr h

omit [Fintype J] m₀ in
theorem eq_of_box {S : Set J} {n : ℕ} {x y : Ω} (hy : y ∈ box m cg S n x)
    {f : Ω → ℝ} (hf : Measurable[localField (level m cg n) S] f) : f y = f x := by
  have hd : localField (level m cg n) S ≤ indist x y := by
    refine iSup_le fun j => iSup_le fun hj => generateFrom_le ?_
    intro s hs
    have he : atom m cg n y j = atom m cg n x j :=
      (@countablePartitionSet_eq_iff Ω (m j) (cg j) n y _
        (@countablePartitionSet_mem Ω (m j) (cg j) n x)).mpr (mem_iInter₂.mp hy j hj)
    change x ∈ s ↔ y ∈ s
    rw [← @countablePartitionSet_eq_iff Ω (m j) (cg j) n x _ hs,
      ← @countablePartitionSet_eq_iff Ω (m j) (cg j) n y _ hs]
    exact iff_of_eq (congrArg (fun t => t = s) he.symm)
  have h : f x = f x ↔ f y = f x := hd _ (hf (measurableSet_singleton (f x)))
  exact h.mp rfl

omit [Fintype J] in
theorem atom_ae (ω : Measure Ω) (n : ℕ) (j : J) :
    ∀ᵐ x ∂ω, ω (atom m cg n x j) ≠ 0 := by
  have h := (@finite_countablePartition Ω (m j) (cg j) n).countable
  have h₁ : ∀ᵐ x ∂ω, ∀ A ∈ @countablePartition Ω (m j) (cg j) n, ω A = 0 → x ∉ A := by
    refine (ae_ball_iff h).mpr fun A _ => ?_
    by_cases ha : ω A = 0
    · have hn : ∀ᵐ x ∂ω, x ∉ A := by simpa only [ae_iff, not_not, ofPred_mem_eq] using ha
      exact hn.mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ hh => (ha hh).elim
  exact h₁.mono fun x hx hz => hx _ (@countablePartitionSet_mem Ω (m j) (cg j) n x)
    hz (@mem_countablePartitionSet Ω (m j) (cg j) n x)

end Szemeredi.Seeds
end
end

/-! ## Support -/

section
noncomputable section

open MeasureTheory Set MeasurableSpace ProbabilityTheory Filter
open scoped Topology ENNReal

namespace Szemeredi.Seeds

variable {J Ω : Type*} [Fintype J] [m₀ : MeasurableSpace Ω]
  (m : J → MeasurableSpace Ω) (hm : ∀ j, m j ≤ m₀)
  (cg : ∀ j, @CountablyGenerated Ω (m j))

variable {ρ ω : Measure Ω} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ω]

/-- The mass identity for the conditional expectation of an event on its local box. -/
private lemma local_mass (hm : ∀ j, m j ≤ m₀) {S : Set J} {E : Set Ω}
    (hE : MeasurableSet[localField m S] E) (n : ℕ) (x : Ω) :
    ω.real (box m cg S n x ∩ E) = ω.real (box m cg S n x) *
      ω[E.indicator (1 : Ω → ℝ) | filtration m cg hm S n] x := by
  let D := box m cg S n x
  let 𝓕 := filtration m cg hm S
  let f := E.indicator (1 : Ω → ℝ)
  have hD : MeasurableSet[𝓕 n] D := box_meas m cg S n x
  have hE' : MeasurableSet E := localField_le m hm S _ hE
  have hf : Integrable f ω := (integrable_const (1 : ℝ)).indicator hE'
  have hconst : EqOn ω[f | 𝓕 n] (fun _ => ω[f | 𝓕 n] x) D :=
    fun _ hy => eq_of_box m cg hy stronglyMeasurable_condExp.measurable
  calc
    ω.real (D ∩ E) = ∫ y in D, f y ∂ω := by
      rw [show f = E.indicator 1 from rfl, setIntegral_indicator hE']
      change _ = ∫ _ in D ∩ E, (1 : ℝ) ∂ω
      rw [setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ y in D, ω[f | 𝓕 n] y ∂ω := (setIntegral_condExp (𝓕.le n) hf hD).symm
    _ = ∫ _ in D, ω[f | 𝓕 n] x ∂ω :=
      setIntegral_congr_fun (𝓕.le n _ hD) hconst
    _ = _ := by rw [setIntegral_const, smul_eq_mul]

omit [IsProbabilityMeasure ρ] in
/-- Conditioning on an entire box leaves the local conditional probability unchanged.
Independence is used only between the observation's nodes and the remaining nodes. -/
private lemma global_mass (hm : ∀ j, m j ≤ m₀) (hρ : iIndep m ρ)
    {U S : Set J} (hS : S ⊆ U) {E : Set Ω} (hE : MeasurableSet[localField m S] E)
    (heq : ∀ D, MeasurableSet[localField m S] D → ω D = ρ D)
    (n : ℕ) (x : Ω) :
    ρ.real (box m cg U n x ∩ E) = ρ.real (box m cg U n x) *
      ω[E.indicator (1 : Ω → ℝ) | filtration m cg hm S n] x := by
  let D := box m cg S n x
  let R := box m cg (U \ S) n x
  have hu : box m cg U n x = D ∩ R := by
    have he : S ∪ (U \ S) = U := by ext j; simp; grind
    change box m cg U n x = _
    unfold D R box
    rw [← Set.biInter_union, he]
  have hD : MeasurableSet[localField m S] D := box_local m cg S n x
  have hR : MeasurableSet[localField m (U \ S)] R := box_local m cg (U \ S) n x
  have hI : Indep (localField m S) (localField m (U \ S)) ρ :=
    indep_iSup_of_disjoint hm hρ disjoint_sdiff_right
  have hsplit : ∀ L, MeasurableSet[localField m S] L →
      ρ.real (L ∩ R) = ω.real L * ρ.real R := by
    intro L hL
    rw [measureReal_def, measureReal_def, measureReal_def, (Indep_iff _ _ _).mp hI _ _ hL hR,
      ENNReal.toReal_mul, heq _ hL]
  rw [hu, inter_right_comm D R E, hsplit _ (hD.inter hE), hsplit _ hD,
    local_mass m cg hm hE n x, mul_right_comm]

omit [Fintype J] in
private lemma local_convergence (hm : ∀ j, m j ≤ m₀) {S : Set J} {E : Set Ω}
    (hE : MeasurableSet[localField m S] E) :
    ∀ᵐ x ∂ω, Tendsto (fun n => ω[E.indicator (1 : Ω → ℝ) | filtration m cg hm S n] x)
      atTop (𝓝 (E.indicator (1 : Ω → ℝ) x)) := by
  have hf : Integrable (E.indicator (1 : Ω → ℝ)) ω :=
    (integrable_const (1 : ℝ)).indicator (localField_le m hm S _ hE)
  apply Integrable.tendsto_ae_condExp hf
  rw [filtration_full m cg hm S]
  exact stronglyMeasurable_const.indicator hE

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure ω] in
private lemma global_nonzero (hρ : iIndep m ρ) (U : Set J)
    (heq : ∀ j ∈ U, ∀ D, MeasurableSet[m j] D → ω D = ρ D) :
    ∀ᵐ x ∂ω, ∀ n, ρ (box m cg U n x) ≠ 0 := by
  classical
  refine ae_all_iff.mpr fun n => ?_
  have h : ∀ᵐ x ∂ω, ∀ j, ω (atom m cg n x j) ≠ 0 :=
    ae_all_iff.mpr (atom_ae m cg ω n)
  filter_upwards [h] with x hx
  have hs : box m cg U n x = ⋂ j ∈ U.toFinset, atom m cg n x j := by simp [box]
  have ha : ∀ j, MeasurableSet[m j] (atom m cg n x j) :=
    fun j => level_le m cg n j _ (atom_meas m cg n x j)
  rw [hs, hρ.meas_biInter (fun j _ => ha j)]
  exact Finset.prod_ne_zero_iff.mpr fun j hj => (heq j (by simpa using hj) _ (ha j)) ▸ hx j

include cg in
/-- Transfer of support for finitely many observations of independent seeds.
The witness may be singular on the full space. Its restricted law must agree
with that of the reference only on each observed subfamily of seeds. -/
theorem transfer_support (hm : ∀ j, m j ≤ m₀) (hρ : iIndep m ρ)
    {I : Type*} [Fintype I] (S : I → Set J)
    (heq : ∀ i D, MeasurableSet[localField m (S i)] D → ω D = ρ D)
    (E : I → Set Ω) (hE : ∀ i, MeasurableSet[localField m (S i)] (E i))
    (hw : 0 < ω (⋂ i, E i)) : 0 < ρ (⋂ i, E i) := by
  let U := ⋃ i, S i
  let p (i : I) (n : ℕ) (x : Ω) :=
    ω[(E i)ᶜ.indicator (1 : Ω → ℝ) | filtration m cg hm (S i) n] x
  have ht : ∀ᵐ x ∂ω, ∀ i, Tendsto (fun n => p i n x) atTop
      (𝓝 ((E i)ᶜ.indicator (1 : Ω → ℝ) x)) :=
    ae_all_iff.mpr fun i => local_convergence m cg hm (hE i).compl
  have hn : ∀ᵐ x ∂ω, ∀ n, ρ (box m cg U n x) ≠ 0 := by
    apply global_nonzero m cg hρ U
    intro j hj D hD
    obtain ⟨i, hi⟩ := mem_iUnion.mp hj
    exact heq i _ (le_localField m hi _ hD)
  obtain ⟨x, hx, hconv, hbox⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hw.ne'
    (ae_restrict_of_ae (ht.and hn))
  have hlim : Tendsto (fun n => ∑ i, p i n x) atTop (𝓝 (0 : ℝ)) := by
    have hs := tendsto_finsetSum Finset.univ (fun i _ => hconv i)
    have hz : ∀ i, (E i)ᶜ.indicator (1 : Ω → ℝ) x = 0 :=
      fun i => indicator_of_notMem (notMem_compl_iff.mpr (mem_iInter.mp hx i)) _
    simpa only [hz, Finset.sum_const_zero] using hs
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
  let D := box m cg U n x
  have hpos : 0 < ρ.real D := ENNReal.toReal_pos (hbox n) (measure_ne_top _ _)
  have hmass : ∀ i, ρ.real (D ∩ (E i)ᶜ) = ρ.real D * p i n x := fun i =>
    global_mass m cg hm hρ (subset_iUnion S i) (hE i).compl (heq i) n x
  have hu : ρ.real (⋃ i, D ∩ (E i)ᶜ) < ρ.real D := by
    refine lt_of_le_of_lt (measureReal_iUnion_fintype_le _) ?_
    simp_rw [hmass, ← Finset.mul_sum]
    exact mul_lt_of_lt_one_right hpos hn
  have sub : D ⊆ (⋂ i, E i) ∪ (⋃ i, D ∩ (E i)ᶜ) := by
    intro y hy
    by_cases h : y ∈ ⋂ i, E i
    · exact Or.inl h
    rw [mem_iInter, not_forall] at h
    obtain ⟨i, hi⟩ := h
    exact Or.inr (mem_iUnion.mpr ⟨i, hy, hi⟩)
  apply pos_iff_ne_zero.mpr
  intro hz
  have hle := (measureReal_mono (μ := ρ) sub).trans (measureReal_union_le _ _)
  rw [((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr hz), zero_add] at hle
  exact hu.not_ge hle

include cg in
/-- Any closed relation among finitely many locally measurable observations
transfers from the reference law to a witness with the specified marginals. -/
theorem transfer_closed (hm : ∀ j, m j ≤ m₀) (hρ : iIndep m ρ)
    {I : Type*} [Fintype I] (S : I → Set J)
    (heq : ∀ i D, MeasurableSet[localField m (S i)] D → ω D = ρ D)
    {Y : I → Type*} [∀ i, TopologicalSpace (Y i)] [∀ i, SecondCountableTopology (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    (f : ∀ i, Ω → Y i) (hf : ∀ i, Measurable[localField m (S i)] (f i))
    {C : Set (∀ i, Y i)} (hC : IsClosed C)
    (hr : ∀ᵐ x ∂ρ, (fun i => f i x) ∈ C) :
    ∀ᵐ x ∂ω, (fun i => f i x) ∈ C := by
  let z := fun x i => f i x
  have hz : Measurable z :=
    Measurable.of_eval (fun i => (hf i).mono (localField_le m hm _) le_rfl)
  rw [ae_iff] at hr ⊢
  change ω (z ⁻¹' Cᶜ) = 0
  rw [← Measure.map_apply hz hC.isOpen_compl.measurableSet]
  apply measure_null_of_locally_null
  intro y hy
  obtain ⟨U, hU, hsub⟩ := isOpen_pi_iff'.mp hC.isOpen_compl y hy
  have ho : IsOpen (univ.pi U) :=
    isOpen_set_pi (finite_univ) fun i _ => (hU i).1
  refine ⟨univ.pi U, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds fun i _ => (hU i).2), ?_⟩
  rw [Measure.map_apply hz ho.measurableSet]
  let E := fun i => f i ⁻¹' U i
  have hp : z ⁻¹' univ.pi U = ⋂ i, E i := by
    ext x
    simp only [z, E, mem_preimage, Set.mem_pi, mem_univ, forall_const, mem_iInter]
  rw [hp]
  by_contra hw
  have hpos := transfer_support m cg hm hρ S heq E
    (fun i => hf i (hU i).1.measurableSet) (pos_iff_ne_zero.mpr hw)
  have hs : (⋂ i, E i) ⊆ z ⁻¹' Cᶜ := hp ▸ preimage_mono hsub
  exact hpos.ne' (measure_mono_null hs hr)

end Szemeredi.Seeds
end
end

/-! ## SeedModel -/

/-!
# The support step for symbolic idempotent recurrence

The law of the entire tuple is specified by the actual ultrafilter limit.
The representation hypothesis below is on this law, for all events
simultaneously. There is no positivity hypothesis on its rectangles.
-/

section
noncomputable section

open MeasureTheory Filter Set MeasurableSpace ProbabilityTheory
open scoped Topology

namespace Szemeredi.Seeds

attribute [local instance] Ultrafilter.mul

variable {k : ℕ}

abbrev Rows (k : ℕ) := Fin (k + 1) → ShiftSpace k

def physical (k : ℕ) (g : Gamma) (x : ShiftSpace k) : Rows k :=
  fun i => symShift (prefixMap i g) x

theorem continuous_physical (k : ℕ) (g : Gamma) : Continuous (physical k g) :=
  continuous_pi fun i => continuous_symShift (prefixMap i g)

def diagonal (k : ℕ) (x : ShiftSpace k) : Rows k := fun _ => x

theorem continuous_diagonal (k : ℕ) : Continuous (diagonal k) :=
  continuous_pi fun _ => continuous_id

def tupleLaw (μ : ProbabilityMeasure (ShiftSpace k)) (g : Gamma) :=
  μ.map (physical k g)

def tupleLimit (μ : ProbabilityMeasure (ShiftSpace k)) (p : Ultrafilter Gamma) :
    ProbabilityMeasure (Rows k) :=
  Ultrafilter.extend (tupleLaw μ) p

theorem tendsto_tupleLaw (μ : ProbabilityMeasure (ShiftSpace k)) (p : Ultrafilter Gamma) :
    Tendsto (tupleLaw μ) p (𝓝 (tupleLimit μ p)) := by
  have h := (ultrafilter_extend_eq_iff (f := tupleLaw μ) (b := p)).mp rfl
  rwa [Ultrafilter.coe_map] at h

theorem tupleLimit_marginal (μ : ProbabilityMeasure (ShiftSpace k)) (hi : ShiftInvariant μ)
    (p : Ultrafilter Gamma) (i : Fin (k + 1)) :
    (tupleLimit μ p).map (fun y => y i) = μ := by
  have ht := (ProbabilityMeasure.continuous_map (continuous_apply (A := fun _ : Fin (k + 1) =>
    ShiftSpace k) i)).continuousAt.tendsto.comp (tendsto_tupleLaw μ p)
  refine tendsto_nhds_unique ht ?_
  convert tendsto_const_nhds (x := μ) using 1
  ext1 g
  apply ProbabilityMeasure.toMeasure_injective
  change ((μ : Measure _).map (physical k g)).map (fun y => y i) = _
  rw [Measure.map_map (continuous_apply i).measurable (continuous_physical k g).measurable]
  exact (hi (prefixMap i g)).map_eq

/-- A finite seed presentation and a compatible diagonal witness. The
agreement is on each *joint* collection of seeds used by one row. -/
def SeedModel (μ : ProbabilityMeasure (ShiftSpace k)) (p : Ultrafilter Gamma) : Prop :=
  ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (J : Type) (_ : Fintype J)
      (m : J → MeasurableSpace Ω) (ρ ω : ProbabilityMeasure Ω)
      (S : Fin (k + 1) → Set J) (f : Ω → Rows k),
    (∀ j, m j ≤ m₀) ∧ (∀ j, @CountablyGenerated Ω (m j)) ∧
    iIndep m (ρ : Measure Ω) ∧
    (∀ i D, MeasurableSet[localField m (S i)] D → (ω : Measure Ω) D = (ρ : Measure Ω) D) ∧
    (∀ i, Measurable[localField m (S i)] (fun x => f x i)) ∧
    ρ.map f = tupleLimit μ p ∧ ω.map f = μ.map (diagonal k)

/-- Any open set whose diagonal section has positive mass has positive
mass for the ultrafilter joining, given the seed presentation. -/
theorem SeedModel.positive_open {μ : ProbabilityMeasure (ShiftSpace k)} {p : Ultrafilter Gamma}
    (h : SeedModel μ p) {U : Set (Rows k)} (ho : IsOpen U)
    (hU : 0 < (μ : Measure _) (diagonal k ⁻¹' U)) :
    0 < (tupleLimit μ p : Measure _) U := by
  obtain ⟨Ω, m₀, J, fin, m, ρ, ω, S, f, hm, cg, hρ, heq, hf, hr, hw⟩ := h
  have hf' : Measurable f :=
    Measurable.of_eval fun i => (hf i).mono (localField_le m hm _) le_rfl
  rw [← hr, ProbabilityMeasure.map_apply' ρ hf'.aemeasurable ho.measurableSet]
  rw [← ProbabilityMeasure.map_apply' μ (continuous_diagonal k).measurable.aemeasurable
    ho.measurableSet, ← hw, ProbabilityMeasure.map_apply' ω hf'.aemeasurable ho.measurableSet] at hU
  apply pos_iff_ne_zero.mpr
  intro hz
  have ha : ∀ᵐ x ∂(ρ : Measure Ω), f x ∈ Uᶜ := by
    rw [ae_iff]
    simp only [mem_compl_iff, not_not]
    exact hz
  have hb := transfer_closed m cg hm hρ S heq (Y := fun _ => ShiftSpace k)
    (fun i x => f x i) hf ho.isClosed_compl ha
  apply hU.ne'
  rw [ae_iff] at hb
  simp only [mem_compl_iff, not_not] at hb
  exact hb

def allMain (k : ℕ) : Set (Rows k) := {y | ∀ i, y i ∈ mainEvent k}

theorem isClopen_allMain (k : ℕ) : IsClopen (allMain k) := by
  rw [allMain, ofPred_forall]
  exact isClopen_iInter_of_finite fun i => (isClopen_mainEvent k).preimage (continuous_apply i)

theorem diagonal_preimage (k : ℕ) : diagonal k ⁻¹' allMain k = mainEvent k := by
  ext x
  simp [diagonal, allMain]

theorem physical_preimage (k : ℕ) (g : Gamma) :
    physical k g ⁻¹' allMain k = cornerEvent k g := by
  ext x
  simp [physical, symShift, allMain, mainEvent, cornerEvent]

theorem tendsto_corner (μ : ProbabilityMeasure (ShiftSpace k)) (p : Ultrafilter Gamma) :
    Tendsto (fun g => (μ : Measure _).real (cornerEvent k g)) p
      (𝓝 ((tupleLimit μ p : Measure _).real (allMain k))) := by
  simp only [ProbabilityMeasure.measureReal_eq_coe_coeFn]
  have ht := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto
    (tendsto_tupleLaw μ p) (isClopen_allMain k)
  apply (NNReal.continuous_coe.continuousAt.tendsto.comp ht).congr'
  exact Eventually.of_forall fun g => congrArg (fun a : NNReal => (a : ℝ)) (by
    change tupleLaw μ g (allMain k) = μ (cornerEvent k g)
    rw [tupleLaw, ProbabilityMeasure.map_apply μ (continuous_physical k g).measurable.aemeasurable
      (isClopen_allMain k).isOpen.measurableSet, physical_preimage])

/-- The remaining representation statement on the fixed symbolic system. -/
def Realizable (k : ℕ) : Prop :=
  ∀ μ : ProbabilityMeasure (ShiftSpace k), ShiftInvariant μ →
    ∀ p : Ultrafilter Gamma, p * p = p → SeedModel μ p

theorem Realizable.idempotent (h : Realizable k) : IdempotentRecurrence k := by
  intro μ hi hA p hp
  refine ⟨_, ?_, tendsto_corner μ p⟩
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  apply ((h μ hi p hp).positive_open (isClopen_allMain k).isOpen _).ne'
  rw [diagonal_preimage]
  exact pos_iff_ne_zero.mpr (fun hz => hA.ne' (by simp [Measure.real, hz]))

end Szemeredi.Seeds
end
end

/-! ## WAP -/

section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped Topology BoundedContinuousFunction CompactlySupported
namespace Szemeredi.Amenable
variable {S : Type*} [Monoid S] [TopologicalSpace S] [DiscreteTopology S]

/-!
# Comparison with weakly almost periodic content

We take Grothendieck's iterated-limit formulation for a real WAP function.
Means are represented by means on all bounded functions whose restriction
to the WAP functions is invariant. No invariance on general bounded
functions is assumed.
-/

section Limits
variable {α : Type*}

def bLim (g : α → ℝ) (p : Ultrafilter α) : ℝ := limUnder p g

theorem bLim_of_tendsto {g : α → ℝ} {p : Ultrafilter α} {r : ℝ}
    (h : Tendsto g p (𝓝 r)) : bLim g p = r := h.limUnder_eq

theorem tendsto_bLim {g : α → ℝ} {r : ℝ} (h : ∀ a, ‖g a‖ ≤ r) (p : Ultrafilter α) :
    Tendsto g p (𝓝 (bLim g p)) := by
  have hg : (↑(p.map g) : Filter ℝ) ≤ 𝓟 (Icc (-r) r) := by
    rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
    exact Eventually.of_forall fun i => abs_le.mp (by simpa only [Real.norm_eq_abs] using h i)
  obtain ⟨c,_,hc⟩ := isCompact_Icc.ultrafilter_le_nhds _ hg
  rw [Ultrafilter.coe_map] at hc
  rw [bLim_of_tendsto (show Tendsto g p (𝓝 c) from hc)]
  exact hc

theorem bLim_norm {g : α → ℝ} {r : ℝ} (h : ∀ a, ‖g a‖ ≤ r) (p : Ultrafilter α) :
    ‖bLim g p‖ ≤ r := le_of_tendsto (tendsto_bLim h p).norm (Eventually.of_forall h)

theorem continuous_bLim {g : α → ℝ} {r : ℝ} (h : ∀ a, ‖g a‖ ≤ r) :
    Continuous (bLim g) := by
  let f (a : α) : Icc (-r) r := ⟨g a,abs_le.mp (by simpa only [Real.norm_eq_abs] using h a)⟩
  have he : bLim g = fun p => (Ultrafilter.extend f p).val := by
    funext p
    apply bLim_of_tendsto
    have ht := (ultrafilter_extend_eq_iff (f := f) (b := p)).mp rfl
    rw [Ultrafilter.coe_map] at ht
    exact continuous_subtype_val.continuousAt.tendsto.comp
      (show Tendsto f p (𝓝 (Ultrafilter.extend f p)) from ht)
  rw [he]
  exact continuous_subtype_val.comp (continuous_ultrafilter_extend f)

@[simp] theorem bLim_pure (g : α → ℝ) (a : α) : bLim g (pure a) = g a :=
  bLim_of_tendsto (tendsto_pure_nhds _ _)

end Limits

/-- The double-limit criterion. Both iterated limits exist by boundedness. -/
def WAP (f : S →ᵇ ℝ) : Prop :=
  ∀ p q : Ultrafilter S, bLim (fun s => bLim (fun t => f (s*t)) q) p =
    bLim (fun t => bLim (fun s => f (s*t)) p) q

def rightTr (a : S) (f : S →ᵇ ℝ) : S →ᵇ ℝ :=
  f.compContinuous ⟨fun t => t * a, continuous_of_discreteTopology⟩

def WAPInvariant (m : Mean S) : Prop :=
  ∀ f : S →ᵇ ℝ, WAP f → ∀ a, m.M (tr a f) = m.M f ∧ m.M (rightTr a f) = m.M f

def lowerWAP (m : Mean S) (B : Set S) : ℝ :=
  sSup {d | ∃ f : S →ᵇ ℝ, WAP f ∧ (∀ x, f x ≤ ind B x) ∧ m.M f = d}

def upperWAP (m : Mean S) (B : Set S) : ℝ :=
  sInf {d | ∃ f : S →ᵇ ℝ, WAP f ∧ (∀ x, ind B x ≤ f x) ∧ m.M f = d}

section Charts
variable {α : Type*}

/-- The two compact charts for a bounded matrix, one from each direction. -/
def chart (f : α → α → ℝ) : Set (α → ℝ) :=
  range (fun p : Ultrafilter α => fun i => bLim (f i) p)

def chartProj (f : α → α → ℝ) : Ultrafilter α → chart f :=
  rangeFactorization (fun p : Ultrafilter α => fun i => bLim (f i) p)

def chartPoint (f : α → α → ℝ) (t : α) : chart f := chartProj f (pure t)

theorem chartPoint_val (f : α → α → ℝ) (t s : α) : (chartPoint f t).val s = f s t :=
  bLim_pure _ _

variable {f : α → α → ℝ} {r : ℝ} (hf : ∀ i j, ‖f i j‖ ≤ r)

include hf in
theorem chartProj_continuous : Continuous (chartProj f) :=
  (continuous_pi fun i => continuous_bLim (hf i)).subtype_mk _

include hf in
theorem chart_compact : CompactSpace (chart f) :=
  isCompact_iff_compactSpace.mp (isCompact_range (continuous_pi fun i => continuous_bLim (hf i)))

include hf in
theorem chart_dense : DenseRange (chartPoint f) :=
  (show Function.Surjective (chartProj f) from Set.rangeFactorization_surjective).denseRange.comp
    denseRange_pure (chartProj_continuous hf)

include hf in
theorem chart_bound (v : chart f) (s : α) : ‖v.val s‖ ≤ r := by
  obtain ⟨p,hp⟩ := v.property
  rw [← hp]
  exact bLim_norm (hf s) p

include hf in
theorem chart_quotient : Topology.IsQuotientMap (chartProj f) :=
  (chartProj_continuous hf).isClosedMap.isQuotientMap
    (chartProj_continuous hf) Set.rangeFactorization_surjective

theorem coord_continuous (a : α) : Continuous (fun x : chart f => x.val a) :=
  (continuous_apply a).comp continuous_subtype_val

end Charts

omit [Monoid S] [TopologicalSpace S] [DiscreteTopology S] in
theorem tendsto_extend {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (v : S → X) (p : Ultrafilter S) : Tendsto v p (𝓝 (Ultrafilter.extend v p)) := by
  have h := (ultrafilter_extend_eq_iff (f := v) (b := p)).mp rfl
  rw [Ultrafilter.coe_map] at h
  exact h

omit [DiscreteTopology S] in
theorem WAP.orbit {f : S →ᵇ ℝ} (hf : WAP f)
    (u : chart (fun s t => f (s*t)) → ℝ) (hu : Continuous u)
    {g : S →ᵇ ℝ} (hg : ∀ t : S, g t = u (chartPoint (fun s t => f (s*t)) t)) : WAP g := by
  intro p q
  let A := fun s t : S => f (s*t)
  have hb (s t : S) : ‖A s t‖ ≤ ‖f‖ := f.norm_coe_le_norm _
  have : CompactSpace (chart A) := chart_compact hb
  let v (s t : S) := chartPoint A (s*t)
  let yr (s : S) := Ultrafilter.extend (v s) q
  let yl (t : S) := Ultrafilter.extend (fun s => v s t) p
  have he : Ultrafilter.extend yr p = Ultrafilter.extend yl q := by
    apply Subtype.ext
    funext i
    have hR (s : S) : (yr s).val i = bLim (fun t => f (i*s*t)) q := by
      symm
      apply bLim_of_tendsto
      have ht := ((coord_continuous (f := A) i).tendsto _).comp (tendsto_extend (v s) q)
      simpa only [Function.comp_def,v,chartPoint_val,A,mul_assoc] using ht
    have hL (t : S) : (yl t).val i = bLim (fun s => f (i*s*t)) p := by
      symm
      apply bLim_of_tendsto
      have ht := ((coord_continuous (f := A) i).tendsto _).comp
        (tendsto_extend (fun s => v s t) p)
      simpa only [Function.comp_def,v,chartPoint_val,A,mul_assoc] using ht
    have hcomm := hf (p.map (fun s => i*s)) q
    have maplim (b : S → ℝ) :
        bLim b (p.map (fun s => i*s)) = bLim (fun s => b (i*s)) p := by
      unfold bLim limUnder
      rw [Ultrafilter.coe_map, Filter.map_map]
      rfl
    simp only [maplim] at hcomm
    have hs := bLim_of_tendsto (((coord_continuous (f := A) i).tendsto _).comp
      (tendsto_extend yr p))
    have ht := bLim_of_tendsto (((coord_continuous (f := A) i).tendsto _).comp
      (tendsto_extend yl q))
    simp only [Function.comp_def,hR,hL] at hs ht
    exact hs.symm.trans (hcomm.trans ht)
  have hR (s : S) : bLim (fun t => g (s*t)) q = u (yr s) := by
    simp only [hg]
    exact bLim_of_tendsto ((hu.tendsto _).comp (tendsto_extend (v s) q))
  have hL (t : S) : bLim (fun s => g (s*t)) p = u (yl t) := by
    simp only [hg]
    exact bLim_of_tendsto ((hu.tendsto _).comp (tendsto_extend (fun s => v s t) p))
  simp only [hR,hL]
  exact (bLim_of_tendsto ((hu.tendsto _).comp (tendsto_extend yr p))).trans
    ((congrArg u he).trans (bLim_of_tendsto ((hu.tendsto _).comp (tendsto_extend yl q))).symm)

section Riesz
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]

def observe (i : S → X) (u : X → ℝ) (hu : Continuous u) : S →ᵇ ℝ :=
  (BoundedContinuousFunction.mkOfCompact ⟨u,hu⟩).compContinuous
    ⟨i,continuous_of_discreteTopology⟩

def sampledFunctional (m : Mean S) (i : S → X) : (X →C_c ℝ) →ₚ[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun f => m.M (observe i f f.toContinuousMap.continuous)
      map_add' := fun f g => by rw [← map_add]; rfl
      map_smul' := fun c f => by simp only [RingHom.id_apply]; rw [← map_smul]; rfl }
  monotone' := fun _ _ h => m.mono _ _ fun s => h (i s)

omit [Monoid S] in
theorem realize (m : Mean S) (i : S → X) :
    ∃ ν : ProbabilityMeasure X, ∀ u : X → ℝ, ∀ hu : Continuous u,
      (∫ x, u x ∂(ν : Measure X)) = m.M (observe i u hu) := by
  let μ := RealRMK.rieszMeasure (sampledFunctional m i)
  have hint (f : X → ℝ) (hf : Continuous f) :
      (∫ x, f x ∂μ) = m.M (observe i f hf) :=
    RealRMK.integral_rieszMeasure (sampledFunctional m i)
      ⟨⟨f,hf⟩, HasCompactSupport.of_compactSpace f⟩
  have hμ : IsProbabilityMeasure μ := by
    rw [isProbabilityMeasure_iff_real]
    have h := hint (fun _ => 1) continuous_const
    rw [integral_const, smul_eq_mul, mul_one] at h
    exact h.trans m.normed
  exact ⟨⟨μ,hμ⟩,hint⟩

end Riesz

section Orbit

variable (f : S →ᵇ ℝ)

def mat (s t : S) := f (s*t)

omit [DiscreteTopology S] in
theorem matBound (s t : S) : ‖mat f s t‖ ≤ ‖f‖ := f.norm_coe_le_norm _

/-- Right translation of coordinates acts on the compact chart of columns. -/
def move (a : S) (y : chart (mat f)) : chart (mat f) := by
  refine ⟨fun x => y.val (x*a),?_⟩
  have hclosed : IsClosed (chart (mat f)) :=
    (isCompact_iff_compactSpace.mpr (chart_compact (matBound f))).isClosed
  have hcont : Continuous (fun z : chart (mat f) => fun x : S => z.val (x*a)) :=
    continuous_pi fun x => coord_continuous (x*a)
  apply (chart_dense (matBound f)).induction_on (p := fun z =>
    (fun x => z.val (x*a)) ∈ chart (mat f)) y (hclosed.preimage hcont)
  intro t
  have he : (fun x => (chartPoint (mat f) t).val (x*a)) =
      (chartPoint (mat f) (a*t)).val := by
    funext x
    simp only [chartPoint_val,mat,mul_assoc]
  rw [he]
  exact (chartPoint (mat f) (a*t)).property

omit [DiscreteTopology S] in
theorem move_cont (a : S) : Continuous (move f a) :=
  (continuous_pi fun x => coord_continuous (f := mat f) (x*a)).subtype_mk _

omit [DiscreteTopology S] in
theorem move_one (y : chart (mat f)) : move f 1 y = y := by
  apply Subtype.ext
  funext x
  exact congrArg y.val (mul_one x)

omit [DiscreteTopology S] in
theorem move_mul (s t : S) (y : chart (mat f)) :
    move f (s*t) y = move f s (move f t y) := by
  apply Subtype.ext
  funext x
  exact congrArg y.val (mul_assoc x s t).symm

omit [DiscreteTopology S] in
theorem move_point (s t : S) :
    move f s (chartPoint (mat f) t) = chartPoint (mat f) (s*t) := by
  apply Subtype.ext
  funext x
  change (chartPoint (mat f) t).val (x*s) = (chartPoint (mat f) (s*t)).val x
  simp only [chartPoint_val,mat,mul_assoc]

variable [Countable S]

/-- The WAP minorant yields an invariant law on its compact orbit chart. -/
theorem minorant (m : Mean S) (hm : WAPInvariant m) (hf : WAP f)
    (B : Set S) (hb : ∀ x, f x ≤ ind B x) : m.M f ≤ dmp B := by
  let X := chart (mat f)
  have : CompactSpace X := chart_compact (matBound f)
  let i := chartPoint (mat f)
  obtain ⟨ν,hν⟩ := realize m i
  let μ := (ν : Measure X)
  have hmp (a : S) : MeasurePreserving (move f a) μ μ := by
    have hcont := move_cont f a
    refine ⟨hcont.measurable,?_⟩
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro u
    have hu : Continuous (⇑u) := u.toContinuousMap.continuous
    change (∫ x, u x ∂Measure.map (move f a) (ν : Measure X)) = ∫ x, u x ∂(ν : Measure X)
    rw [integral_map (f := ⇑u) hcont.measurable.aemeasurable hu.aestronglyMeasurable,
      hν (fun x => u (move f a x)) (hu.comp hcont),hν (⇑u) hu]
    have hwap : WAP (observe i u hu) := hf.orbit u hu (fun _ => rfl)
    refine Eq.trans ?_ (hm _ hwap a).1
    apply congrArg m.M
    ext t
    exact congrArg (⇑u) (move_point f a t)
  let A : Set X := {y | 0 < y.val 1}
  have hmA : MeasurableSet A :=
    (isOpen_lt continuous_const (coord_continuous (f := mat f) 1)).measurableSet
  have hcompat : Compatible (move f) A B := by
    intro y F hF
    obtain ⟨p,hp⟩ := y.property
    have hpos (a : S) (ha : a ∈ F) : ∀ᶠ t in p, 0 < f (a*t) := by
      have hy := hF a ha
      change 0 < y.val (1*a) at hy
      rw [one_mul,← hp] at hy
      exact (tendsto_bLim (matBound f a) p).eventually (lt_mem_nhds hy)
    obtain ⟨t,ht⟩ := ((eventually_all_finite F.finite_toSet).mpr hpos).exists
    refine ⟨t,fun a ha => ?_⟩
    by_contra hnot
    have hx := hb (a*t)
    rw [ind_apply,indicator_of_notMem hnot] at hx
    exact not_lt.mpr hx (ht a ha)
  have hphi : Continuous (fun y : X => y.val 1) := coord_continuous 1
  have hbound (y : X) : y.val 1 ≤ 1 := by
    apply (chart_dense (matBound f)).induction_on (p := fun z => z.val 1 ≤ 1) y
      (isClosed_le hphi continuous_const)
    intro t
    rw [chartPoint_val,mat,one_mul]
    apply (hb t).trans
    by_cases h : t ∈ B <;> simp [ind_apply,h]
  have hsub : (∫ y : X, y.val 1 ∂(ν : Measure X)) ≤ μ.real A := by
    rw [← integral_indicator_one hmA]
    apply integral_mono (hphi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((integrable_const (1 : ℝ)).indicator hmA)
    intro y
    by_cases h : y ∈ A
    · rw [indicator_of_mem h]; exact hbound y
    · rw [indicator_of_notMem h]; exact le_of_not_gt h
  rw [hν _ hphi] at hsub
  have he : observe i _ hphi = f := by
    ext t
    change (chartPoint (mat f) t).val 1 = _
    rw [chartPoint_val,mat,one_mul]
  rw [he] at hsub
  exact hsub.trans (name_bound μ (move f) (move_one f) (move_mul f) hmp hmA hcompat)

end Orbit

section Pairing

variable {f : S →ᵇ ℝ}

/-- A WAP matrix has an extension to the product of its two compact
charts which is continuous in each argument separately. -/
def pairing (f : S →ᵇ ℝ) (x : chart (Function.swap (mat f))) (y : chart (mat f)) :=
  bLim y.val x.property.choose

omit [DiscreteTopology S] in
theorem pairing_alt (hf : WAP f) (x : chart (Function.swap (mat f)))
    (y : chart (mat f)) : pairing f x y = bLim x.val y.property.choose := by
  let p := x.property.choose
  let q := y.property.choose
  have hx : x.val = fun t => bLim (fun s => f (s*t)) p := x.property.choose_spec.symm
  have hy : y.val = fun s => bLim (fun t => f (s*t)) q := y.property.choose_spec.symm
  exact (congrArg (fun v => bLim v p) hy).trans
    ((hf p q).trans (congrArg (fun v => bLim v q) hx.symm))

omit [DiscreteTopology S] in
theorem pairing_left (hf : WAP f) (p : Ultrafilter S) (y : chart (mat f)) :
    pairing f (chartProj (Function.swap (mat f)) p) y = bLim y.val p := by
  rw [pairing_alt hf]
  have hy : y.val = fun s => bLim (fun t => f (s*t)) y.property.choose :=
    y.property.choose_spec.symm
  exact (hf p y.property.choose).symm.trans (congrArg (fun v => bLim v p) hy.symm)

omit [DiscreteTopology S] in
theorem pairing_right (hf : WAP f) (x : chart (Function.swap (mat f))) (q : Ultrafilter S) :
    pairing f x (chartProj (mat f) q) = bLim x.val q := by
  have hx : x.val = fun t => bLim (fun s => f (s*t)) x.property.choose :=
    x.property.choose_spec.symm
  exact (hf x.property.choose q).trans (congrArg (fun v => bLim v q) hx.symm)

omit [DiscreteTopology S] in
theorem rowBound (f : S →ᵇ ℝ) (t s : S) : ‖Function.swap (mat f) t s‖ ≤ ‖f‖ :=
  matBound f s t

omit [DiscreteTopology S] in
theorem pairing_cont_left (hf : WAP f) (y : chart (mat f)) :
    Continuous (fun x => pairing f x y) := by
  rw [(chart_quotient (rowBound f)).continuous_iff]
  simp only [Function.comp_def,pairing_left hf]
  exact continuous_bLim (chart_bound (matBound f) y)

omit [DiscreteTopology S] in
theorem pairing_cont_right (hf : WAP f) (x : chart (Function.swap (mat f))) :
    Continuous (pairing f x) := by
  rw [(chart_quotient (matBound f)).continuous_iff]
  simp only [Function.comp_def,pairing_right hf]
  exact continuous_bLim (chart_bound (rowBound f) x)

omit [DiscreteTopology S] in
theorem pairing_bound (x : chart (Function.swap (mat f))) (y : chart (mat f)) :
    ‖pairing f x y‖ ≤ ‖f‖ := bLim_norm (chart_bound (matBound f) y) _

omit [DiscreteTopology S] in
theorem pairing_eval (hf : WAP f) (s t : S) :
    pairing f (chartPoint (Function.swap (mat f)) s) (chartPoint (mat f) t) = f (s*t) := by
  rw [show chartPoint (Function.swap (mat f)) s = chartProj _ (pure s) from rfl,
      pairing_left hf,bLim_pure,chartPoint_val]
  rfl

variable [Countable S]

/-- The second comparison follows by Fubini on the two charts. The mean
dominating the marginal supplies the lower bound in one order, and right
invariance on WAP functions evaluates the integral in the other. -/
theorem majorant (m : Mean S) (hm : WAPInvariant m) (hf : WAP f)
    (B : Set S) (hb : ∀ x, ind B x ≤ f x) : dmp B ≤ m.M f := by
  obtain ⟨q,hq⟩ := dominating_mean B
  let X := chart (Function.swap (mat f))
  let Y := chart (mat f)
  have : CompactSpace X := chart_compact (rowBound f)
  have : CompactSpace Y := chart_compact (matBound f)
  let i := chartPoint (Function.swap (mat f))
  let j := chartPoint (mat f)
  obtain ⟨μ,hμ⟩ := realize m i
  obtain ⟨ν,hν⟩ := realize q j
  let P := pairing f
  have hleft (y : Y) : Continuous (fun x => P x y) := pairing_cont_left hf y
  have hright (x : X) : Continuous (P x) := pairing_cont_right hf x
  have hI : Integrable (Function.uncurry P) ((μ : Measure X).prod (ν : Measure Y)) := by
    have hmeas := measurable_uncurry_of_continuous_of_measurable (u := P)
      hleft (fun x => (hright x).measurable)
    exact Integrable.of_bound hmeas.aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun z => pairing_bound z.1 z.2)
  have hF : Continuous (fun x : X => ∫ y, P x y ∂(ν : Measure Y)) :=
    continuous_of_dominated (F := P) (fun x => (hright x).aestronglyMeasurable)
      (fun x => Eventually.of_forall fun y => pairing_bound x y) (integrable_const ‖f‖)
      (Eventually.of_forall hleft)
  have hG : Continuous (fun y : Y => ∫ x, P x y ∂(μ : Measure X)) :=
    continuous_of_dominated (F := fun y x => P x y) (fun y => (hleft y).aestronglyMeasurable)
      (fun y => Eventually.of_forall fun x => pairing_bound x y) (integrable_const ‖f‖)
      (Eventually.of_forall hright)
  have hlow (x : X) : dmp B ≤ ∫ y, P x y ∂(ν : Measure Y) := by
    apply (chart_dense (rowBound f)).induction_on
      (p := fun z => dmp B ≤ ∫ y, P z y ∂(ν : Measure Y)) x (isClosed_le continuous_const hF)
    intro s
    rw [hν _ (hright _)]
    apply (hq s).trans
    apply q.mono
    intro t
    change ind B (s*t) ≤ P (i s) (j t)
    exact (hb _).trans (pairing_eval hf s t).ge
  have heq (y : Y) : (∫ x, P x y ∂(μ : Measure X)) = m.M f := by
    apply (chart_dense (matBound f)).induction_on
      (p := fun z => (∫ x, P x z ∂(μ : Measure X)) = m.M f) y (isClosed_eq hG continuous_const)
    intro t
    rw [hμ _ (hleft _)]
    refine Eq.trans ?_ (hm f hf t).2
    apply congrArg m.M
    ext s
    exact pairing_eval hf s t
  have hle := integral_mono (μ := (μ : Measure X)) (integrable_const (dmp B))
    (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hlow
  rw [integral_integral_swap hI] at hle
  simpa only [heq, integral_const,probReal_univ,one_smul] using hle

end Pairing

omit [DiscreteTopology S] in
theorem wap_const (r : ℝ) : WAP (BoundedContinuousFunction.const S r) := by
  intro p q
  have h (u : Ultrafilter S) : bLim (fun _ => r) u = r := bLim_of_tendsto tendsto_const_nhds
  change bLim (fun _ => bLim (fun _ => r) q) p = bLim (fun _ => bLim (fun _ => r) p) q
  simp only [h]

omit [Monoid S] in
theorem ind_nonneg (B : Set S) (x : S) : 0 ≤ ind B x := by
  by_cases hx : x ∈ B <;> simp [ind_apply,hx]

omit [Monoid S] in
theorem ind_le_one (B : Set S) (x : S) : ind B x ≤ 1 := by
  by_cases hx : x ∈ B <;> simp [ind_apply,hx]

variable [Countable S]

/-- Comparison with lower and upper weakly almost periodic content in §2.5. -/
theorem wap_bounds (m : Mean S) (hm : WAPInvariant m) (B : Set S) :
    lowerWAP m B ≤ dmp B ∧ dmp B ≤ upperWAP m B := by
  constructor
  · refine csSup_le ⟨_,_,wap_const 0,ind_nonneg B,rfl⟩ ?_
    rintro _ ⟨f,hf,hb,rfl⟩
    exact minorant f m hm hf B hb
  · refine le_csInf ⟨_,_,wap_const 1,ind_le_one B,rfl⟩ ?_
    rintro _ ⟨f,hf,hb,rfl⟩
    exact majorant m hm hf B hb

theorem wap_indicator (m : Mean S) (hm : WAPInvariant m) (B : Set S) (hB : WAP (ind B)) :
    dmp B = m.M (ind B) :=
  le_antisymm (majorant m hm hB B (fun _ => le_rfl))
    (minorant _ m hm hB B (fun _ => le_rfl))

omit [Countable S] [DiscreteTopology S] in
theorem wap_compl {f : S →ᵇ ℝ} (hf : WAP f) : WAP (1 - f) := by
  refine hf.orbit (fun y => 1 - y.val 1) (continuous_const.sub (coord_continuous 1)) ?_
  intro t
  change 1 - f t = 1 - (chartPoint (mat f) t).val 1
  rw [chartPoint_val,mat,one_mul]

theorem lowerWAP_nonneg (m : Mean S) (hm : WAPInvariant m) (B : Set S) :
    0 ≤ lowerWAP m B := by
  refine le_csSup ⟨dmp B,?_⟩ ⟨_,wap_const 0,ind_nonneg B,m.const_value 0⟩
  rintro _ ⟨f,hf,hb,rfl⟩
  exact minorant _ m hm hf B hb

theorem upperWAP_le_one (m : Mean S) (hm : WAPInvariant m) (B : Set S) :
    upperWAP m B ≤ 1 := by
  refine csInf_le ⟨dmp B,?_⟩ ⟨_,wap_const 1,ind_le_one B,m.const_value 1⟩
  rintro _ ⟨f,hf,hb,rfl⟩
  exact majorant m hm hf B hb

theorem lowerWAP_zero (m : Mean S) (hm : WAPInvariant m) (B : Set S) (h : dmp Bᶜ = 1) :
    lowerWAP m B = 0 := by
  apply le_antisymm _ (lowerWAP_nonneg m hm B)
  refine csSup_le ⟨_,_,wap_const 0,ind_nonneg B,rfl⟩ ?_
  rintro _ ⟨f,hf,hb,rfl⟩
  have hcomp : ∀ x, ind Bᶜ x ≤ (1 - f) x := by
    intro x
    have hh := hb x
    by_cases hx : x ∈ B <;> simp [ind_apply,hx] at hh ⊢ <;> linarith
  have hle := majorant m hm (wap_compl hf) Bᶜ hcomp
  rw [map_sub,m.normed,h] at hle
  linarith

end Szemeredi.Amenable
end
end

/-! ## Annuli -/

section
noncomputable section
open Set FreeGroup
namespace Szemeredi.Annuli
variable {α : Type*} [DecidableEq α]

/-- Triangular numbers marking the annulus boundaries. -/
def boundary (n : ℕ) := ∑ j ∈ Finset.range n, (j + 1)

theorem boundary_succ (n : ℕ) : boundary (n+1) = boundary n + (n+1) :=
  Finset.sum_range_succ _ _

theorem boundary_twice (n : ℕ) : 2 * boundary n = n*(n+1) := by
  induction n with
  | zero => simp [boundary]
  | succ n ih =>
    rw [boundary_succ,mul_add,ih]
    ring

theorem boundary_eq (n : ℕ) : boundary n = n*(n+1)/2 := by
  rw [← boundary_twice,Nat.mul_div_cancel_left _ (by decide)]

theorem boundary_strict : StrictMono boundary :=
  strictMono_nat_of_lt_succ fun n => by rw [boundary_succ]; omega

theorem boundary_ge (n : ℕ) : n ≤ boundary n := by
  cases n with
  | zero => omega
  | succ n => rw [boundary_succ]; omega

/-- The example specializes to the two-generator free group using α = Fin 2. -/
def retained (α : Type*) [DecidableEq α] : Set (FreeGroup α) :=
  {x | ∃ j, boundary (2*j) ≤ x.norm ∧ x.norm < boundary (2*j+1)}

theorem gap {x : FreeGroup α} {i : ℕ} (hl : boundary (2*i+1) ≤ x.norm)
    (hu : x.norm < boundary (2*i+1+1)) : x ∉ retained α := by
  rintro ⟨j,hj,hj'⟩
  rcases le_or_gt j i with h|h
  · have h₁ := boundary_strict.monotone (show 2*j+1 ≤ 2*i+1 by omega)
    omega
  · have h₁ := boundary_strict.monotone (show 2*i+1+1 ≤ 2*j by omega)
    omega

theorem fit [Nonempty α] (F : Finset (FreeGroup α)) (n : ℕ)
    (hn : 2 * F.sup FreeGroup.norm ≤ n) :
    ∃ t : FreeGroup α, ∀ a ∈ F, boundary n ≤ (a*t).norm ∧ (a*t).norm < boundary (n+1) := by
  obtain ⟨t,ht⟩ := FreeGroup.norm_surjective (α := α) (boundary n + F.sup FreeGroup.norm)
  refine ⟨t,fun a ha => ?_⟩
  have h₁ := FreeGroup.norm_mul_le a t
  have h₂ := FreeGroup.norm_mul_le a⁻¹ (a*t)
  rw [inv_mul_cancel_left,FreeGroup.norm_inv_eq] at h₂
  have h₃ := Finset.le_sup (f := FreeGroup.norm) ha
  rw [boundary_succ]
  omega

theorem retained_thick [Nonempty α] : RightThick (retained α) := by
  intro F
  obtain ⟨t,ht⟩ := fit F (2*F.sup FreeGroup.norm) le_rfl
  exact ⟨t,fun a ha => ⟨F.sup FreeGroup.norm,ht a ha⟩⟩

theorem removed_thick [Nonempty α] : RightThick (retained α)ᶜ := by
  intro F
  obtain ⟨t,ht⟩ := fit F (2*F.sup FreeGroup.norm+1) (by omega)
  exact ⟨t,fun a ha => gap (ht a ha).1 (ht a ha).2⟩

local instance wordCountable [Countable α] : Countable (FreeGroup α) :=
  inferInstanceAs (Countable (Quot _))

theorem full_density [Countable α] [Nonempty α] :
    dmp (retained α) = 1 ∧ dmp (retained α)ᶜ = 1 :=
  ⟨(dmp_one_iff _).mpr retained_thick,(dmp_one_iff _).mpr removed_thick⟩

theorem extreme_contents [Countable α] [Nonempty α]
    [TopologicalSpace (FreeGroup α)] [DiscreteTopology (FreeGroup α)]
    (m : Amenable.Mean (FreeGroup α)) (hm : Amenable.WAPInvariant m) :
    dmp (retained α) = 1 ∧ Amenable.lowerWAP m (retained α) = 0 ∧
      Amenable.upperWAP m (retained α) = 1 := by
  obtain ⟨hB,hD⟩ := full_density (α := α)
  exact ⟨hB,Amenable.lowerWAP_zero m hm _ hD,
    le_antisymm (Amenable.upperWAP_le_one m hm _) (hB.ge.trans (Amenable.wap_bounds m hm _).2)⟩

/-- Cyclic reduction gives a lower bound for the lengths of powers. -/
theorem power_length {a : FreeGroup α} (ha : a ≠ 1) (n : ℕ) :
    n ≤ (a^n).norm := by
  have hne : reduceCyclically a.toWord ≠ [] := by
    intro h
    have h' := congrArg FreeGroup.mk
      (reduceCyclically.conj_conjugator_reduceCyclically a.toWord)
    rw [h, List.append_nil, ← mul_mk, ← inv_mk, mul_inv_cancel, mk_toWord] at h'
    exact ha h'.symm
  have hpos : 0 < (reduceCyclically a.toWord).length := List.length_pos_of_ne_nil hne
  by_cases hn : n = 0
  · omega
  rw [FreeGroup.norm, toWord_pow, reduceCyclically.reduce_flatten_replicate isReduced_toWord,
    ite_eq_right hn,List.length_append,List.length_append,List.length_flatten,
    List.map_replicate,List.sum_replicate,smul_eq_mul]
  have := Nat.le_mul_of_pos_right n hpos
  omega

/-- Every nonconstant ray leaves the retained annuli. -/
theorem escape (w a : FreeGroup α) (ha : a ≠ 1) :
    ∃ n : ℕ, w*a^n ∉ retained α := by
  let j := w.norm + a.norm
  let L := boundary (2*j+1)
  have hw : w.norm < L := by
    have := boundary_ge (2*j+1)
    unfold L
    have hle : w.norm ≤ j := Nat.le_add_right _ _
    omega
  have h : ∃ n : ℕ, L ≤ (w*a^n).norm := by
    let n := L + w.norm
    have h₁ := FreeGroup.norm_mul_le w⁻¹ (w*a^n)
    rw [inv_mul_cancel_left,FreeGroup.norm_inv_eq] at h₁
    have h₂ := power_length ha n
    refine ⟨n,?_⟩
    unfold n at *
    omega
  have hn : Nat.find h ≠ 0 := by
    intro h0
    have := Nat.find_spec h
    rw [h0,pow_zero,mul_one] at this
    omega
  refine ⟨Nat.find h,gap (i := j) (Nat.find_spec h) ?_⟩
  have hmin := Nat.find_min h (m := Nat.find h - 1) (by omega)
  have hmul := FreeGroup.norm_mul_le (w*a^(Nat.find h - 1)) a
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)] at hmul
  rw [boundary_succ (2*j+1)]
  change (w*a^Nat.find h).norm < L + (2*j+1+1)
  have hj : a.norm ≤ j := Nat.le_add_left _ _
  omega

theorem no_coset (w : FreeGroup α) (H : Subgroup (FreeGroup α)) (hH : H ≠ ⊥) :
    ∃ x ∈ H, w*x ∉ retained α := by
  obtain ⟨a,ha⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hH
  obtain ⟨n,hn⟩ := escape w a.val (fun he => ha (Subtype.ext he))
  exact ⟨a.val ^ n,H.pow_mem a.property n,hn⟩

end Szemeredi.Annuli
end
end

/-! ## Backward -/

section
noncomputable section
open MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Backward
attribute [local instance] Ultrafilter.mul


/-! Backward recovery, in real L². The probability space need not be standard. -/

abbrev H {X : Type*} [MeasurableSpace X] (μ : Measure X) := Lp ℝ 2 μ

variable {X : Type*} {m : MeasurableSpace X} [m₀ : MeasurableSpace X] {μ : Measure X}

def Q (hm : m ≤ m₀) : H μ →L[ℝ] H μ :=
  (lpMeas ℝ ℝ m 2 μ).subtypeL.comp (condExpL2 ℝ ℝ hm)

def U {T : X → X} (hT : MeasurePreserving T μ μ) : H μ →ₗᵢ[ℝ] H μ :=
  Lp.compMeasurePreservingₗᵢ ℝ T hT

def D (hm : m ≤ m₀) {T : X → X} (hT : MeasurePreserving T μ μ) : H μ →L[ℝ] H μ :=
  (Q hm).comp (U hT).toContinuousLinearMap - (U hT).toContinuousLinearMap.comp (Q hm)

variable (hm : m ≤ m₀) {T : X → X} (hT : MeasurePreserving T μ μ) {B : ℝ}

theorem D_apply (x : H μ) : D hm hT x = Q hm (U hT x) - U hT (Q hm x) := rfl

theorem Q_base (x : H μ) : AEStronglyMeasurable[m] (Q hm x) μ :=
  aestronglyMeasurable_condExpL2 (𝕜 := ℝ) hm x

theorem Q_norm (x : H μ) : ‖Q hm x‖ ≤ ‖x‖ := norm_condExpL2_coe_le (𝕜 := ℝ) hm x

theorem U_ae (x : H μ) : U hT x =ᵐ[μ] x ∘ T := Lp.coeFn_compMeasurePreserving x hT

theorem D_norm (x : H μ) : ‖D hm hT x‖ ≤ 2 * ‖x‖ := by
  rw [D_apply]
  refine (norm_sub_le _ _).trans ((add_le_add (Q_norm hm _) (le_refl _)).trans ?_)
  rw [(U hT).norm_map, (U hT).norm_map, two_mul]
  exact add_le_add le_rfl (Q_norm hm _)

theorem energy_ineq (x : H μ) :
    ‖D hm hT x‖ ^ 2 ≤ ‖Q hm (U hT x)‖ ^ 2 - ‖Q hm x‖ ^ 2 +
    2 * ‖x‖ * ‖U hT (Q hm x) - Q hm (U hT (Q hm x))‖ := by
  have h₁ : ⟪Q hm (U hT x), U hT (Q hm x)⟫ =
      ⟪U hT x, Q hm (U hT (Q hm x))⟫ :=
    inner_condExpL2_left_eq_right (𝕜 := ℝ) hm
  have h₂ : ⟪x, Q hm x⟫ = ‖Q hm x‖ ^ 2 :=
    (inner_condExpL2_eq_inner_fun (𝕜 := ℝ) hm x _ (Q_base hm x)).symm.trans
      (real_inner_self_eq_norm_sq _)
  have h := real_inner_le_norm (U hT x) (U hT (Q hm x) - Q hm (U hT (Q hm x)))
  rw [inner_sub_right, (U hT).inner_map_map, h₂, (U hT).norm_map] at h
  rw [D_apply, norm_sub_sq_real, h₁, (U hT).norm_map]
  linarith

def Bdd (B : ℝ) (f : H μ) := ∀ᵐ x ∂μ, ‖f x‖ ≤ B

def Product (z c x : H μ) := (z : X → ℝ) =ᵐ[μ] (c : X → ℝ) * (x : X → ℝ)

theorem Bdd.shift {x : H μ} (hx : Bdd B x) : Bdd B (U hT x) := by
  filter_upwards [U_ae hT x, hT.quasiMeasurePreserving.ae hx] with a ha hb
  rw [ha]
  exact hb

theorem Product.shift {z c x : H μ} (hz : Product z c x) :
    Product (U hT z) (U hT c) (U hT x) := by
  filter_upwards [U_ae hT z, U_ae hT c, U_ae hT x, hT.quasiMeasurePreserving.ae_eq_comp hz]
    with a ha hb hc hd
  rw [Pi.mul_apply, ha, hb, hc]
  exact hd

theorem exists_product {c : H μ} (hc : Bdd B c) (x : H μ) :
    ∃ z : H μ, Product z c x := by
  have h : MemLp ((c : X → ℝ) * (x : X → ℝ)) 2 μ := by
    refine (Lp.memLp x).of_le_mul (c := B)
      ((Lp.aestronglyMeasurable c).mul (Lp.aestronglyMeasurable x)) ?_
    filter_upwards [hc] with y hy
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  exact ⟨h.toLp _, h.coeFn_toLp⟩

theorem Product.change_right {u v c x y : H μ} (hu : Product u c x) (hv : Product v c y)
    (hc : Bdd B c) : ‖u - v‖ ≤ B * ‖x - y‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hu, hv, hc, Lp.coeFn_sub u v, Lp.coeFn_sub x y] with t h₁ h₂ h₃ h₄ h₅
  rw [h₄, h₅, Pi.sub_apply, Pi.sub_apply, h₁, h₂, Pi.mul_apply, Pi.mul_apply, ← mul_sub,
    norm_mul]
  exact mul_le_mul_of_nonneg_right h₃ (norm_nonneg _)

theorem Product.comm {z c x : H μ} (hz : Product z c x) : Product z x c := by
  unfold Product
  rw [mul_comm]
  exact hz

variable [IsProbabilityMeasure μ]

theorem Q_ae (x : H μ) : Q hm x =ᵐ[μ] μ[x|m] := by
  have h := (Lp.memLp x).condExpL2_ae_eq_condExp (𝕜 := ℝ) hm
  rw [Lp.toLp_coeFn] at h
  exact h

theorem Bdd.cond {x : H μ} (hx : Bdd B x) : Bdd B (Q hm x) := by
  filter_upwards [Q_ae hm x, ae_bdd_norm_condExp_of_ae_bdd_norm (m := m) hx] with y hy hz
  rw [hy]
  exact hz

theorem Product.cond {z c x : H μ} (hz : Product z c x)
    (hc : AEStronglyMeasurable[m] c μ) : Product (Q hm z) c (Q hm x) := by
  have h₁ := ((Lp.memLp z).integrable one_le_two).congr hz
  have h₂ := (Lp.memLp x).integrable one_le_two
  exact (Q_ae hm z).trans ((condExp_congr_ae hz).trans
    ((condExp_mul_of_aestronglyMeasurable_left hc h₁ h₂).trans
      (EventuallyEq.rfl.mul (Q_ae hm x).symm)))

/-- Pulling a base coefficient through the commutator costs two base errors. -/
theorem product_ineq {z c x : H μ} (hz : Product z c x)
    (hc : AEStronglyMeasurable[m] c μ) (b : Bdd B c) (a : Bdd B x) :
    ‖D hm hT z‖ ≤ 2 * B * ‖U hT c - Q hm (U hT c)‖ + B * ‖D hm hT x‖ := by
  have hb := (b.shift hT).cond hm
  obtain ⟨v, hv⟩ := exists_product hb (U hT x)
  obtain ⟨w, hw⟩ := exists_product hb (U hT (Q hm x))
  have h₁ : ‖Q hm (U hT z) - Q hm v‖ ≤ B * ‖U hT c - Q hm (U hT c)‖ := by
    rw [← map_sub]
    exact (Q_norm hm _).trans
      ((hz.shift hT).comm.change_right hv.comm (a.shift hT))
  have h₂ := (hv.cond hm (Q_base hm _)).change_right hw hb
  have h₃ := ((hz.cond hm hc).shift hT).comm.change_right hw.comm ((a.cond hm).shift hT)
  have h₄ := norm_sub_le_norm_sub_add_norm_sub (Q hm (U hT z)) (Q hm v) (U hT (Q hm z))
  have h₅ := norm_sub_le_norm_sub_add_norm_sub (Q hm v) w (U hT (Q hm z))
  rw [norm_sub_rev w] at h₅
  rw [D_apply, D_apply]
  linarith

variable {S : Type*} [Semigroup S] {R : S → X → X}
  (hR : ∀ s, MeasurePreserving (R s) μ μ) (q : Ultrafilter S)

/-- Asymptotic invariance of the bounded base functions. -/
def Stable (hm : m ≤ m₀) : Prop :=
  ∀ (c : H μ) (B : ℝ), AEStronglyMeasurable[m] c μ → Bdd B c →
    Tendsto (fun t => ‖U (hR t) c - Q hm (U (hR t) c)‖) q (𝓝 0)

/-- Real backward recovery by finite sums, with all bounds depending on the tolerance.
Products are specified almost everywhere, avoiding any total product on L². -/
def Recoverable (f : H μ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (B : ℝ) (e : Fin n → H μ) (c z : Fin n → S → H μ),
      (∀ i, Bdd B (e i)) ∧
      (∀ i s, AEStronglyMeasurable[m] (c i s) μ ∧ Bdd B (c i s) ∧
        Product (z i s) (c i s) (U (hR s) (e i))) ∧
      ∀ᶠ s in q, ‖f - ∑ i, z i s‖ < ε

omit [Semigroup S] [IsProbabilityMeasure μ] in
theorem curry_base (hb : Stable hR q hm) (c : S → H μ)
    (hc : ∀ s, AEStronglyMeasurable[m] (c s) μ) (b : ∀ s, Bdd B (c s)) :
    Tendsto (fun p : S × S => ‖U (hR p.2) (c p.1) - Q hm (U (hR p.2) (c p.1))‖)
      ((q : Filter S).curry (q : Filter S)) (𝓝 0) := by
  refine tendsto_def.mpr fun V hV => ?_
  exact eventually_curry_iff.mpr (Eventually.of_forall fun s =>
    tendsto_def.mp (hb (c s) B (hc s) (b s)) V hV)

omit [IsProbabilityMeasure μ] in
theorem U_mul (hmul : ∀ s t, R (s * t) = R s ∘ R t) (s t : S) (e : H μ) :
    U (hR t) (U (hR s) e) = U (hR (s * t)) e := by
  apply Lp.ext
  exact ((U_ae (hR t) _).trans ((hR t).quasiMeasurePreserving.ae_eq_comp
    (U_ae (hR s) _))).trans (by
      apply EventuallyEq.trans _ (U_ae (hR (s * t)) e).symm
      rw [hmul]; exact EventuallyEq.rfl)

/-- Every fixed bounded vector has asymptotically vanishing commutator after one
preliminary translation, in the iterated ultrafilter limit. -/
theorem shifted_error (hq : q * q = q) (hmul : ∀ s t, R (s * t) = R s ∘ R t)
    (hb : Stable hR q hm) {e : H μ} (he : Bdd B e) :
    Tendsto (fun p : S × S => ‖D hm (hR p.2) (U (hR p.1) e)‖)
      ((q : Filter S).curry (q : Filter S)) (𝓝 0) := by
  let F := (q : Filter S).curry (q : Filter S)
  let E (s : S) := ‖Q hm (U (hR s) e)‖ ^ 2
  have bounded : (↑(q.map E) : Filter ℝ) ≤ 𝓟 (Set.Icc 0 (‖e‖ ^ 2)) := by
    rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
    refine Eventually.of_forall fun s => ⟨sq_nonneg _, ?_⟩
    exact pow_le_pow_left₀ (norm_nonneg _) ((Q_norm hm _).trans
      (le_of_eq ((U (hR s)).norm_map _))) _
  obtain ⟨l, _, hl⟩ := isCompact_Icc.ultrafilter_le_nhds _ bounded
  rw [Ultrafilter.coe_map] at hl
  have hE : Tendsto E q (𝓝 l) := hl
  have hprod : Tendsto (fun p : S × S => p.1 * p.2) F q := by
    intro V hV
    exact (Ultrafilter.eventually_mul q q (fun s => s ∈ V)).mp (hq.symm ▸ hV)
  have hfst : Tendsto (fun p : S × S => p.1) F q := by
    refine tendsto_def.mpr fun V hV => ?_
    exact eventually_curry_iff.mpr (Eventually.mono hV fun _ hs => Eventually.of_forall fun _ => hs)
  have hdiff : Tendsto (fun p : S × S => E (p.1 * p.2) - E p.1) F (𝓝 0) := by
    simpa only [sub_self, Function.comp_def] using (hE.comp hprod).sub (hE.comp hfst)
  have hbase := curry_base hm hR q hb (fun s => Q hm (U (hR s) e))
    (fun _ => Q_base hm _) (fun s => (he.shift (hR s)).cond hm)
  have hsum := hdiff.add (hbase.const_mul (2 * ‖e‖))
  rw [mul_zero, add_zero] at hsum
  have hs : Tendsto (fun p : S × S => ‖D hm (hR p.2) (U (hR p.1) e)‖ ^ 2) F (𝓝 0) := by
    refine squeeze_zero (fun _ => sq_nonneg _) (fun p => ?_) hsum
    have h := energy_ineq hm (hR p.2) (U (hR p.1) e)
    rw [U_mul hR hmul, (U (hR p.1)).norm_map] at h
    exact h
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

theorem product_error (hq : q * q = q) (hmul : ∀ s t, R (s * t) = R s ∘ R t)
    (hb : Stable hR q hm) {e : H μ} (he : Bdd B e) {c z : S → H μ}
    (hz : ∀ s, AEStronglyMeasurable[m] (c s) μ ∧ Bdd B (c s) ∧
      Product (z s) (c s) (U (hR s) e)) :
    Tendsto (fun p : S × S => ‖D hm (hR p.2) (z p.1)‖)
      ((q : Filter S).curry (q : Filter S)) (𝓝 0) := by
  have h₁ := curry_base hm hR q hb c (fun s => (hz s).1) (fun s => (hz s).2.1)
  have h₂ := shifted_error hm hR q hq hmul hb he
  have h := (h₁.const_mul (2 * B)).add (h₂.const_mul B)
  rw [mul_zero, mul_zero, add_zero] at h
  exact squeeze_zero (fun _ => norm_nonneg _) (fun p =>
    product_ineq hm (hR p.2) (hz p.1).2.2 (hz p.1).1 (hz p.1).2.1 (he.shift (hR p.1))) h

/-- The commutator conclusion of the backward recovery lemma. -/
theorem recoverable_commutes (hq : q * q = q) (hmul : ∀ s t, R (s * t) = R s ∘ R t)
    (hb : Stable hR q hm) {f : H μ} (hf : Recoverable (m := m) hR q f) :
    Tendsto (fun t => ‖Q hm (U (hR t) f) - U (hR t) (Q hm f)‖) q (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ =>
    lt_of_lt_of_le ha (norm_nonneg _), ?_⟩
  intro ε hε
  obtain ⟨n, B, e, c, z, he, hz, happrox⟩ := hf (ε / 4) (by positivity)
  have h := tendsto_finsetSum (f := fun i (p : S × S) => ‖D hm (hR p.2) (z i p.1)‖)
    (a := fun _ : Fin n => (0 : ℝ)) Finset.univ
    (fun i _ => product_error hm hR q hq hmul hb (he i) (hz i))
  rw [Finset.sum_const_zero] at h
  have hsmall := eventually_curry_iff.mp (h.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨s, hs, ht⟩ := (happrox.and hsmall).exists
  filter_upwards [ht] with t hts
  change ‖D hm (hR t) f‖ < ε
  let v := ∑ i, z i s
  have hv : ‖D hm (hR t) v‖ < ε / 2 := by
    dsimp [v]
    rw [map_sum]
    exact lt_of_le_of_lt (norm_sum_le _ _) hts
  have herr := D_norm hm (hR t) (f - v)
  rw [map_sub] at herr
  have htri := norm_sub_le_norm_sub_add_norm_sub (D hm (hR t) f) (D hm (hR t) v) 0
  rw [sub_zero, sub_zero] at htri
  change ‖f - v‖ < ε / 4 at hs
  linarith

end Szemeredi.Backward
end
end

/-! ## Prediction -/

/-!
# The low-complexity prediction bound

For the punctured-array argument we use a finite binary prediction bound
in place of Shannon entropy. At round n, a deterministic predictor uses
only the preceding n symbols. Its number of mistakes is at most four
times the sum of the best codeword's error count and its code length.
-/

section
noncomputable section

namespace Szemeredi.Seeds

open Finset

variable {ι : Type*} [Fintype ι] (E : ι → ℕ → Bool)

def misses (a b : ℕ → Bool) (n : ℕ) : ℕ :=
  ∑ j ∈ range n, if a j = b j then 0 else 1

def weight (x : ℕ → Bool) (n : ℕ) (i : ι) : ℝ :=
  (1/2 : ℝ) ^ misses (E i) x n

def total (x : ℕ → Bool) (n : ℕ) : ℝ := ∑ i, weight E x n i

def ballot (x : ℕ → Bool) (n : ℕ) (b : Bool) : ℝ :=
  ∑ i, if E i n = b then weight E x n i else 0

def forecast (x : ℕ → Bool) (n : ℕ) : Bool :=
  decide (total E x n ≤ 2 * ballot E x n true)

theorem forecast_congr {x y : ℕ → Bool} {n : ℕ} (h : ∀ j < n, x j = y j) :
    forecast E x n = forecast E y n := by
  have hw : weight E x n = weight E y n := by
    funext i
    unfold weight misses
    congr 1
    exact sum_congr rfl fun j hj => by rw [h j (mem_range.mp hj)]
  unfold forecast total ballot
  rw [hw]

private theorem ballot_le (x : ℕ → Bool) (n : ℕ) :
    ballot E x n (x n) ≤ total E x n := by
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  · unfold weight; positivity

private theorem ballot_sum (x : ℕ → Bool) (n : ℕ) :
    ballot E x n true + ballot E x n false = total E x n := by
  unfold ballot total
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases E i n <;> simp

private theorem total_succ (x : ℕ → Bool) (n : ℕ) :
    total E x (n+1) = (1/2 : ℝ) * (total E x n + ballot E x n (x n)) := by
  unfold total ballot
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  unfold weight misses
  rw [sum_range_succ, pow_add]
  by_cases h : E i n = x n <;> simp [h] <;> ring

private theorem total_decay (x : ℕ → Bool) (n : ℕ) :
    total E x n ≤ (Fintype.card ι : ℝ) * (3/4 : ℝ) ^ misses (forecast E x) x n := by
  induction n with
  | zero => simp [misses, total, weight]
  | succ n ih =>
    rw [total_succ, misses, sum_range_succ, pow_add, ← mul_assoc]
    change _ ≤ (Fintype.card ι : ℝ) * (3/4 : ℝ) ^ misses (forecast E x) x n *
      (3/4) ^ (if forecast E x n = x n then 0 else 1 : ℕ)
    split
    · rw [pow_zero, mul_one]
      linarith [ballot_le E x n]
    · rename_i h
      rw [pow_one]
      have hs : 2 * ballot E x n (x n) ≤ total E x n := by
        cases he : x n
        · rw [he] at h
          simp only [forecast, decide_eq_false_iff_not, not_not] at h
          linarith [ballot_sum E x n]
        · rw [he] at h
          simp only [forecast, decide_eq_true_eq, not_le] at h
          exact h.le
      linarith

theorem misses_bound (L : ℕ) (hc : Fintype.card ι ≤ 2 ^ L)
    (x : ℕ → Bool) (n : ℕ) (i : ι) :
    misses (forecast E x) x n ≤ 4 * (L + misses (E i) x n) := by
  let r := misses (E i) x n
  by_contra! h
  have ha : (1/2 : ℝ) ^ r ≤ total E x n :=
    single_le_sum (f := weight E x n) (fun j _ => by unfold weight; positivity) (mem_univ i)
  have hb : (3/4 : ℝ) ^ misses (forecast E x) x n < (1/2 : ℝ) ^ (L+r) := by
    refine lt_of_lt_of_le (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h) ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hc' : (Fintype.card ι : ℝ) ≤ 2 ^ L := by exact_mod_cast hc
  apply (ha.trans (total_decay E x n)).not_gt
  calc
    _ ≤ (2 : ℝ) ^ L * (3/4 : ℝ) ^ misses (forecast E x) x n :=
      mul_le_mul_of_nonneg_right hc' (by positivity)
    _ < (2 : ℝ) ^ L * (1/2 : ℝ) ^ (L+r) := mul_lt_mul_of_pos_left hb (by positivity)
    _ = (1/2 : ℝ) ^ r := by rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num

end Szemeredi.Seeds
end
end

/-! ## Simplex -/

/-! # The affine minorant argument of Appendix A -/
section
noncomputable section
open Set MeasureTheory
namespace Szemeredi.Simplex
universe u v

/-- An edge is indexed by the omitted part and its k vertices. -/
abbrev Edge (k n : ℕ) := Fin (k+1) × (Fin k → Fin n)

structure Graph (k : ℕ) where
  n : ℕ
  hn : 0 < n
  edges : Finset (Edge k n)

variable {k : ℕ} (H : Graph k)

def face (x : Fin (k+1) → Fin H.n) (i : Fin (k+1)) : Edge k H.n :=
  (i, x ∘ i.succAbove)

def simplices : Finset (Fin (k+1) → Fin H.n) := by
  classical
  exact Finset.univ.filter (fun x => ∀ i, face H x i ∈ H.edges)

def covers (D : Finset (Edge k H.n)) : Prop :=
  ∀ x ∈ simplices H, ∃ i, face H x i ∈ D

def costs : Set ℕ := {a | ∃ D, covers H D ∧ D.card = a}

theorem feasible : H.n ^ k ∈ costs H := by
  classical
  let e : (Fin k → Fin H.n) ↪ Edge k H.n :=
    ⟨fun y => (0,y),fun _ _ he => congrArg Prod.snd he⟩
  refine ⟨Finset.univ.map e, fun x _ => ⟨0,?_⟩,?_⟩
  · exact Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩
  · simp

/-- Allowing superfluous deletions of absent edges does not change the minimum. -/
def d := (sInf (costs H) : ℕ) / ((H.n : ℝ) ^ k)
def t := ((simplices H).card : ℝ) / ((H.n : ℝ) ^ (k+1))

theorem d_nonneg : 0 ≤ d H := by unfold d; positivity
theorem t_nonneg : 0 ≤ t H := by unfold t; positivity

theorem d_le : d H ≤ 1 := by
  have hn := H.hn
  unfold d
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (Nat.sInf_le (feasible H))

def unitGraph (k : ℕ) : Graph k := by
  classical
  exact ⟨1,one_pos,Finset.univ⟩

theorem unit_cost (k : ℕ) : d (unitGraph k) = 1 := by
  classical
  refine le_antisymm (d_le _) ?_
  have h : 1 ≤ sInf (costs (unitGraph k)) := by
    obtain ⟨D,hD,hc⟩ := Nat.sInf_mem (show (costs (unitGraph k)).Nonempty from ⟨_,feasible _⟩)
    let x : Fin (k+1) → Fin (unitGraph k).n := fun _ => ⟨0,by simp [unitGraph]⟩
    obtain ⟨i,hi⟩ := hD x (by
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => Finset.mem_univ _⟩)
    rw [← hc]
    exact Finset.card_pos.mpr ⟨_,hi⟩
  unfold d
  rw [show (unitGraph k).n = 1 from rfl,Nat.cast_one,one_pow,div_one]
  exact_mod_cast h

def removal (k : ℕ) (u : ℝ) : ℝ := sInf {z | ∃ H : Graph k, u ≤ d H ∧ t H = z}

def lines (k : ℕ) (v : ℝ) : Set ℝ :=
  {z | ∃ a : ℝ, 0 ≤ a ∧ ∃ b : ℝ, (∀ H : Graph k, a * d H + b ≤ t H) ∧ a*v + b = z}

def envelope (k : ℕ) (v : ℝ) := sSup (lines k v)

theorem bounded {v : ℝ} (hv : v ≤ 1) : BddAbove (lines k v) := by
  refine ⟨t (unitGraph k), ?_⟩
  rintro _ ⟨a,ha,b,h,rfl⟩
  specialize h (unitGraph k)
  rw [unit_cost] at h
  exact (add_le_add_left (mul_le_mul_of_nonneg_left hv ha) _).trans h

theorem removal_nonneg {v : ℝ} (hv : v ≤ 1) : 0 ≤ removal k v := by
  apply le_csInf (show {z | ∃ H : Graph k, v ≤ d H ∧ t H = z}.Nonempty from
    ⟨_,unitGraph k,hv.trans (unit_cost k).ge,rfl⟩)
  rintro _ ⟨H,_,rfl⟩
  exact t_nonneg H

theorem basic_bound {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    δ / (2-δ) * removal k (δ/2) ≤ envelope k δ := by
  have he : 0 < 1 - δ / 2 := by linarith
  let R := removal k (δ/2)
  have hR : 0 ≤ R := removal_nonneg (by linarith)
  let a := R / (1 - δ / 2)
  have ha : 0 ≤ a := div_nonneg hR he.le
  apply le_csSup (bounded hd')
  refine ⟨a,ha,-(a*(δ/2)),?_,?_⟩
  · intro T
    by_cases h : δ/2 ≤ d T
    · have hu : R ≤ t T := by
        apply csInf_le _ (show t T ∈ {z | ∃ H : Graph k, δ/2 ≤ d H ∧ t H = z} from
          ⟨T,h,rfl⟩)
        refine ⟨0,?_⟩
        rintro _ ⟨F,_,rfl⟩
        exact t_nonneg _
      have heq : a * (1 - δ / 2) = R := div_mul_cancel₀ _ he.ne'
      nlinarith [mul_le_mul_of_nonneg_left (d_le T) ha]
    · linarith [mul_le_mul_of_nonneg_left (not_le.mp h).le ha, t_nonneg T]
  · have h2 : 0 < 2 - δ := by linarith
    change a*δ + -(a*(δ/2)) = δ / (2-δ) * R
    unfold a
    rw [show 1 - δ/2 = (2-δ)/2 by ring]
    field_simp
    ring

end Szemeredi.Simplex
end
end

/-! ## Recoverable -/

section
noncomputable section

open MeasureTheory Filter
open scoped Topology RealInnerProductSpace NNReal
namespace Szemeredi.Backward

variable {X S : Type*} {m : MeasurableSpace X} [m₀ : MeasurableSpace X] {μ : Measure X}
  {R : S → X → X} (hR : ∀ s, MeasurePreserving (R s) μ μ) (q : Ultrafilter S)


/-! ## Identification of the backward-recoverable real subspace

Finite partitions of the unshifted space allow uniformly bounded Lipschitz
transformations of approximants without a separate polynomial approximation. -/

theorem Bdd.weaken {a b : ℝ} {f : H μ} (hf : Bdd a f) (h : a ≤ b) : Bdd b f :=
  Eventually.mono hf fun _ hx => le_trans hx h

theorem recoverable_add {f g : H μ} (hf : Recoverable (m := m) hR q f)
    (hg : Recoverable (m := m) hR q g) : Recoverable (m := m) hR q (f + g) := by
  intro ε hε
  obtain ⟨n, B, e, c, z, he, hc, hz⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨k, A, u, d, w, hu, hd, hw⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨n + k, max B A, Fin.append e u, Fin.append c d, Fin.append z w, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (m := n) (n := k) ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      exact (he j).weaken (le_max_left _ _)
    · intro j
      rw [Fin.append_right]
      exact (hu j).weaken (le_max_right _ _)
  · intro i
    refine Fin.addCases (m := n) (n := k) ?_ ?_ i
    · intro j s
      simp only [Fin.append_left]
      exact ⟨(hc j s).1, (hc j s).2.1.weaken (le_max_left _ _), (hc j s).2.2⟩
    · intro j s
      simp only [Fin.append_right]
      exact ⟨(hd j s).1, (hd j s).2.1.weaken (le_max_right _ _), (hd j s).2.2⟩
  · filter_upwards [hz, hw] with s hs ht
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans_lt ((add_lt_add hs ht).trans_eq (add_halves ε))

theorem recoverable_closed : IsClosed {f : H μ | Recoverable (m := m) hR q f} := by
  refine isClosed_of_closure_subset ?_
  intro f hf ε hε
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / 2) (half_pos hε)
  obtain ⟨n, B, e, c, z, he, hc, hz⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨n, B, e, c, z, he, hc, ?_⟩
  rw [dist_eq_norm] at hfg
  filter_upwards [hz] with s hs
  exact (norm_sub_le_norm_sub_add_norm_sub _ g _).trans_lt
    ((add_lt_add hfg hs).trans_eq (add_halves ε))

/-- The fixed vectors may be replaced by simple functions with arbitrarily small
additional error, uniformly in the translating element. -/
theorem simple_approx {f : H μ} (hf : Recoverable (m := m) hR q f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (d : Fin n → SimpleFunc X ℝ) (c : Fin n → S → H μ) (v : S → H μ),
      (∀ i s, AEStronglyMeasurable[m] (c i s) μ) ∧
      (∀ s, ∀ᵐ x ∂μ, v s x = ∑ i, c i s x * d i (R s x)) ∧
      ∀ᶠ s in q, ‖f - v s‖ < ε := by
  obtain ⟨n, B, e, c, z, _, hc, hz⟩ := hf (ε / 2) (half_pos hε)
  let F (g : Fin n → H μ) := ∑ i, B * ‖e i - g i‖
  have hF : Continuous F := by unfold F; fun_prop
  have hD : DenseRange (Pi.map (fun _ : Fin n => (Subtype.val : Lp.simpleFunc ℝ 2 μ → H μ))) :=
    DenseRange.piMap fun _ => Lp.simpleFunc.denseRange (by simp)
  obtain ⟨u, hu⟩ := hD.exists_mem_open
    (isOpen_lt hF (continuous_const (y := ε / 2))) ⟨e, by simpa [F] using half_pos hε⟩
  change ∑ i, B * ‖e i - (u i : H μ)‖ < ε / 2 at hu
  choose w hw using fun i s => exists_product (hc i s).2.1 (U (hR s) (u i))
  refine ⟨n, fun i => Lp.simpleFunc.toSimpleFunc (u i), c, fun s => ∑ i, w i s,
    fun i s => (hc i s).1, ?_, ?_⟩
  · intro s
    have hi : ∀ᵐ x ∂μ, ∀ i, w i s x =
        c i s x * Lp.simpleFunc.toSimpleFunc (u i) (R s x) := by
      refine ae_all_iff.mpr fun i => ?_
      filter_upwards [hw i s, U_ae (hR s) (u i), (hR s).quasiMeasurePreserving.ae_eq_comp
        (Lp.simpleFunc.toSimpleFunc_eq_toFun (u i))] with x ha hb hd
      rw [ha, Pi.mul_apply, hb]
      exact congrArg (fun t => c i s x * t) hd.symm
    filter_upwards [hi, Lp.coeFn_fun_finsetSum Finset.univ (fun i => w i s)] with x hx hy
    exact hy.trans (Finset.sum_congr rfl fun i _ => hx i)
  · filter_upwards [hz] with s hs
    have hv : ‖∑ i, z i s - ∑ i, w i s‖ < ε / 2 := by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans_lt (lt_of_le_of_lt (Finset.sum_le_sum ?_) hu)
      intro i _
      have h := (hc i s).2.2.change_right (hw i s) (hc i s).2.1
      rw [← map_sub, (U (hR s)).norm_map] at h
      exact h
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
      ((add_lt_add hs hv).trans_eq (add_halves ε))

theorem finite_code {n : ℕ} (d : Fin n → SimpleFunc X ℝ) :
    ∃ (k : ℕ) (key : X → Fin k) (val : Fin k → Fin n → ℝ),
      (∀ i, MeasurableSet {x | key x = i}) ∧ ∀ x i, val (key x) i = d i x := by
  classical
  let K := (i : Fin n) → ↥(d i).range
  let code (x : X) : K := fun i => ⟨d i x, SimpleFunc.mem_range.mpr ⟨x, rfl⟩⟩
  let e := Fintype.equivFin K
  refine ⟨_, fun x => e (code x), fun j i => (e.symm j i).val, ?_, ?_⟩
  · intro j
    have he : {x | e (code x) = j} = ⋂ i, d i ⁻¹' {(e.symm j i).val} := by
      ext x
      simp only [Set.mem_ofPred_eq, ← e.eq_symm_apply, Set.mem_iInter, Set.mem_preimage,
        Set.mem_singleton_iff]
      exact ⟨fun h i => congrArg Subtype.val (congrFun h i),
        fun h => funext fun i => Subtype.ext (h i)⟩
    rw [he]
    exact MeasurableSet.iInter fun i => (d i).measurableSet_fiber _
  · intro x i
    change (e.symm (e (code x)) i).val = d i x
    rw [e.symm_apply_apply]

theorem decode_meas {n : ℕ} {c : Fin n → H μ} (hc : ∀ i, AEStronglyMeasurable[m] (c i) μ)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (v : Fin n → ℝ) :
    AEStronglyMeasurable[m] (fun x => φ (∑ i, c i x * v i)) μ := by
  apply hφ.comp_aestronglyMeasurable
  suffices ∀ I : Finset (Fin n), AEStronglyMeasurable[m] (fun x => ∑ i ∈ I, c i x * v i) μ from
    this Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact aestronglyMeasurable_const
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact ((hc i).mul_const _).add ih

variable [IsProbabilityMeasure μ]

set_option maxHeartbeats 800000 in
/-- Apply a bounded Lipschitz function to a recoverable, using the common finite
partition of the simple test functions to encode its new coefficients. -/
theorem recoverable_lipschitz {f g : H μ} (hf : Recoverable (m := m) hR q f)
    {φ : ℝ → ℝ} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    {B : ℝ} (hB : ∀ x, ‖φ x‖ ≤ B) (hg : (g : X → ℝ) =ᵐ[μ] fun x => φ (f x)) :
    Recoverable (m := m) hR q g := by
  intro ε hε
  have hδ : 0 < ε / (↑L + 1) := by positivity
  obtain ⟨n, d, c, v, hc, hv, hsmall⟩ := simple_approx hR q hf hδ
  obtain ⟨k, key, val, hkey, hval⟩ := finite_code d
  let a (j : Fin k) (s : S) (x : X) := φ (∑ i, c i s x * val j i)
  have ha (j : Fin k) (s : S) : MemLp (a j s) 2 μ :=
    MemLp.of_bound (decode_meas (c := fun i => c i s)
      (fun i => Lp.aestronglyMeasurable _) hφ.continuous (val j)) B (Eventually.of_forall
        fun _ => hB _)
  let b (j : Fin k) (s : S) := (ha j s).toLp (a j s)
  have hba (j : Fin k) (s : S) : b j s =ᵐ[μ] a j s := (ha j s).coeFn_toLp
  have hb (j : Fin k) (s : S) : Bdd (max B 1) (b j s) := by
    filter_upwards [hba j s] with x hx
    rw [hx]
    exact (hB _).trans (le_max_left _ _)
  let e (j : Fin k) : H μ := indicatorConstLp 2 (hkey j) (measure_ne_top μ _) 1
  have he (j : Fin k) : e j =ᵐ[μ] {x | key x = j}.indicator (fun _ => 1) :=
    indicatorConstLp_coeFn
  choose z hz using fun j s => exists_product (hb j s) (U (hR s) (e j))
  refine ⟨k, max B 1, e, b, z, ?_, ?_, ?_⟩
  · intro j
    filter_upwards [he j] with x hx
    rw [hx, Set.indicator]
    split
    · simp
    · simp
  · intro j s
    exact ⟨(decode_meas (c := fun i => c i s) (fun i => hc i s)
      hφ.continuous (val j)).congr (hba j s).symm, hb j s, hz j s⟩
  · filter_upwards [hsmall] with s hs
    have hcalc : ∀ᵐ x ∂μ, ∀ j, z j s x =
        a j s x * {y | key y = j}.indicator (fun _ => 1) (R s x) := by
      refine ae_all_iff.mpr fun j => ?_
      filter_upwards [hz j s, hba j s, U_ae (hR s) (e j),
        (hR s).quasiMeasurePreserving.ae_eq_comp (he j)] with x h₁ h₂ h₃ h₄
      rw [h₁, Pi.mul_apply, h₂, h₃, h₄]
      rfl
    have hsum : ∀ᵐ x ∂μ, (∑ j, z j s : H μ) x = φ (v s x) := by
      filter_upwards [hcalc, Lp.coeFn_fun_finsetSum Finset.univ (fun j => z j s),
        hv s] with x hx hy h
      rw [hy, Finset.sum_eq_single (key (R s x))]
      · rw [hx, Set.indicator_of_mem (show R s x ∈ _ from rfl), mul_one, h]
        simp only [a, hval]
      · intro j _ hj
        rw [hx, Set.indicator_of_notMem (show R s x ∉ _ from Ne.symm hj), mul_zero]
      · simp
    have herr : ‖g - ∑ j, z j s‖ ≤ ↑L * ‖f - v s‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [Lp.coeFn_sub g (∑ j, z j s), Lp.coeFn_sub f (v s), hg, hsum]
        with x h₁ h₂ h₃ h₄
      rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, h₃, h₄]
      exact hφ.norm_sub_le _ _
    have h := (lt_div_iff₀ (show 0 < (↑L : ℝ) + 1 by positivity)).mp hs
    exact herr.trans_lt (by linarith [norm_nonneg (f - v s)])

theorem recoverable_base_bounded {f : H μ} (hf : AEStronglyMeasurable[m] f μ)
    {B : ℝ} (hB : Bdd B f) : Recoverable (m := m) hR q f := by
  intro ε hε
  let e : H μ := Lp.const 2 μ 1
  refine ⟨1, max B 1, fun _ => e, fun _ _ => f, fun _ _ => f, ?_, ?_, ?_⟩
  · intro _
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with x hx
    change ‖(Lp.const 2 μ (1 : ℝ)) x‖ ≤ max B 1
    rw [hx]
    simp
  · intro _ s
    refine ⟨hf, hB.weaken (le_max_left _ _), ?_⟩
    filter_upwards [U_ae (hR s) e, (hR s).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_const 2 μ (1 : ℝ))] with x hx hy
    rw [Pi.mul_apply, hx]
    rw [show (e ∘ R s) x = 1 from hy, mul_one]
  · exact Eventually.of_forall fun _ => by simpa using hε

omit [IsProbabilityMeasure μ] in
theorem norm_sq_integral (u : H μ) :
    ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [Real.inner_apply, sq]

/-- Bounded pointwise convergence suffices to pass to the limit. -/
theorem bounded_limit {g : ℕ → H μ} {f : H μ} {B : ℝ}
    (hB : ∀ n, Bdd B (g n)) (hf : Bdd B f)
    (h : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (f x))) :
    Tendsto g atTop (𝓝 f) := by
  have hs : Tendsto (fun n => ∫ x, ((g n - f : H μ) x) ^ 2 ∂μ) atTop
      (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (B + B) ^ 2)
      (fun n => ((Lp.aestronglyMeasurable (g n - f)).pow _)) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards [hB n, hf, Lp.coeFn_sub (g n) f] with x hg hx hsub
      rw [hsub, Pi.sub_apply, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add hg hx)) _
    · filter_upwards [h, ae_all_iff.mpr fun n => Lp.coeFn_sub (g n) f] with x hx hsub
      simpa only [hsub, Pi.sub_apply, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        using (hx.sub (tendsto_const_nhds (x := f x))).pow 2
  simp only [← norm_sq_integral, integral_zero] at hs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

def ramp (a c : ℝ) (n : ℕ) (x : ℝ) := c * min (max ((n : ℝ) * (x - a)) 0) 1

theorem ramp_bound (a c : ℝ) (n : ℕ) (x : ℝ) : ‖ramp a c n x‖ ≤ ‖c‖ := by
  unfold ramp
  rw [norm_mul]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min (le_max_right _ _) zero_le_one)]
  exact min_le_right _ _

theorem ramp_lipschitz (a c : ℝ) (n : ℕ) :
    LipschitzWith (‖c‖₊ * ‖(n : ℝ)‖₊) (ramp a c n) := by
  have h : LipschitzWith ‖(n : ℝ)‖₊ (fun x : ℝ => (n : ℝ) * (x - a)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, sub_sub_sub_cancel_right, norm_mul]
    exact le_rfl
  have g : LipschitzWith ‖c‖₊ (fun x : ℝ => c * x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul]
    exact le_rfl
  exact g.comp ((h.max_const 0).min_const 1)

theorem ramp_eventually (a c x : ℝ) :
    ∀ᶠ n in atTop, ramp a c n x = if a < x then c else 0 := by
  by_cases h : a < x
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - a))
    filter_upwards [eventually_ge_atTop N] with n hn
    have h' : 1 ≤ (n : ℝ) * (x - a) :=
      (div_lt_iff₀ (sub_pos.mpr h)).mp (hN.trans_le (Nat.cast_le.mpr hn)) |>.le
    rw [ramp, min_eq_right (h'.trans (le_max_left _ _)), mul_one, ite_eq_left h]
  · exact Eventually.of_forall fun n => by
      have h' := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) n)
        (sub_nonpos.mpr (le_of_not_gt h))
      rw [ramp, max_eq_right h', min_eq_left zero_le_one, mul_zero, ite_eq_right h]

variable {A B : Set X}

/-- The real indicator viewed as a member of L². -/
def ind (μ : Measure X) [IsProbabilityMeasure μ] (ha : MeasurableSet A) (c : ℝ) : H μ :=
  indicatorConstLp 2 ha (measure_ne_top μ A) c

theorem ind_ae (ha : MeasurableSet A) (c : ℝ) :
    ind μ ha c =ᵐ[μ] A.indicator (fun _ => c) := indicatorConstLp_coeFn

theorem ind_bdd (ha : MeasurableSet A) (c : ℝ) : Bdd ‖c‖ (ind μ ha c) := by
  filter_upwards [ind_ae (μ := μ) ha c] with x hx
  rw [hx, Set.indicator]
  split <;> simp

def GoodSet (A : Set X) : Prop :=
  ∃ ha : MeasurableSet A, ∀ c, Recoverable (m := m) hR q (ind μ ha c)

theorem base_good (hm : m ≤ m₀) (ha : MeasurableSet[m] A) : GoodSet (m := m) hR q A := by
  refine ⟨hm A ha, fun c => recoverable_base_bounded hR q ?_ (ind_bdd (hm A ha) c)⟩
  exact mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ) |>.mp
    (mem_lpMeas_indicatorConstLp hm ha (measure_ne_top μ A))

theorem good_level {f : H μ} (hf : Recoverable (m := m) hR q f)
    (a : ℝ) (ha : MeasurableSet A) (hA : ∀ᵐ x ∂μ, x ∈ A ↔ a < f x) :
    GoodSet (m := m) hR q A := by
  refine ⟨ha, ?_⟩
  intro c
  have hmem (n : ℕ) : MemLp (fun x => ramp a c n (f x)) 2 μ :=
    MemLp.of_bound ((ramp_lipschitz a c n).continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable f)) ‖c‖ (Eventually.of_forall fun _ => ramp_bound _ _ _ _)
  let u (n : ℕ) := (hmem n).toLp _
  have hu (n : ℕ) : u n =ᵐ[μ] fun x => ramp a c n (f x) := (hmem n).coeFn_toLp
  have hb (n : ℕ) : Bdd ‖c‖ (u n) := by
    filter_upwards [hu n] with x hx
    rw [hx]
    exact ramp_bound _ _ _ _
  have hlim : Tendsto u atTop (𝓝 (ind μ ha c)) := by
    refine bounded_limit hb (ind_bdd _ _) ?_
    filter_upwards [hA, ae_all_iff.mpr hu, ind_ae (μ := μ) ha c] with x hx hy hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ramp_eventually a c (f x)] with n hn
    rw [hy n, hn, hz, Set.indicator]
    split
    · exact (ite_eq_left (hx.mp (by assumption))).symm
    · exact (ite_eq_right (mt hx.mpr (by assumption))).symm
  exact (recoverable_closed (m := m) hR q).mem_of_tendsto hlim
    (Eventually.of_forall fun n =>
      recoverable_lipschitz hR q hf (ramp_lipschitz a c n) (ramp_bound _ _ _) (hu n))

theorem good_union (ha : GoodSet (m := m) hR q A) (hb : GoodSet (m := m) hR q B) :
    GoodSet (m := m) hR q (A ∪ B) := by
  obtain ⟨ha, h⟩ := ha
  obtain ⟨hb, k⟩ := hb
  apply good_level hR q (recoverable_add hR q (h 1) (k 1)) 0 (ha.union hb)
  filter_upwards [ind_ae (μ := μ) ha 1, ind_ae (μ := μ) hb 1,
    Lp.coeFn_add (ind μ ha 1) (ind μ hb 1)] with x hx hy hz
  rw [hz, Pi.add_apply, hx, hy]
  by_cases ha' : x ∈ A <;> by_cases hb' : x ∈ B <;> simp [ha', hb']

theorem good_compl (hm : m ≤ m₀) (ha : GoodSet (m := m) hR q A) :
    GoodSet (m := m) hR q Aᶜ := by
  obtain ⟨ha, h⟩ := ha
  obtain ⟨hb, k⟩ := base_good hR q hm (MeasurableSet.univ (α := X))
  apply good_level hR q (recoverable_add hR q (h (-1)) (k 1)) 0 ha.compl
  filter_upwards [ind_ae (μ := μ) ha (-1), ind_ae (μ := μ) hb 1,
    Lp.coeFn_add (ind μ ha (-1)) (ind μ hb 1)] with x hx hy hz
  rw [hz, Pi.add_apply, hx, hy]
  by_cases hx' : x ∈ A <;> simp [hx']

theorem good_iUnion (A : ℕ → Set X) (hA : ∀ n, GoodSet (m := m) hR q (A n)) :
    GoodSet (m := m) hR q (⋃ n, A n) := by
  have hi : MeasurableSet (⋃ n, A n) := MeasurableSet.iUnion fun n => (hA n).choose
  have hacc (n : ℕ) : GoodSet (m := m) hR q (Set.accumulate A n) := by
    induction n with
    | zero => rw [Set.accumulate_zero_nat]; exact hA 0
    | succ n ih => rw [Set.accumulate_succ]; exact good_union hR q ih (hA _)
  choose ha hs using hacc
  refine ⟨hi, ?_⟩
  intro c
  have hlim : Tendsto (fun n => ind μ (ha n) c) atTop (𝓝 (ind μ hi c)) := by
    refine bounded_limit (fun n => ind_bdd (ha n) c) (ind_bdd hi c) ?_
    filter_upwards [ae_all_iff.mpr (fun n => ind_ae (μ := μ) (ha n) c),
      ind_ae (μ := μ) hi c] with x hx hy
    refine tendsto_const_nhds.congr' ?_
    by_cases hx' : x ∈ ⋃ n, A n
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx'
      filter_upwards [eventually_ge_atTop k] with n hn
      rw [hx n, hy, Set.indicator_of_mem hx',
        Set.indicator_of_mem (Set.mem_accumulate.mpr ⟨k, hn, hk⟩)]
    · exact Eventually.of_forall fun n => by
        change ind μ hi c x = ind μ (ha n) c x
        rw [hx n, hy, Set.indicator_of_notMem hx',
          Set.indicator_of_notMem (show x ∉ Set.accumulate A n from
            fun h => hx' (Set.accumulate_subset_iUnion n h))]
  exact (recoverable_closed (m := m) hR q).mem_of_tendsto hlim
    (Eventually.of_forall fun n => hs n c)

/-- The sub-σ-algebra of recoverable events. -/
@[instance_reducible] def factor (hm : m ≤ m₀) : MeasurableSpace X where
  MeasurableSet' := GoodSet (m := m) hR q
  measurableSet_empty := base_good hR q hm (@MeasurableSet.empty X m)
  measurableSet_compl _ := good_compl hR q hm
  measurableSet_iUnion := good_iUnion hR q

theorem base_le_factor (hm : m ≤ m₀) : m ≤ factor hR q hm :=
  fun _ ha => base_good hR q hm ha

theorem factor_le (hm : m ≤ m₀) : factor hR q hm ≤ m₀ :=
  fun _ ha => (show GoodSet (m := m) hR q _ from ha).choose

/-- The real recoverables are exactly L² of the recoverable factor. -/
theorem recoverable_iff (hm : m ≤ m₀) (f : H μ) :
    Recoverable (m := m) hR q f ↔ f ∈ lpMeas ℝ ℝ (factor hR q hm) 2 μ := by
  rw [mem_lpMeas_iff_aestronglyMeasurable]
  constructor
  · intro hf
    have h : Measurable[factor hR q hm] (f : X → ℝ) := by
      apply measurable_of_Ioi
      intro a
      exact good_level hR q hf a ((Lp.stronglyMeasurable f).measurable measurableSet_Ioi)
        (Eventually.of_forall fun _ => Iff.rfl)
    exact h.stronglyMeasurable.aestronglyMeasurable
  · refine Lp.induction_stronglyMeasurable (factor_le hR q hm) (by simp)
      (Recoverable (m := m) hR q) ?_ ?_ ?_ f
    · intro c A hA hμ
      obtain ⟨ha, h⟩ := (show GoodSet (m := m) hR q A from hA)
      rw [Lp.simpleFunc.coe_indicatorConst]
      exact h c
    · intro _ _ _ _ _ _ _ hf hg
      exact recoverable_add hR q hf hg
    · exact (recoverable_closed (m := m) hR q).preimage continuous_subtype_val

end Szemeredi.Backward
end
end

/-! ## Coin -/

section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Szemeredi.Coin

/-! The fair product law used for the one-sided shift and first-bit flip. -/

def bit : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false

instance bit_probability : IsProbabilityMeasure bit := by
  constructor
  simp only [bit, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]

theorem bit_flip : bit.map Bool.not = bit := by
  have h : Measurable Bool.not := measurable_of_finite _
  unfold bit
  rw [Measure.map_add _ _ h, Measure.map_smul _ h.aemeasurable, Measure.map_smul _ h.aemeasurable,
    Measure.map_dirac' h, Measure.map_dirac' h]
  exact add_comm _ _

def law : ProbabilityMeasure (ℕ → Bool) :=
  ⟨Measure.infinitePi (fun _ : ℕ => bit), inferInstance⟩

theorem first_flip :
    MeasurePreserving (fun (x : ℕ → Bool) n => if n = 0 then !(x n) else x n)
      (law : Measure _) (law : Measure _) := by
  let f (n : ℕ) (b : Bool) := if n = 0 then !b else b
  have hf (n : ℕ) : Measurable (f n) := measurable_of_finite _
  have hb : (fun n => bit.map (f n)) = (fun _ : ℕ => bit) := by
    funext n
    cases n with
    | zero => exact bit_flip
    | succ n => exact Measure.map_id
  refine ⟨Measurable.of_eval fun n => (hf n).comp (measurable_pi_apply n), ?_⟩
  refine (Measure.infinitePi_map_pi (fun _ : ℕ => bit) hf).trans ?_
  change Measure.infinitePi (fun n => bit.map (f n)) = Measure.infinitePi (fun _ : ℕ => bit)
  congr 1

theorem shift :
    MeasurePreserving (fun (x : ℕ → Bool) n => x (n+1)) (law : Measure _) (law : Measure _) :=
  ⟨Measurable.of_eval fun n => measurable_pi_apply (n+1),
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => bit) Nat.succ_injective⟩

theorem fair :
    (law : Measure _).real {x : ℕ → Bool | x 0 = true} = 1 / 2 := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ => bit) 0).measure_preimage
    (s := {true}) (measurableSet_singleton _).nullMeasurableSet
  change ((Measure.infinitePi (fun _ : ℕ => bit)) ((fun x => x 0) ⁻¹' {true})).toReal = _
  rw [h]
  simp [bit, one_div]

theorem exists_law : ∃ μ : ProbabilityMeasure (ℕ → Bool),
    MeasurePreserving (fun (x : ℕ → Bool) n => if n = 0 then !(x n) else x n)
      (μ : Measure _) (μ : Measure _) ∧
    MeasurePreserving (fun (x : ℕ → Bool) n => x (n+1)) (μ : Measure _) (μ : Measure _) ∧
    (μ : Measure _).real {x : ℕ → Bool | x 0 = true} = 1 / 2 :=
  ⟨law, first_flip, shift, fair⟩

end Szemeredi.Coin
end
end

/-! ## Forbidden -/

/-! # Forbidden pairs in monoids and the effect of a right collapse -/
section
noncomputable section
open Set MeasureTheory
namespace Szemeredi
variable {S : Type*} [Monoid S] {B : Set S}

theorem forbidden_disjoint {x y : S} (hB : ∀ t, x*t ∈ B → y*t ∉ B) :
    Disjoint {C : hull B | C.val x = true} {C : hull B | C.val y = true} := by
  classical
  apply Set.disjoint_left.mpr
  intro C hx hy
  obtain ⟨t,ht⟩ := C.property {x,y} (by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact hx
    · exact hy)
  exact hB t (ht x (by simp)) (ht y (by simp))

theorem measurable_coord (B : Set S) (x : S) :
    MeasurableSet {C : hull B | C.val x = true} :=
  (measurableSet_singleton true).preimage
    ((measurable_pi_apply x).comp measurable_subtype_coe)

variable [Countable S]

/-- A pair excluded on every right translate leaves room for at most one half density. -/
theorem forbidden_half {x y : S} (hB : ∀ t, x*t ∈ B → y*t ∉ B) : dmp B ≤ 1/2 := by
  obtain ⟨ν,hi,hm,_⟩ := attaining B
  have hle : (ν : Measure (hull B)).real
    ({C : hull B | C.val x = true} ∪ {C : hull B | C.val y = true}) ≤ 1 :=
    measureReal_le_one
  rw [measureReal_union (forbidden_disjoint hB) (measurable_coord B y),
    marginal hi x,marginal hi y,hm] at hle
  linarith

/-- If a pair is identified by one right multiplier and excluded after another,
its common coordinate marginal must vanish. -/
theorem forbidden_collapse {x y c d : S} (hc : x*c = y*c)
    (hB : ∀ t, x*d*t ∈ B → y*d*t ∉ B) : dmp B = 0 := by
  obtain ⟨ν,hi,hm,_⟩ := attaining B
  let E := {C : hull B | C.val x = true} ∩ {C : hull B | C.val y = true}
  have he : MeasurableSet E := (measurable_coord B x).inter (measurable_coord B y)
  have hd : shift B d ⁻¹' E = ∅ := disjoint_iff_inter_eq_empty.mp (forbidden_disjoint hB)
  have h' : shift B c ⁻¹' E = {C : hull B | C.val (y*c) = true} := by
    ext C
    change (C.val (x*c) = true ∧ C.val (y*c) = true) ↔ _
    rw [hc,and_self]
    rfl
  have h := ((hi c).measureReal_preimage he.nullMeasurableSet).trans
    ((hi d).measureReal_preimage he.nullMeasurableSet).symm
  rw [h',hd,marginal hi (y*c),hm,measureReal_empty] at h
  exact h

theorem forbidden_zero {a c d : S} (hc : a*c = c)
    (hB : ∀ t, d*t ∈ B → (a*d)*t ∉ B) : dmp B = 0 :=
  forbidden_collapse (x := 1) (y := a) (c := c) (d := d) (by rw [one_mul,hc])
    (by rw [one_mul]; exact hB)

end Szemeredi
end
end

/-! ## QuotientExample -/

/-! # Strict pullback in the quotient with ac = c

The auxiliary action on partial binary sequences replaces the zeroth
entry by a blank on reading c. This proves the required separation in
the quotient without having to formalize a rewriting algorithm. -/
section
noncomputable section
open MeasureTheory Set
namespace Szemeredi.QuotientExample

abbrev S := FreeMonoid (Fin 3)
def a : S := FreeMonoid.of 0
def c : S := FreeMonoid.of 1
def d : S := FreeMonoid.of 2
def rel (u v : S) := u = a * c ∧ v = c
abbrev H := PresentedMonoid rel
def π : S →* H := PresentedMonoid.mk rel

theorem onto : Function.Surjective π := PresentedMonoid.surjective_mk
instance : Countable S := FreeMonoid.toList.injective.countable
instance : Countable H := onto.countable

theorem relation : π a * π c = π c := by
  rw [← map_mul]
  exact PresentedMonoid.mk_eq_mk_of_rel (rels := rel) ⟨rfl,rfl⟩

abbrev Y := ℕ → Bool
abbrev Z := ℕ → Option Bool

def act : Fin 3 → Function.End Y
  | 0 => fun x n => if n = 0 then !(x n) else x n
  | 1 => id
  | 2 => fun x n => x (n+1)

def partialAct : Fin 3 → Function.End Z
  | 0 => fun x n => if n = 0 then (x n).map Bool.not else x n
  | 1 => fun x n => if n = 0 then none else x n
  | 2 => fun x n => x (n+1)

def U : S →* Function.End Y := FreeMonoid.lift act

def V : H →* Function.End Z := PresentedMonoid.lift partialAct (rels := rel) (by
  rintro _ _ ⟨rfl,rfl⟩
  funext n i
  change (if i = 0 then (if i = 0 then none else n i).map Bool.not else
    (if i = 0 then none else n i)) = (if i = 0 then none else n i)
  split <;> simp_all)

def fits (x : Y) (y : Z) : Prop := ∀ j, y j = none ∨ y j = some (x j)

theorem simulates (w : S) {x : Y} {y : Z} (h : fits x y) :
    fits (U w x) (V (π w) y) := by
  induction w using FreeMonoid.inductionOn generalizing x y with
  | one => simp only [map_one]; exact h
  | mul u v hu hv =>
    simp only [map_mul]
    exact hu (hv h)
  | of i =>
    change fits (act i x) (partialAct i y)
    intro j
    fin_cases i
    · by_cases hj : j = 0
      · subst j
        rcases h 0 with hj' | hj' <;> simp [act,partialAct,hj']
      · simpa [act,partialAct,hj] using h j
    · by_cases hj : j = 0
      · simp [partialAct,hj]
      · simpa [act,partialAct,hj] using h j
    · exact h (j+1)

theorem no_blanks (w : S) {y : Z} (h : ∀ j, 0 < j → y j ≠ none) :
    ∀ j, 0 < j → V (π w) y j ≠ none := by
  induction w using FreeMonoid.inductionOn generalizing y with
  | one => simp only [map_one]; exact h
  | mul u v hu hv =>
    simp only [map_mul]
    exact hu (hv h)
  | of i =>
    intro j hj
    change partialAct i y j ≠ none
    fin_cases i
    · simpa [partialAct,hj.ne'] using h j hj
    · simpa [partialAct,hj.ne'] using h j hj
    · exact h (j+1) (by omega)

def target (z : Y) : Set H := π '' {w : S | U w z 0 = true}

theorem reads {z : Y} {h : H} (hh : h ∈ target z) :
    V h (some ∘ z) 0 = none ∨ V h (some ∘ z) 0 = some true := by
  obtain ⟨w,hw,rfl⟩ := hh
  change U w z 0 = true at hw
  rw [← hw]
  exact simulates w (y := some ∘ z) (x := z) (fun _ => Or.inr rfl) 0

theorem separated (z : Y) (t : H) (h : π d * t ∈ target z) :
    π a * π d * t ∉ target z := by
  intro h'
  obtain ⟨w,rfl⟩ := onto t
  have H₁ := reads h
  have H₂ := reads h'
  rw [map_mul] at H₁
  rw [map_mul,map_mul] at H₂
  let y := V (π w) (some ∘ z)
  have hy : y 1 ≠ none := no_blanks w (y := some ∘ z) (by simp) 1 (by decide)
  change y 1 = none ∨ y 1 = some true at H₁
  change (y 1).map Bool.not = none ∨ (y 1).map Bool.not = some true at H₂
  rw [H₁.resolve_left hy] at H₂
  simp at H₂


/-- Concatenate a list of all finite words, including empty words. -/
theorem universal : ∃ z : Y, ∀ x : Y, ∀ k : ℕ, ∃ n : ℕ, ∀ j < k, z (j+n) = x j := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat (List Bool)
  let b (n : ℕ) := ∑ i ∈ Finset.range n, (e i).length
  have mono : Monotone b := monotone_nat_of_le_succ (by
    intro n
    simp [b, Finset.sum_range_succ])
  let z : Y := fun i => decide (∃ n j, j < (e n).length ∧ i = j + b n ∧ (e n)[j]? = some true)
  have sep (u v i j : ℕ) (hi : i < (e u).length) (heq : i + b u = j + b v) : v ≤ u := by
    by_contra! hv
    have h := mono (show u+1 ≤ v from hv)
    rw [show b (u+1) = b u + (e u).length from Finset.sum_range_succ _ _] at h
    omega
  refine ⟨z,?_⟩
  intro x k
  obtain ⟨n,hn⟩ := he (List.ofFn (fun i : Fin k => x i.val))
  refine ⟨b n,?_⟩
  intro j hj
  have hjn : j < (e n).length := by simpa [hn] using hj
  have hget : (e n)[j]? = some (x j) := by
    rw [List.getElem?_eq_getElem hjn]
    simp [hn]
  apply Bool.eq_iff_iff.mpr
  simp only [z,decide_eq_true_eq]
  constructor
  · rintro ⟨u,i,hi,heq,hv⟩
    have e1 := sep _ _ _ _ hjn heq
    have e2 := sep _ _ _ _ hi heq.symm
    have : u = n := by omega
    subst u
    have : i = j := by omega
    subst i
    exact Option.some.inj (hget.symm.trans hv)
  · intro hx
    exact ⟨n,j,hjn,rfl,by rw [hget,hx]⟩

theorem depends (w : S) (j : ℕ) : ∃ i : ℕ, ∀ x y : Y, x i = y i → U w x j = U w y j := by
  induction w using FreeMonoid.inductionOn generalizing j with
  | one => exact ⟨j, fun x y he => he⟩
  | of i =>
    change ∃ n, ∀ x y : Y, x n = y n → act i x j = act i y j
    fin_cases i
    · exact ⟨j,fun x y he => by simp only [act,he]⟩
    · exact ⟨j,fun x y he => he⟩
    · exact ⟨j+1,fun x y he => he⟩
  | mul a b ha hb =>
    obtain ⟨l,hl⟩ := ha j
    obtain ⟨i,hi⟩ := hb l
    rw [map_mul]
    exact ⟨i,fun x y he => hl _ _ (hi x y he)⟩

theorem translate (n : ℕ) (z : Y) (j : ℕ) : U (d^n) z j = z (j+n) := by
  induction n generalizing j with
  | zero => rw [pow_zero, map_one, Nat.add_zero]; rfl
  | succ n ih =>
    rw [pow_succ',map_mul]
    change U (d^n) z (j+1) = _
    rw [ih, show j+1+n = j+n.succ by omega]

theorem preserves (w : S) : MeasurePreserving (U w)
    (Coin.law : Measure Y) (Coin.law : Measure Y) := by
  induction w using FreeMonoid.inductionOn with
  | one => rw [map_one]; exact MeasurePreserving.id _
  | of i =>
    change MeasurePreserving (act i) _ _
    fin_cases i
    · exact Coin.first_flip
    · exact MeasurePreserving.id _
    · exact Coin.shift
  | mul a b ha hb => rw [map_mul]; exact ha.comp hb

theorem strict_pullback : ∃ B : Set H, dmp B = 0 ∧ dmp (π ⁻¹' B) = 1/2 := by
  obtain ⟨z,hz⟩ := universal
  refine ⟨target z, forbidden_zero relation (separated z), le_antisymm ?_ ?_⟩
  · apply forbidden_half (x := d) (y := a * d)
    intro t hu hv
    simp only [mem_preimage, map_mul] at hu hv
    exact separated z _ hu hv
  · rw [← Coin.fair]
    apply name_bound (Coin.law : Measure Y) (fun w => U w)
      (fun x => by rw [map_one]; rfl) (fun s t x => by rw [map_mul]; rfl) preserves
      ((measurable_pi_apply 0) (measurableSet_singleton true))
    intro x F hf
    choose i hi using fun w => depends w 0
    obtain ⟨n,hn⟩ := hz x (F.sup i + 1)
    refine ⟨d^n,fun w hw => ⟨w * d^n,?_,rfl⟩⟩
    change U (w * d^n) z 0 = true
    rw [map_mul]
    change U w (U (d^n) z) 0 = true
    rw [hi w _ x (by rw [translate]; exact hn _ (Nat.lt_succ_of_le (Finset.le_sup hw)))]
    exact hf _ hw

end Szemeredi.QuotientExample
end
end

/-! ## Tree -/

/-! # Local minima on a free group -/
section
noncomputable section
open Set FreeGroup MeasureTheory Filter
open scoped ENNReal
namespace Szemeredi.Tree

variable {G : Type*} [Group G] [Countable G]

/-- An exclusion along a single edge bounds the intensity by one half. -/
theorem edge_bound {B : Set G} {a : G} (h : ∀ x ∈ B, a*x ∉ B) :
    dmp B ≤ 1/2 := by
  classical
  obtain ⟨ν,hi,hm,_⟩ := attaining B
  have hd : Disjoint (hit B) (shift B a ⁻¹' hit B) := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    change x.val 1 = true at hx
    change x.val (1*a) = true at hx'
    rw [one_mul] at hx'
    obtain ⟨t,ht⟩ := x.property {1,a} (by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact hx
      · exact hx')
    exact h t (by simpa using ht 1 (by simp)) (ht a (by simp))
  have hE := (hit_clopen B).isClosed.measurableSet
  have hle : (ν : Measure (hull B)).real (hit B ∪ shift B a ⁻¹' hit B) ≤ 1 :=
    measureReal_le_one
  rw [measureReal_union hd (hE.preimage (hi a).measurable),
      (hi a).measureReal_preimage hE.nullMeasurableSet, hm] at hle
  linarith

def coin : Measure Bool :=
  (2:ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

instance coin_prob : IsProbabilityMeasure coin := by
  apply isProbabilityMeasure_iff_real.mpr
  norm_num [coin,measureReal_def,Measure.add_apply,Measure.smul_apply,ENNReal.toReal_add]

theorem coin_mass : coin.real {true} = 1/2 := by
  norm_num [coin,measureReal_def,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply]

theorem coin_preserved (π : Equiv.Perm Bool) : MeasurePreserving π coin coin := by
  have hp := measurable_of_finite π
  refine ⟨hp,?_⟩
  unfold coin
  rw [Measure.map_smul _ hp.aemeasurable,Measure.map_add _ _ hp,Measure.map_dirac,Measure.map_dirac]
  have h : π true ≠ π false := π.injective.ne (by decide)
  cases ht : π true <;> cases hf : π false <;> simp [ht,hf,add_comm] at *

/-- The presence of both classes of a parity homomorphism forces density at least one half. -/
theorem parity_lower (χ : G →* Equiv.Perm Bool) {B : Set G}
    (hp : ∀ (b : Bool) (F : Finset G), (∀ x ∈ F, χ x b = true) →
        ∃ t, ∀ x ∈ F, x*t ∈ B) :
    1/2 ≤ dmp B := by
  rw [← coin_mass]
  exact name_bound coin (fun g b => χ g b) (by simp) (by simp [Equiv.Perm.mul_apply])
    (fun g => coin_preserved (χ g)) (measurableSet_singleton true) hp

variable {α : Type*}

local instance wordCountable [Countable α] : Countable (FreeGroup α) :=
  inferInstanceAs (Countable (Quot _))

def minima (u : FreeGroup α → ℝ) : Set (FreeGroup α) :=
  {x | ∀ a : α, u x < u (of a*x) ∧ u x < u ((of a)⁻¹*x)}

def Independent (F : Set (FreeGroup α)) : Prop :=
  ∀ x ∈ F, ∀ a : α, of a*x ∉ F ∧ (of a)⁻¹*x ∉ F

theorem independent (u : FreeGroup α → ℝ) : Independent (minima u) := by
  intro x hx a
  constructor
  · intro hy
    have h := (hy a).2
    rw [inv_mul_cancel_left] at h
    exact (hx a).1.asymm h
  · intro hy
    have h := (hy a).1
    rw [mul_inv_cancel_left] at h
    exact (hx a).2.asymm h

def parity (α : Type*) : FreeGroup α →* Equiv.Perm Bool :=
  lift (fun _ : α => Equiv.swap true false)

theorem parity_independent (b : Bool) {F : Set (FreeGroup α)}
    (hf : ∀ x ∈ F, parity α x b = true) : Independent F := by
  intro x hx a
  have he := hf x hx
  unfold parity at he
  constructor <;> intro hy <;> have h := hf _ hy <;>
    simp [parity, Equiv.Perm.mul_apply, he] at h

/-- A thresholded labeling is universal if it realizes each finite bit pattern. -/
def Universal (u : G → ℝ) : Prop :=
  ∀ (L W : Finset G), Disjoint L W → ∃ t,
    (∀ x ∈ L, u (x*t) < 1/2) ∧ (∀ x ∈ W, 1/2 ≤ u (x*t))

theorem fit [Fintype α] {u : FreeGroup α → ℝ} (hu : Universal u)
    {F : Finset (FreeGroup α)} (hF : Independent (F : Set (FreeGroup α))) :
    ∃ t, ∀ x ∈ F, x*t ∈ minima u := by
  classical
  let P := F ×ˢ (Finset.univ : Finset α)
  let W := (P.image (fun p => of p.2 * p.1)) ∪ (P.image (fun p => (of p.2)⁻¹ * p.1))
  have hd : Disjoint F W := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    rcases Finset.mem_union.mp hz' with h|h
    · obtain ⟨⟨x,a⟩,hp,rfl⟩ := Finset.mem_image.mp h
      exact (hF x (Finset.mem_product.mp hp).1 a).1 hz
    · obtain ⟨⟨x,a⟩,hp,rfl⟩ := Finset.mem_image.mp h
      exact (hF x (Finset.mem_product.mp hp).1 a).2 hz
  obtain ⟨t,hl,hw⟩ := hu F W hd
  refine ⟨t,fun x hx a => ?_⟩
  have hp : (x,a) ∈ P := Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩
  rw [← mul_assoc,← mul_assoc]
  exact ⟨(hl x hx).trans_le (hw _ (Finset.mem_union_left _ (Finset.mem_image.mpr
    ⟨(x,a),hp,rfl⟩))), (hl x hx).trans_le (hw _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(x,a),hp,rfl⟩)))⟩

theorem hull_iff [Fintype α] {u : FreeGroup α → ℝ} (hu : Universal u)
    (C : FreeGroup α → Bool) :
    C ∈ hull (minima u) ↔ Independent {x | C x = true} := by
  classical
  constructor
  · intro h x hx a
    have hex : ∀ y, C y = true → ∃ t, x*t ∈ minima u ∧ y*t ∈ minima u := by
      intro y hy
      obtain ⟨t,ht⟩ := h {x,y} (by
        intro z hz
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl|rfl
        · exact hx
        · exact hy)
      exact ⟨t,ht x (by simp),ht y (by simp)⟩
    constructor <;> intro hy <;> obtain ⟨t,ht,ht'⟩ := hex _ hy <;> rw [mul_assoc] at ht'
    · exact (independent u _ ht a).1 ht'
    · exact (independent u _ ht a).2 ht'
  · intro h F hF
    apply fit hu
    intro x hx a
    exact ⟨fun hy => (h x (hF x hx) a).1 (hF _ hy),
           fun hy => (h x (hF x hx) a).2 (hF _ hy)⟩

theorem density [Fintype α] [Nonempty α] {u : FreeGroup α → ℝ} (hu : Universal u) :
    dmp (minima u) = 1/2 := by
  obtain ⟨a⟩ := ‹Nonempty α›
  apply le_antisymm (edge_bound (a := of a) (fun x hx => (independent u x hx a).1))
  exact parity_lower (parity α) (fun b F hf => fit hu (parity_independent b hf))

end Szemeredi.Tree
end
end

/-! ## TreeLaw -/

/-! # Recurrence of finite independent label patterns, including on prescribed rays -/
section
noncomputable section
open Set FreeGroup MeasureTheory Filter ProbabilityTheory
open scoped ENNReal
namespace Szemeredi.Tree

variable {Ω G α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  [Group G]

theorem trial_success (E : ℕ → Set Ω) (hm : ∀ n, MeasurableSet (E n))
    (hi : iIndepSet E μ) {p : ℝ} (hp : 0 < p) (h : ∀ n, μ.real (E n) = p) :
    ∀ᵐ ω ∂μ, ∃ n, ω ∈ E n := by
  have hle : 0 ≤ 1-p := sub_nonneg.mpr ((h 0).symm.le.trans measureReal_le_one)
  rw [ae_iff, ← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  refine ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hle (by linarith))
    (Eventually.of_forall fun n => ?_)
  have he := (iIndepSet_iff E μ).mp hi (Finset.range n) (f := fun i => (E i)ᶜ)
    (fun i _ => (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton (E i))).compl)
  apply (measureReal_mono (μ := μ) (s₁ := {ω | ¬ ∃ i, ω ∈ E i})
    (s₂ := ⋂ i ∈ Finset.range n, (E i)ᶜ)
    (fun ω hω => mem_iInter₂.mpr fun i _ hiω => hω ⟨i,hiω⟩)).trans
  rw [measureReal_def,he,ENNReal.toReal_prod]
  simp only [← measureReal_def,probReal_compl_eq_one_sub (hm _),h,
    Finset.prod_const,Finset.card_range,le_refl]

/-- Infinitely many pairwise disjoint placements of one finite window, with prescribed
multipliers in any fixed infinite set. -/
theorem placements (F : Finset G) {T : Set G} (hT : T.Infinite) :
    ∃ t : ℕ → G, (∀ n, t n ∈ T) ∧
      Function.Injective (fun p : ℕ × ↥F => p.2.val * t p.1) := by
  classical
  let R (t u : G) := ∀ a ∈ F, ∀ b ∈ F, a*t ≠ b*u
  have step : ∀ s : Finset G, (∀ t ∈ s, t ∈ T) → ∃ u ∈ T, ∀ t ∈ s, R t u := by
    intro s _
    let L := s.biUnion (fun t => (F ×ˢ F).image (fun p => p.2⁻¹ * (p.1 * t)))
    obtain ⟨u,hu,hl⟩ := hT.exists_notMem_finset L
    refine ⟨u,hu,fun t ht a ha b hb he => ?_⟩
    exact hl (Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_image.mpr
      ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, by simp [he]⟩⟩)
  obtain ⟨t,ht,hr⟩ := exists_seq_of_forall_finset_exists (· ∈ T) R step
  refine ⟨t,ht,?_⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change x.val*t i = y.val*t j at h
  rcases lt_trichotomy i j with h'|rfl|h'
  · exact (hr i j h' _ x.property _ y.property h).elim
  · exact Prod.ext rfl (Subtype.ext (mul_right_cancel h))
  · exact (hr j i h' _ y.property _ x.property h.symm).elim

variable {U : G → Ω → ℝ}

/-- The only marginal law needed for the density and coset assertions is the fair
threshold at one half. In particular, the argument needs no no-ties assumption. -/
structure FairLabels (U : G → Ω → ℝ) (μ : Measure Ω) : Prop where
  measurable : ∀ g, Measurable (U g)
  indep : iIndepFun U μ
  fair : ∀ g, μ.real (U g ⁻¹' Iio (1/2)) = 1/2

theorem FairLabels.pattern (h : FairLabels U μ) (F : Finset G) (L : Set G)
    {T : Set G} (hT : T.Infinite) :
    ∀ᵐ ω ∂μ, ∃ t ∈ T, ∀ x ∈ F, (U (x*t) ω < 1/2 ↔ x ∈ L) := by
  classical
  obtain ⟨t,ht,hj⟩ := placements F hT
  let J (x : ↥F) := if x.val ∈ L then Iio (1/2 : ℝ) else (Iio (1/2 : ℝ))ᶜ
  have hm : ∀ x, MeasurableSet (J x) := by
    intro x
    unfold J
    split
    · exact measurableSet_Iio
    · exact measurableSet_Iio.compl
  let A (n : ℕ) (x : ↥F) := U (x.val * t n) ⁻¹' J x
  let E (n : ℕ) := ⋂ x, A n x
  have hA (n : ℕ) (x : ↥F) : μ.real (A n x) = 1/2 := by
    unfold A J
    split
    · exact h.fair _
    · rw [Set.preimage_compl,probReal_compl_eq_one_sub (measurableSet_Iio.preimage
        (h.measurable _)),h.fair]
      norm_num
  have hE (n : ℕ) : MeasurableSet (E n) := MeasurableSet.iInter
    (fun x => (hm x).preimage (h.measurable _))
  have hs (s : Finset ℕ) : μ (⋂ n ∈ s, E n) = ∏ n ∈ s, ∏ x : ↥F, μ (A n x) := by
    have he : (⋂ n ∈ s, E n) =
        ⋂ p ∈ s ×ˢ (Finset.univ : Finset ↥F), A p.1 p.2 := by
      ext ω
      simp [E]
      exact ⟨fun h i x hx hi => h i hi x hx,fun h i hi x hx => h i x hx hi⟩
    rw [he]
    have hi := h.indep.precomp hj
    have he' := hi.measure_inter_preimage_eq_mul (s ×ˢ (Finset.univ : Finset ↥F))
        (sets := fun p => J p.2) (fun p _ => hm p.2)
    rw [Finset.prod_product] at he'
    exact he'
  have hsingle (n : ℕ) : μ (E n) = ∏ x : ↥F, μ (A n x) := by
    simpa using hs {n}
  have hI : iIndepSet E μ := by
    apply (iIndepSet_iff_meas_biInter hE).mpr
    intro s
    simp_rw [hs,hsingle]
  have hP (n : ℕ) : μ.real (E n) = (1/2 : ℝ)^F.card := by
    rw [measureReal_def, hsingle, ENNReal.toReal_prod]
    simp only [← measureReal_def,hA,Finset.prod_const,Finset.card_univ,Fintype.card_coe]
  filter_upwards [trial_success E hE hI (by positivity) hP] with ω hω
  obtain ⟨n,hn⟩ := hω
  refine ⟨t n,ht n,fun x hx => ?_⟩
  have hw := mem_iInter.mp hn ⟨x,hx⟩
  by_cases hl : x ∈ L
  · simpa [A,J,hl] using hw
  · simpa [A,J,hl] using hw

theorem FairLabels.universal [Countable G] [Infinite G] (h : FairLabels U μ) :
    ∀ᵐ ω ∂μ, Universal (fun x => U x ω) := by
  classical
  simp only [Universal,ae_all_iff]
  intro L W hd
  filter_upwards [h.pattern (L ∪ W) (L : Set G) Set.infinite_univ] with ω hω
  obtain ⟨t,_,ht⟩ := hω
  exact ⟨t, fun x hx => (ht x (Finset.mem_union_left _ hx)).mpr hx,
    fun x hx => le_of_not_gt fun hx' => Finset.disjoint_left.mp hd
      ((ht x (Finset.mem_union_right _ hx)).mp hx') hx⟩

attribute [local instance] wordCountable

variable [Fintype α] [Nonempty α] {V : FreeGroup α → Ω → ℝ}

theorem FairLabels.density (h : FairLabels V μ) :
    ∀ᵐ ω ∂μ, dmp (minima (fun x => V x ω)) = 1/2 ∧
      ∀ C, C ∈ hull (minima (fun x => V x ω)) ↔ Independent {x | C x = true} := by
  classical
  let _ : Infinite (FreeGroup α) := Infinite.of_surjective FreeGroup.norm FreeGroup.norm_surjective
  filter_upwards [h.universal] with ω hω
  exact ⟨Tree.density hω,hull_iff hω⟩

omit [Fintype α] [Nonempty α] in
theorem ray_infinite (w a : FreeGroup α) (ha : a ≠ 1) :
    (Set.range (fun n : ℕ => w*a^n)).Infinite := by
  classical
  intro h
  let F := h.toFinset
  let n := F.sup FreeGroup.norm + w.norm + 1
  have h₁ : w*a^n ∈ F := h.mem_toFinset.mpr ⟨n,rfl⟩
  have h₂ := Finset.le_sup (f := FreeGroup.norm) h₁
  have h₃ := Annuli.power_length ha n
  have h₄ := FreeGroup.norm_mul_le w⁻¹ (w*a^n)
  rw [inv_mul_cancel_left,FreeGroup.norm_inv_eq] at h₄
  unfold n at *
  omega

theorem FairLabels.escape (h : FairLabels V μ) :
    ∀ᵐ ω ∂μ, ∀ w a : FreeGroup α, a ≠ 1 →
      ∃ n : ℕ, w*a^n ∉ minima (fun x => V x ω) := by
  classical
  simp only [ae_all_iff]
  intro w a ha
  obtain ⟨b⟩ := ‹Nonempty α›
  filter_upwards [h.pattern {1,of b} {of b} (ray_infinite w a ha)] with ω hω
  obtain ⟨_,⟨n,rfl⟩,ht⟩ := hω
  have hl := (ht (of b) (by simp)).mpr (Set.mem_singleton _)
  have hh := (ht 1 (by simp)).not.mpr (show 1 ∉ ({of b} : Set (FreeGroup α)) from
    (of_ne_one b).symm)
  rw [one_mul] at hh
  exact ⟨n,fun hn => hh ((hn b).1.trans hl)⟩

/-- Joint conclusion, in particular for the free group on two generators. -/
theorem FairLabels.density_no_coset (h : FairLabels V μ) :
    ∀ᵐ ω ∂μ, dmp (minima (fun x => V x ω)) = 1/2 ∧
      ∀ (w : FreeGroup α) (H : Subgroup (FreeGroup α)), H ≠ ⊥ →
        ∃ x ∈ H, w*x ∉ minima (fun y => V y ω) := by
  filter_upwards [h.density,h.escape] with ω hω he
  refine ⟨hω.1,fun w H hH => ?_⟩
  obtain ⟨a,ha⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hH
  obtain ⟨n,hn⟩ := he w a.val (fun he' => ha (Subtype.ext he'))
  exact ⟨a.val ^ n,H.pow_mem a.property n,hn⟩

end Szemeredi.Tree
end
end

/-! ## SmallPrediction -/

/-!
# Predicting one symbol of a compressible array from previous symbols
-/

section
noncomputable section

open MeasureTheory Set Filter Finset

namespace Szemeredi.Seeds

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  (E : ι → ℕ → Bool) {X Y : Ω → ℕ → Bool}

theorem measurable_forecast (n : ℕ) (h : ∀ j < n, Measurable (fun x => X x j)) :
    Measurable (fun x => forecast E (X x) n) := by
  let p : Ω → Fin n → Bool := fun x i => X x i
  let g : (Fin n → Bool) → Bool :=
    fun y => forecast E (fun j => if hj : j < n then y ⟨j, hj⟩ else false) n
  have he : (fun x => forecast E (X x) n) = g ∘ p := by
    funext x
    apply forecast_congr
    intro j hj
    simp [p, hj]
  rw [he]
  exact (measurable_of_finite g).comp (Measurable.of_eval fun i => h i i.isLt)

theorem measurable_mismatch {a b : Ω → Bool} (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {x | a x ≠ b x} := by
  exact (measurableSet_eq_fun ha hb).compl

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

private theorem missed_mean (N : ℕ) (hX : ∀ j < N, Measurable (fun x => X x j))
    (hY : ∀ j < N, Measurable (fun x => Y x j)) :
    Integrable (fun x => (misses (Y x) (X x) N : ℝ)) μ ∧
    (∫ x, (misses (Y x) (X x) N : ℝ) ∂μ) =
      ∑ j ∈ range N, μ.real {x | Y x j ≠ X x j} := by
  let D := fun j => {x | Y x j ≠ X x j}
  have hD : ∀ j ∈ range N, MeasurableSet (D j) :=
    fun j hj => measurable_mismatch (hY j (mem_range.mp hj)) (hX j (mem_range.mp hj))
  let f := fun j => (D j).indicator (1 : Ω → ℝ)
  have hf : ∀ j ∈ range N, Integrable (f j) μ :=
    fun j hj => (integrable_const (1 : ℝ)).indicator (hD j hj)
  have he : (fun x => (misses (Y x) (X x) N : ℝ)) = fun x => ∑ j ∈ range N, f j x := by
    funext x
    simp only [misses, Nat.cast_sum]
    apply sum_congr rfl
    intro j _
    by_cases h : Y x j = X x j <;> simp [f, D, h]
  rw [he, integral_finsetSum _ hf]
  exact ⟨integrable_finsetSum _ hf, sum_congr rfl fun j hj => integral_indicator_one (hD j hj)⟩

/-- Every family of binary codewords and measurable approximations chosen
from it gives a predictor with small error at some position. -/
theorem small_prediction (N L : ℕ) (hc : Fintype.card ι ≤ 2 ^ L)
    (hX : ∀ j < N, Measurable (fun x => X x j))
    (c : Ω → ι) (hc' : ∀ j < N, Measurable (fun x => E (c x) j))
    {ε : ℝ} (hL : (L : ℝ) < ε * N)
    (herr : ∀ j < N, μ.real {x | E (c x) j ≠ X x j} ≤ ε) :
    ∃ j < N, μ.real {x | forecast E (X x) j ≠ X x j} < 8 * ε := by
  have hp := missed_mean (Y := fun x => forecast E (X x)) μ N hX
    (fun j hj => measurable_forecast E j (fun l hl => hX l (hl.trans hj)))
  have he := missed_mean (Y := fun x => E (c x)) μ N hX hc'
  have hl : (∫ x, (misses (forecast E (X x)) (X x) N : ℝ) ∂μ) ≤
      ∫ x, (4 : ℝ) * (L + (misses (E (c x)) (X x) N : ℝ)) ∂μ := by
    apply integral_mono hp.1 (((integrable_const (L : ℝ)).add he.1).const_mul (4 : ℝ))
    intro x
    simp only [Pi.add_apply]
    exact_mod_cast misses_bound E L hc (X x) N (c x)
  rw [hp.2, integral_const_mul, integral_add (integrable_const (L : ℝ)) he.1,
     integral_const, he.2, probReal_univ, one_smul] at hl
  by_contra! h
  have hb := sum_le_sum (s := range N) fun j hj => h j (mem_range.mp hj)
  have hu := sum_le_sum (s := range N) fun j hj => herr j (mem_range.mp hj)
  simp only [sum_const, card_range, nsmul_eq_mul] at hb hu
  linarith

end Szemeredi.Seeds
end
end

/-! ## Punctured -/

/-!
# Recovery of the origin in the trace argument

A separately exchangeable binary array that admits finite approximations
using arbitrarily few bits per site, at arbitrarily small error per site,
is determined at the origin by its punctured array. The estimate uses
weighted majority in place of the entropy chain rule.
-/

section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open scoped ENNReal

namespace Szemeredi.Seeds

variable {Ω J : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (X : J → Ω → Bool) (o : J)

/-- A list of distinct sites admits a code at vanishing rate and distortion.
The encoder can see the whole underlying space, including auxiliary seeds. -/
def Compressible : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (N L : ℕ) (s : ℕ → J) (E : Fin (2 ^ L) → ℕ → Bool)
    (c : Ω → Fin (2 ^ L)),
    InjOn s (Iio N) ∧ (L : ℝ) < ε * N ∧
    (∀ j < N, Measurable (fun x => E (c x) j)) ∧
    ∀ j < N, μ.real {x | E (c x) j ≠ X (s j) x} ≤ ε

/-- Exchange transformations move any chosen site to the origin. -/
def TransitiveSites : Prop :=
  ∀ i, ∃ (e : J ≃ J) (T : Ω → Ω),
    e i = o ∧ MeasurePreserving T μ μ ∧ ∀ j x, X j (T x) = X (e j) x

abbrev punctured : MeasurableSpace Ω :=
  ⨆ j, ⨆ (_ : j ≠ o), MeasurableSpace.comap (X j) inferInstance

omit [MeasurableSpace Ω] in
theorem measurable_punctured {j : J} (hj : j ≠ o) :
    Measurable[punctured X o] (X j) :=
  measurable_iff_comap_le.mpr (le_iSup₂_of_le j hj le_rfl)

theorem approximate_origin (hX : ∀ i, Measurable (X i))
    (hT : TransitiveSites μ X o) (hC : Compressible μ X) (δ : ℝ) (hδ : 0 < δ) :
    ∃ g : Ω → Bool, Measurable[punctured X o] g ∧ μ.real {x | g x ≠ X o x} < δ := by
  obtain ⟨N, L, s, E, c, hs, hL, hc, herr⟩ := hC (δ / 8) (by positivity)
  let Y := fun x j => X (s j) x
  obtain ⟨j, hj, hb⟩ := small_prediction (X := Y) E μ N L (by simp)
    (fun l _ => hX (s l)) c hc hL herr
  obtain ⟨e, T, he, hm, h⟩ := hT (s j)
  refine ⟨fun x => forecast E (Y (T x)) j, ?_, ?_⟩
  · refine @measurable_forecast Ω _ (punctured X o) _ E (fun x => Y (T x)) j ?_
    intro l hl
    have hn : e (s l) ≠ o := by
      rw [← he]
      exact e.injective.ne (fun hh => hl.ne (hs (hl.trans hj) hj hh))
    simpa only [Y, h] using measurable_punctured X o hn
  · let D := {x | forecast E (Y x) j ≠ Y x j}
    have hD : MeasurableSet D :=
      measurable_mismatch (measurable_forecast (X := Y) E j (fun l _ => hX (s l))) (hX (s j))
    have eq : {x | forecast E (Y (T x)) j ≠ X o x} = T ⁻¹' D := by
      ext x
      simp only [D, Y, mem_preimage, mem_ofPred_eq, h, he]
    rw [eq, hm.measureReal_preimage hD.nullMeasurableSet]
    exact hb.trans_eq (by ring)

/-- Every binary quantization of the origin label can be reconstructed
from the other quantized labels, up to a null set. -/
theorem recover_origin (hX : ∀ i, Measurable (X i)) (hT : TransitiveSites μ X o)
    (hC : Compressible μ X) :
    ∃ A, MeasurableSet[punctured X o] A ∧ ∀ᵐ x ∂μ, x ∈ A ↔ X o x = true := by
  let r := fun n : ℕ => (1/2 : ℝ)^n
  choose g hg herr using fun n : ℕ => approximate_origin μ X o hX hT hC (r n) (by
    unfold r; positivity)
  let D := fun n => {x | g n x ≠ X o x}
  have hs : (∑' n, μ (D n)) ≠ ∞ := by
    have hr : Summable r := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun n => ENNReal.ofReal (r n))
      (fun n => ?_)) ?_)
    · rw [← ENNReal.ofReal_toReal (measure_ne_top μ (D n))]
      exact ENNReal.ofReal_le_ofReal (herr n).le
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by unfold r; positivity) hr]
      exact ENNReal.ofReal_lt_top
  let B := fun n => {x | g n x = true}
  have hB : ∀ n, MeasurableSet[punctured X o] (B n) :=
    fun n => (hg n) (measurableSet_singleton true)
  refine ⟨⋃ n, ⋂ m ≥ n, B m, MeasurableSet.iUnion fun n =>
    MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => hB m, ?_⟩
  filter_upwards [ae_eventually_notMem hs] with x hx
  simp only [mem_iUnion, mem_iInter, ← eventually_atTop]
  have he : ∀ᶠ n in atTop, g n x = X o x := by
    simpa only [D, mem_ofPred_eq, not_not] using hx
  exact ⟨fun h => (he.and h).exists.elim fun n hn => hn.1.symm.trans hn.2,
    fun h => he.mono fun _ hn => hn.trans h⟩

end Szemeredi.Seeds
end
end

/-! ## Quantize -/

/-! # Finite quantization of an observation of a finite family of seeds -/

section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open scoped Topology

namespace Szemeredi.Seeds

variable {Ω J : Type*} [m₀ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (m : J → MeasurableSpace Ω) (cg : ∀ j, @CountablyGenerated Ω (m j))

theorem quantize (hm : ∀ j, m j ≤ m₀) (X : Ω → Bool)
    (hX : Measurable[localField m univ] X) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (Y : Ω → Bool), Measurable Y ∧ μ.real {x | Y x ≠ X x} ≤ ε ∧
      ∀ x y, y ∈ box m cg univ n x → Y y = Y x := by
  let E := X ⁻¹' {true}
  let F := E.indicator (1 : Ω → ℝ)
  let f := fun n => μ[F | filtration m cg hm univ n]
  have hE : MeasurableSet[localField m univ] E := hX (measurableSet_singleton _)
  have hF : Integrable F μ :=
    (integrable_const (1 : ℝ)).indicator (localField_le m hm _ _ hE)
  have ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x)) := by
    apply hF.tendsto_ae_condExp
    rw [filtration_full m cg hm univ]
    exact stronglyMeasurable_const.indicator hE
  have hm' : ∀ n, Measurable (f n) := fun n =>
    stronglyMeasurable_condExp.measurable.mono ((filtration m cg hm univ).le n) le_rfl
  have ht' := tendstoInMeasure_iff_measureReal_dist.mp
    (tendstoInMeasure_of_tendsto_ae (f := f) (fun n => (hm' n).aestronglyMeasurable) ht)
    (1/2) (by norm_num)
  obtain ⟨n, hn⟩ := (ht'.eventually (gt_mem_nhds hε)).exists
  let Y := fun x => if (1/2 : ℝ) ≤ f n x then true else false
  refine ⟨n, Y, Measurable.ite (measurableSet_le measurable_const (hm' n))
    measurable_const measurable_const, ?_, ?_⟩
  · refine le_trans (measureReal_mono ?_) hn.le
    intro x hx
    change Y x ≠ X x at hx
    change (1/2 : ℝ) ≤ dist (f n x) (F x)
    rw [Real.dist_eq]
    cases h : X x
    · have hh : (1/2 : ℝ) ≤ f n x := by
        by_contra hb
        exact hx (by rw [h]; exact ite_eq_right hb)
      simpa [F, E, h] using hh.trans (le_abs_self (f n x))
    · have hh : f n x < (1/2 : ℝ) := by
        by_contra! hb
        exact hx (by rw [h]; exact ite_eq_left hb)
      have hv : F x = 1 := by simp [F, E, h]
      rw [hv]
      exact le_trans (by linarith : (1/2 : ℝ) ≤ -(f n x - 1)) (neg_le_abs _)
  · intro x y hy
    have he : f n y = f n x := eq_of_box m cg hy
      (show Measurable[filtration m cg hm univ n] (f n) from
        stronglyMeasurable_condExp.measurable)
    simp only [Y, he]

end Szemeredi.Seeds
end
end

/-! ## GridCode -/

/-!
# The missing top face gives a sublinear code

A seed associated to a proper face omits some direction i. Group all
such seeds for a fixed i together. For an array with d+1 directions
the quantized seeds on the grid [n]^(d+1) take at most B n^d bits.
-/

section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds

abbrev Site (d : ℕ) := Fin (d+1) → ℕ

variable {d : ℕ} {Ω : Type*} [m₀ : MeasurableSpace Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ]
  (m : Fin (d+1) → MeasurableSpace Ω)
  (cg : ∀ j, @CountablyGenerated Ω (m j))
  (T : Site d → Ω → Ω)

/-- T s brings the data at s to the origin. Every event in the field
for direction i reads only the indices other than i. -/
def OmitsDirection : Prop :=
  ∀ (i : Fin (d+1)) (s t : Site d), s ∘ i.succAbove = t ∘ i.succAbove →
    ∀ A, MeasurableSet[m i] A → ∀ x, T s x ∈ A ↔ T t x ∈ A

omit m₀ in
private theorem codebook (hT : OmitsDirection m T) (b : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, ∃ c : Ω → Fin (2 ^ (B * n^d)),
      ∀ x y, c x = c y → ∀ s : Fin (d+1) → Fin n,
        T (fun i => (s i).val) y ∈ box m cg univ b (T (fun i => (s i).val) x) := by
  classical
  let P := fun i => @countablePartition Ω (m i) (cg i) b
  have hf : ∀ i, Fintype (P i) := fun i => (@finite_countablePartition Ω (m i) (cg i) b).fintype
  let C := ∀ i, P i
  let B := Fintype.card C
  refine ⟨B, fun n => ?_⟩
  let D := (Fin d → Fin n) → C
  have hD : Fintype.card D ≤ Fintype.card (Fin (2 ^ (B * n^d))) := by
    simp only [D, Fintype.card_fun, Fintype.card_fin, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := B)).le _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hD
  let a := fun (u : Fin d → Fin n) (i : Fin (d+1)) =>
    i.insertNth (α := fun _ => ℕ) 0 (fun j => (u j).val)
  let f : Ω → D := fun x u i =>
    ⟨atom m cg b (T (a u i) x) i, @countablePartitionSet_mem Ω (m i) (cg i) b _⟩
  refine ⟨e ∘ f, fun x y hxy s => ?_⟩
  have he : f x = f y := e.injective hxy
  refine mem_iInter₂.mpr fun i _ => ?_
  let t := fun i => (s i).val
  let u := s ∘ i.succAbove
  have hu : t ∘ i.succAbove = a u i ∘ i.succAbove := by
    rw [show a u i ∘ i.succAbove = (fun j => (u j).val) from Fin.insertNth_comp_succAbove _ _ _]
    rfl
  let A := atom m cg b (T t x) i
  have hA : MeasurableSet[m i] A := level_le m cg b i _ (atom_meas m cg b (T t x) i)
  have hh := hT i t (a u i) hu A hA
  apply (hh y).mpr
  have ha : A ∈ P i := @countablePartitionSet_mem Ω (m i) (cg i) b (T t x)
  rw [← @countablePartitionSet_eq_iff Ω (m i) (cg i) b (T (a u i) y) A ha]
  change (f y u i).val = A
  rw [← he]
  exact (@countablePartitionSet_eq_iff Ω (m i) (cg i) b (T (a u i) x) A ha).mpr
    ((hh x).mp (@mem_countablePartitionSet Ω (m i) (cg i) b (T t x)))

private theorem grid (n : ℕ) :
    ∃ s : ℕ → Site d, InjOn s (Iio (n ^ (d+1))) ∧
      ∀ j < n ^ (d+1), ∃ t : Fin (d+1) → Fin n, s j = (fun i => (t i).val) := by
  let e : Fin (n ^ (d+1)) ≃ (Fin (d+1) → Fin n) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let s := fun (j : ℕ) (i : Fin (d+1)) =>
    if h : j < n ^ (d+1) then (e ⟨j,h⟩ i).val else 0
  refine ⟨s, ?_, fun j hj => ⟨e ⟨j,hj⟩, funext fun _ => dite_eq_left hj⟩⟩
  intro a ha b hb hab
  suffices he : e ⟨a,ha⟩ = e ⟨b,hb⟩ from congrArg Fin.val (e.injective he)
  funext i
  apply Fin.ext
  simpa only [s, dite_eq_left (show a < _ from ha), dite_eq_left (show b < _ from hb)] using congrFun hab i

include cg in
/-- A binary label built from a hierarchy without the top seed has
vanishing coding rate. No independence assumption is required. -/
theorem compressible_of_omits (hm : ∀ i, m i ≤ m₀)
    (hT : OmitsDirection m T) (hp : ∀ s, MeasurePreserving (T s) μ μ)
    (X : Ω → Bool) (hX : Measurable[localField m univ] X) :
    Compressible μ (fun s x => X (T s x)) := by
  classical
  intro ε hε
  obtain ⟨b, Y, hY, herror, hbox⟩ := quantize μ m cg hm X hX hε
  obtain ⟨B, hB⟩ := codebook m cg T hT b
  obtain ⟨n, hn⟩ := exists_nat_gt ((B : ℝ) / ε)
  have hn' : (B : ℝ) < ε * n := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp hn
  have hn0 : 0 < (n : ℝ) := pos_of_mul_pos_right
    ((Nat.cast_nonneg B).trans_lt hn') hε.le
  obtain ⟨c, hc⟩ := hB n
  obtain ⟨s, hs, ht⟩ := grid (d := d) n
  have ne := nonempty_of_isProbabilityMeasure μ
  let E := fun i j => Y (T (s j) (Function.invFun c i))
  have he : ∀ j < n ^ (d+1), ∀ x, E (c x) j = Y (T (s j) x) := by
    intro j hj x
    obtain ⟨t, hst⟩ := ht j hj
    have hcx : c x = c (Function.invFun c (c x)) := (Function.invFun_eq ⟨x, rfl⟩).symm
    unfold E
    rw [hst]
    exact hbox _ _ (hc x _ hcx t)
  refine ⟨n ^ (d+1), B * n^d, s, E, c, hs, ?_, ?_, ?_⟩
  · push_cast
    rw [pow_succ, mul_comm ((n : ℝ)^d), ← mul_assoc]
    exact mul_lt_mul_of_pos_right hn' (by positivity)
  · intro j hj
    simp_rw [he j hj]
    exact hY.comp (hp (s j)).measurable
  · intro j hj
    simp_rw [he j hj]
    let D := {x | Y x ≠ X x}
    have hD : MeasurableSet D :=
      measurable_mismatch hY (hX.mono (localField_le m hm _) le_rfl)
    exact ((hp (s j)).measureReal_preimage hD.nullMeasurableSet).trans_le herror

include cg in
/-- Origin recovery for an observation of proper faces of a transitive array. -/
theorem recover_seeded (hm : ∀ i, m i ≤ m₀)
    (hT : OmitsDirection m T) (hp : ∀ s, MeasurePreserving (T s) μ μ)
    (X : Ω → Bool) (hX : Measurable[localField m univ] X)
    (he : TransitiveSites μ (fun s x => X (T s x)) 0) :
    ∃ A, MeasurableSet[punctured (fun s x => X (T s x)) 0] A ∧
      ∀ᵐ x ∂μ, x ∈ A ↔ X (T 0 x) = true :=
  recover_origin μ _ _ (fun s => (hX.mono (localField_le m hm _) le_rfl).comp (hp s).measurable)
    he (compressible_of_omits μ m cg T hm hT hp X hX)

end Szemeredi.Seeds
end
end

/-! ## Trace -/

/-!
# Origin recovery and the trace at a witness

Given the equality in law of label arrays in Section 4, transfer the
recovery event to the witness. Conditional independence of the output
from the auxiliaries given W is expressed in projection form. Under
this hypothesis the origin label is a function of W. The projection
identity then gives the conditional law at the entrance.
-/

section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds

variable {Ω Ω' J : Type*} [m₀ : MeasurableSpace Ω] [m₀' : MeasurableSpace Ω']
  {μ : Measure Ω} {ν : Measure Ω'}

/-- Determination from the punctured array transfers across equality of laws. -/
theorem recover_same_law (X : J → Ω → Bool) (Y : J → Ω' → Bool) (o : J)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hl : μ.map (fun x i => X i x) = ν.map (fun x i => Y i x))
    (h : ∃ A, MeasurableSet[punctured X o] A ∧ ∀ᵐ x ∂μ, x ∈ A ↔ X o x = true) :
    ∃ B, MeasurableSet[punctured Y o] B ∧ ∀ᵐ y ∂ν, y ∈ B ↔ Y o y = true := by
  let p := fun (z : J → Bool) (j : {j // j ≠ o}) => z j
  let a := fun x i => X i x
  let b := fun y i => Y i y
  have hm : punctured X o ≤ MeasurableSpace.comap (p ∘ a) inferInstance := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    exact comap_le_comap_of_eq_comp (fun z => z ⟨j, hj⟩) (measurable_pi_apply _) rfl
  obtain ⟨A, hA, ha⟩ := h
  obtain ⟨D, hD, rfl⟩ := measurableSet_comap.mp (hm _ hA)
  have hD' : MeasurableSet {z : J → Bool | p z ∈ D} :=
    (Measurable.of_eval fun _ => measurable_pi_apply _) hD
  have hE : MeasurableSet {z : J → Bool | z o = true} :=
    (show Measurable (fun z : J → Bool => z o) from measurable_pi_apply o)
      (measurableSet_singleton true)
  have hF : MeasurableSet {z : J → Bool | p z ∈ D ↔ z o = true} := hD'.iff hE
  have hp : Measurable[punctured Y o] (p ∘ b) := by
    let _ : MeasurableSpace Ω' := punctured Y o
    rw [measurable_pi_iff]
    exact fun j => measurable_punctured Y o j.prop
  refine ⟨(p ∘ b) ⁻¹' D, hp hD, ?_⟩
  have h₁ : Measurable a := Measurable.of_eval hX
  have h₂ : Measurable b := Measurable.of_eval hY
  exact (ae_map_iff h₂.aemeasurable hF).mp
    (hl ▸ (ae_map_iff h₁.aemeasurable hF).mpr ha)

variable [IsProbabilityMeasure ν]

/-- An event read off from the auxiliary variables and W, and whose
conditional probability given both already depends only on W, is itself
W-measurable modulo null sets. -/
theorem trace_event (m r : MeasurableSpace Ω') (hr : r ≤ m₀')
    {A : Set Ω'} (hA : ∃ B, MeasurableSet[r] B ∧ ∀ᵐ y ∂ν, y ∈ B ↔ y ∈ A)
    (hproj : ν[A.indicator (1 : Ω' → ℝ) | r] =ᵐ[ν] ν[A.indicator (1 : Ω' → ℝ) | m]) :
    ∃ B, MeasurableSet[m] B ∧ ∀ᵐ y ∂ν, y ∈ B ↔ y ∈ A := by
  obtain ⟨B, hB, hb⟩ := hA
  have he : A.indicator (1 : Ω' → ℝ) =ᵐ[ν] B.indicator (1 : Ω' → ℝ) := by
    filter_upwards [hb] with y hy
    by_cases h : y ∈ B
    · rw [indicator_of_mem (hy.mp h), indicator_of_mem h]
    · rw [indicator_of_notMem (mt hy.mpr h), indicator_of_notMem h]
  have hh := (condExp_congr_ae (m := r) he).symm.trans hproj
  rw [condExp_of_stronglyMeasurable (μ := ν) (f := B.indicator (1 : Ω' → ℝ)) hr
    (stronglyMeasurable_const.indicator hB) ((integrable_const _).indicator (hr _ hB))] at hh
  refine ⟨(ν[A.indicator (1 : Ω' → ℝ) | m]) ⁻¹' {1},
    stronglyMeasurable_condExp.measurable (measurableSet_singleton (1 : ℝ)), ?_⟩
  filter_upwards [hh, hb] with y hy hz
  change ν[A.indicator (1 : Ω' → ℝ) | m] y = 1 ↔ y ∈ A
  rw [← hy, ← hz]
  by_cases h : y ∈ B <;> simp [h]

/-- Countably many binary tests give one simultaneous measurable trace. -/
theorem trace_bits {W I : Type*} [MeasurableSpace W] [Countable I] (w : Ω' → W)
    (r : MeasurableSpace Ω') (hr : r ≤ m₀') (D : Ω' → I → Bool)
    (hD : ∀ i, ∃ B, MeasurableSet[r] B ∧ ∀ᵐ y ∂ν, y ∈ B ↔ D y i = true)
    (hproj : ∀ i, ν[{y | D y i = true}.indicator (1 : Ω' → ℝ) | r] =ᵐ[ν]
      ν[{y | D y i = true}.indicator (1 : Ω' → ℝ) | MeasurableSpace.comap w inferInstance]) :
    ∃ d : W → I → Bool, Measurable d ∧ D =ᵐ[ν] d ∘ w := by
  classical
  have ha : ∀ i, ∃ C : Set W, MeasurableSet C ∧ ∀ᵐ y ∂ν, w y ∈ C ↔ D y i = true := by
    intro i
    obtain ⟨A, hA, he⟩ := @trace_event Ω' m₀' ν _
      (MeasurableSpace.comap w inferInstance) r hr {y | D y i = true} (hD i) (hproj i)
    obtain ⟨C, hC, rfl⟩ := measurableSet_comap.mp hA
    exact ⟨C, hC, he⟩
  choose C hC hc using ha
  refine ⟨fun w i => if w ∈ C i then true else false, Measurable.of_eval fun i =>
    Measurable.ite (hC i) measurable_const measurable_const, ?_⟩
  filter_upwards [ae_all_iff.mpr hc] with y hy
  funext i
  simp only [Function.comp_apply, hy i]
  cases D y i <;> simp

/-- Passage from the graph projection identity for an event (or any
integrable test) to evaluation at the measurable trace. -/
theorem entrance {W L : Type*} [MeasurableSpace W] [MeasurableSpace L]
    {w : Ω' → W} (hw : Measurable w) {D : Ω' → L} {d : W → L}
    (hd : Measurable d) (he : D =ᵐ[ν] d ∘ w)
    {f : Ω' → ℝ} {K : L → ℝ} (hK : Measurable K) (hi : Integrable (K ∘ D) ν)
    (h : ν[f | MeasurableSpace.comap w inferInstance] =ᵐ[ν]
        ν[K ∘ D | MeasurableSpace.comap w inferInstance]) :
    ν[f | MeasurableSpace.comap w inferInstance] =ᵐ[ν] K ∘ d ∘ w := by
  have he' : K ∘ D =ᵐ[ν] K ∘ d ∘ w := he.mono fun _ hx => congrArg K hx
  have hm : Measurable[MeasurableSpace.comap w inferInstance] (K ∘ d ∘ w) :=
    hK.comp (hd.comp (comap_measurable w))
  have ht := h.trans (condExp_congr_ae he')
  rwa [condExp_of_stronglyMeasurable hw.comap_le hm.stronglyMeasurable (hi.congr he')] at ht

end Szemeredi.Seeds
end
end

/-! ## Cube -/

section
noncomputable section
open Finset
open scoped BigOperators
namespace Szemeredi.Seeds

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

private lemma mean_sq (f : X → ℝ) : (𝔼 x, f x)^2 ≤ 𝔼 x, f x ^ 2 := by
  simpa [Fintype.expect_const] using expect_mul_sq_le_sq_mul_sq univ f (fun _ => 1)

private lemma mean_pow (f : X → ℝ) (d : ℕ) :
    (𝔼 x, f x)^(2^d) ≤ 𝔼 x, f x ^ (2^d) := by
  induction d generalizing f with
  | zero => simp
  | succ d ih =>
    simp_rw [pow_succ', pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) (mean_sq f) _).trans (ih _)

omit [Nonempty X] in
private lemma remove_one (a : X → Y → ℝ) (b : Y → ℝ) (hb : ∀ y, |b y| ≤ 1) :
    (𝔼 y, 𝔼 x, a x y * b y)^2 ≤ 𝔼 r, 𝔼 s, 𝔼 y, a r y * a s y := by
  simp_rw [← expect_mul]
  have ht : (𝔼 y, b y ^ 2) ≤ 1 := expect_le univ_nonempty fun y _ => by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hb y)
  refine (expect_mul_sq_le_sq_mul_sq univ (fun y => 𝔼 x, a x y) b).trans ?_
  refine (mul_le_of_le_one_right (expect_nonneg fun _ _ => sq_nonneg _) ht).trans_eq ?_
  simp_rw [sq, Fintype.expect_mul_expect]
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => expect_comm ..

omit [Nonempty X] in
private lemma split_mean {d : ℕ} (f : (Fin (d+1) → X) → ℝ) :
    (𝔼 x, f x) = 𝔼 y, 𝔼 r, f (Fin.cons r y) := by
  rw [expect_comm, ← expect_product', univ_product_univ]
  exact (Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (d+1) => X)) _ _ (fun _ => rfl)).symm

def cubeMean : (d : ℕ) → ((Fin d → X) → ℝ) → ℝ
  | 0, a => 𝔼 x, a x
  | d+1, a => 𝔼 r, 𝔼 s, cubeMean d (fun y => a (Fin.cons r y) * a (Fin.cons s y))

/-- Repeated Cauchy--Schwarz for bounded real tests omitting one index each. -/
theorem cube_bound (d : ℕ) (a : (Fin d → X) → ℝ) (b : Fin d → (Fin d → X) → ℝ)
    (hb : ∀ i x, |b i x| ≤ 1)
    (ho : ∀ i x y, (∀ j, j ≠ i → x j = y j) → b i x = b i y) :
    (𝔼 x, a x * ∏ i, b i x) ^ (2^d) ≤ cubeMean d a := by
  induction d with
  | zero => simp [cubeMean]
  | succ d ih =>
    let z := Classical.arbitrary X
    let f := fun r (y : Fin d → X) =>
      a (Fin.cons r y) * ∏ i : Fin d, b i.succ (Fin.cons r y)
    let g := fun y => b 0 (Fin.cons z y)
    have eq : (𝔼 x, a x * ∏ i, b i x) = 𝔼 y, 𝔼 r, f r y * g y := by
      rw [split_mean]
      refine expect_congr rfl fun y _ => expect_congr rfl fun r _ => ?_
      rw [Fin.prod_univ_succ, ho 0 (Fin.cons r y) (Fin.cons z y) (by
        intro j hj
        cases j using Fin.cases with
        | zero => contradiction
        | succ j => simp)]
      unfold f g
      ring
    rw [eq, pow_succ', pow_mul, cubeMean]
    refine (pow_le_pow_left₀ (sq_nonneg _) (remove_one f g (fun _ => hb 0 _)) _).trans ?_
    refine (mean_pow _ d).trans (expect_le_expect fun r _ => ?_)
    refine (mean_pow _ d).trans (expect_le_expect fun s _ => ?_)
    let c := fun (i : Fin d) (y : Fin d → X) =>
      b i.succ (Fin.cons r y) * b i.succ (Fin.cons s y)
    have hc : ∀ i y, |c i y| ≤ 1 := by
      intro i y
      unfold c
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hb _ _)).trans (hb _ _)
    have hi : ∀ i x y, (∀ j, j ≠ i → x j = y j) → c i x = c i y := by
      intro i x y h
      have he : ∀ t : X, b i.succ (Fin.cons t x) = b i.succ (Fin.cons t y) := by
        intro t
        apply ho
        intro j hj
        cases j using Fin.cases with
        | zero => simp
        | succ j => simpa using h j (fun hh => hj (congrArg Fin.succ hh))
      unfold c
      rw [he, he]
    refine le_trans (le_of_eq ?_) (ih _ c hc hi)
    congr 1
    apply expect_congr rfl
    intro y _
    simp only [c, f, prod_mul_distrib]
    ring

/-- Collision estimate for any bounded array of cube moments which vanishes
on pairs of tuples with different indices in every part. -/
theorem collision_bound (d : ℕ) (M : (Fin d → X) → (Fin d → X) → ℝ)
    (hb : ∀ x y, M x y ≤ 1)
    (hz : ∀ x y, (∀ i, x i ≠ y i) → M x y = 0) :
    (𝔼 x, 𝔼 y, M x y) ≤ (d : ℝ) / Fintype.card X := by
  classical
  induction d with
  | zero =>
    have he : ∀ x y, M x y = 0 := fun x y => hz x y (fun i => Fin.elim0 i)
    simp [he]
  | succ d ih =>
    rw [split_mean, expect_comm]
    apply expect_le univ_nonempty
    intro r _
    have heq : ∀ x, (𝔼 y, M x y) = 𝔼 s, 𝔼 z, M x (Fin.cons s z) := fun x =>
      (split_mean (M x)).trans (expect_comm ..)
    simp_rw [heq]
    rw [expect_comm]
    have hs : (𝔼 s : X, ((d : ℝ) / Fintype.card X + if s = r then 1 else 0)) =
        ((d+1 : ℕ) : ℝ) / Fintype.card X := by
      rw [expect_add_distrib, Fintype.expect_const, expect_eq_sum_div_card]
      simp [add_div]
    rw [← hs]
    apply expect_le_expect
    intro s _
    by_cases h : s = r
    · rw [ite_eq_left h]
      refine le_trans (b := (1 : ℝ)) ?_ (le_add_of_nonneg_left (by positivity))
      exact expect_le univ_nonempty fun _ _ => expect_le univ_nonempty fun _ _ => hb _ _
    rw [ite_eq_right h, add_zero]
    apply ih (fun x y => M (Fin.cons r x) (Fin.cons s y)) (fun _ _ => hb _ _)
    intro x y he
    apply hz
    intro i
    cases i using Fin.cases with
    | zero => simpa using (Ne.symm h)
    | succ i => simpa using he i

end Szemeredi.Seeds
end
end

/-! ## Dense -/

/-! # An unconditional mixed theorem in every length at high density

We count the losses from A by measuring overlaps of its complement
with its cumulative translates. Two applications of pair recurrence
give a common threshold for every order of blocks. -/
section
noncomputable section
open Set MeasureTheory
namespace Szemeredi
universe u v
namespace Dense

variable {k : ℕ} {G : Type u} [Group G] {X : Type v} [MeasurableSpace X]
  (P : PSystem k G X) {A : Set X} {β : ℝ}

def good (A : Set X) (β t : ℝ) : Set G :=
  {g | β ≤ P.μ.real Aᶜ → ∀ j : Fin k, t < P.pairCorr Aᶜ j.succ g}

theorem gain (hA : MeasurableSet A) (g : G) (j : Fin (k+1)) :
    P.μ.real A - P.pairCorr A j g =
      P.μ.real Aᶜ - P.pairCorr Aᶜ j g := by
  let D := P.T (prefixMap j g) ⁻¹' A
  have hD : MeasurableSet D := (P.mp _).measurable hA
  have hc : P.μ.real Dᶜ = P.μ.real Aᶜ := (P.mp _).measureReal_preimage hA.compl.nullMeasurableSet
  change P.μ.real A - P.μ.real (A ∩ D) = P.μ.real Aᶜ - P.μ.real (Aᶜ ∩ Dᶜ)
  rw [← hc, ← measureReal_sdiff inter_subset_left (hA.inter hD),
    ← measureReal_sdiff inter_subset_right (hA.compl.inter hD.compl)]
  congr 1
  ext
  simp
  tauto

theorem mass (hA : MeasurableSet A) : P.μ.real Aᶜ = 1 - P.μ.real A := by
  rw [probReal_compl_eq_one_sub hA]

theorem good_sub {d t L : ℝ} (hA : MeasurableSet A) (hd : d ≤ P.μ.real A)
    (hL : L < d - k * (1 - d - t)) (hβ : L < 1 - β - k * β) :
    good P A β t ⊆ above (P.corr A) L := by
  intro g hg
  change L < P.corr A g
  have h (b : ℝ) (hb : ∀ j : Fin k,
      P.μ.real Aᶜ - P.pairCorr Aᶜ j.succ g ≤ b) :
      P.μ.real A - P.corr A g ≤ k*b := by
    refine (P.corr_loss hA g).trans ?_
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    simp_rw [gain P hA]
    exact hsum
  by_cases hm : β ≤ P.μ.real Aᶜ
  · have hh := h (1-d-t) (fun j => sub_le_sub (by rw [mass P hA]; linarith) (hg hm j).le)
    linarith
  · have hh := h β fun j => (sub_le_self _ (show 0 ≤ P.pairCorr Aᶜ j.succ g from
      measureReal_nonneg)).trans (not_le.mp hm).le
    linarith [mass P hA]

theorem first {r : ℕ} (hβ : 0 < β) (hA : MeasurableSet A)
    (hr : 2/β ≤ ((r+1 : ℕ) : ℝ)) :
    IPstar (U k r) (good P A β (β^2/2)) := by
  by_cases hm : β ≤ P.μ.real Aᶜ
  · refine (IPstar.inter (u := r) (Finset.univ : Finset (Fin k)) (by simp : (Finset.univ : Finset (Fin k)).card ≤ k)
      (fun j => {g | β^2/2 < P.pairCorr Aᶜ j.succ g})
      (fun j _ => P.pair_IPstar_half hA.compl j.succ hβ hm hr)).mono ?_
    exact fun _ hg _ j => hg j (Finset.mem_univ _)
  · intro l hl
    cases l with
    | nil => have := U_pos k r; simp at hl; omega
    | cons x l =>
      exact ⟨x,⟨[x],(List.nil_sublist _).cons_cons _,by simp,by simp⟩,fun he => (hm he).elim⟩

theorem second {r : ℕ} (hβ : 0 < β) (hA : MeasurableSet A)
    (hr : 2/(β^2/2) ≤ ((r+1 : ℕ) : ℝ)) {a : G} (ha : a ∈ good P A β (β^2/2)) :
    IPstar (U k r) {g | a*g ∈ good P A β ((β^2/2)^2/2)} := by
  by_cases hm : β ≤ P.μ.real Aᶜ
  · let D (j : Fin k) := Aᶜ ∩ P.T (prefixMap j.succ a) ⁻¹' Aᶜ
    refine (IPstar.inter (u := r) (Finset.univ : Finset (Fin k))
      (by simp : (Finset.univ : Finset (Fin k)).card ≤ k)
      (fun j => {g | (β^2/2)^2/2 < P.pairCorr (D j) j.succ g})
      (fun j _ => P.pair_IPstar_half (hA.compl.inter ((P.mp _).measurable hA.compl))
        j.succ (by positivity) (ha hm j).le hr)).mono ?_
    intro g hg _ j
    refine lt_of_lt_of_le (hg j (Finset.mem_univ _)) (measureReal_mono ?_)
    rintro x ⟨⟨hx,_⟩,hx'⟩
    refine ⟨hx,?_⟩
    simp only [mem_preimage,prefix_mul,P.mul]
    exact hx'.2
  · intro l hl
    cases l with
    | nil => have := U_pos k r; simp at hl; omega
    | cons x l =>
      exact ⟨x,⟨[x],(List.nil_sublist _).cons_cons _,by simp,by simp⟩,fun he => (hm he).elim⟩

theorem one_good (hβ : 0 < β) (h1 : β ≤ 1) : (1 : G) ∈ good P A β (β^2/2) := by
  intro h j
  rw [PSystem.pairCorr,prefixMap_one,show P.T 1 = id from funext P.one,preimage_id,inter_self]
  nlinarith

end Dense

/-- This includes a nonempty interval below k/(k+1) for every positive k. -/
theorem mixed_dense {k : ℕ} {δ β : ℝ} (hβ : 0 < β) (hβ' : β ≤ 1)
    (h1 : 0 < 1 - β - k * β) (h2 : 0 < δ - k * (1 - δ - (β^2/2)^2/2)) :
    UniformMixed.{u,v} k δ := by
  obtain ⟨r,hr⟩ := exists_nat_gt (2/β)
  obtain ⟨u,hu⟩ := exists_nat_gt (2/(β^2/2))
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min h1 h2)
  obtain ⟨b,hb,hbt⟩ := exists_between ht
  let r₀ := U k r
  let u₀ := U k u
  have hr₀ : 0 < r₀ := U_pos _ _
  refine ⟨r₀,b,lower r₀,fun s => U 2 (max r₀ s),fun s => U (2^s) u₀,
    fun s => lower (U (2^s) u₀),hr₀,hb,lower_pos _,fun s =>
      ⟨(le_max_right r₀ s).trans (le_U _ _),U_pos _ _,lower_pos _⟩,?_⟩
  intro G _ _ X _ P A hA hm
  have law := P.invariant_orbit_law A hA
  have hfirst : IPstar r₀ (Dense.good P A β (β^2/2)) :=
    Dense.first P hβ hA (by push_cast; linarith)
  have hsub := Dense.good_sub P hA hm (lt_min_iff.mp ht').2 (lt_min_iff.mp ht').1
  have hbig : Dense.good P A β (β^2/2) ⊆ above (P.corr A) t := by
    intro g hg
    apply hsub
    intro hd j
    exact lt_of_le_of_lt (by nlinarith [sq_nonneg (β^2/2),
      mul_le_mul_of_nonneg_left (show β^2/2 ≤ 1 by nlinarith) (sq_nonneg β)]) (hg hd j)
  have hlow := above_anti (P.corr A) hbt.le
  refine ⟨hfirst.mono (hbig.trans hlow),?_,?_⟩
  · have hd := density_common law {1} hr₀ hbt (by rw [common_one]; exact hfirst.mono hbig)
    rwa [common_one] at hd
  intro s _ l hl
  obtain ⟨h,hbl,hlen,hh⟩ := hfirst.block (s := s) l hl
  have hf : (↑(fullFP h) : Set G) ⊆ Dense.good P A β (β^2/2) := by
    intro a he
    rcases mem_fullFP.mp he with rfl | he
    · exact Dense.one_good P hβ hβ'
    · exact hh he
  have hi : IPstar (U (2^s) u₀) (common (above (P.corr A) t) (fullFP h)) := by
    apply IPstar.inter (fullFP h) (by simpa only [hlen] using card_fullFP h)
      (fun a => {g | a*g ∈ above (P.corr A) t})
    intro a ha
    exact (Dense.second P hβ hA (r := u) (by push_cast; linarith) (hf ha)).mono
      (fun _ hg => hsub hg)
  exact ⟨h,hbl,hlen,hf.trans (hbig.trans hlow),hi.mono (common_mono hlow _),
    density_common law (fullFP h) (U_pos _ _) hbt hi⟩

end Szemeredi
end
end

/-! ## Range -/

/-! # Scope of the recurrence results -/
section
noncomputable section
open MeasureTheory
namespace Szemeredi
universe u v

/-- The remaining joint-law construction is an explicit hypothesis. -/
theorem mixed_of_seeds {k : ℕ} (h : Seeds.Realizable k) (δ : ℝ) (hd : 0 < δ) :
    UniformMixed.{u,v} k δ :=
  mixed_of_idempotent h.idempotent δ hd

theorem corners_of_seeds {k : ℕ} (h : Seeds.Realizable k) (δ : ℝ) (hd : 0 < δ) :
    UniformCorners.{u} k δ :=
  corners_of_mixed (mixed_of_seeds h δ hd)

/-- In every positive length the uniform mixed result holds on an interval
extending strictly below the union bound, including for corner parameters. -/
theorem dense_interval (k : ℕ) (hk : 0 < k) :
    ∃ d : ℝ, 0 < d ∧ d < (k : ℝ) / (k + 1) ∧
      ∀ δ : ℝ, d ≤ δ → UniformMixed.{u,v} k δ ∧ UniformCorners.{u} k δ := by
  let β : ℝ := 1 / (2 * (k+1 : ℝ))
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hb : 0 < β := by unfold β; positivity
  have heq : (k+1 : ℝ) * β = 1/2 := by unfold β; field_simp
  have h1 : 0 < 1 - β - k * β := by linarith
  have hβ' : β ≤ 1 := by nlinarith
  let e := (β^2/2)^2/2
  have he : 0 < e := by unfold e; positivity
  have hK : 0 < (k+1 : ℝ) := by positivity
  have hu : max 0 (((k:ℝ)-k*e)/(k+1)) < k/(k+1 : ℝ) := by
    apply max_lt (by positivity)
    exact (div_lt_div_iff_of_pos_right hK).mpr (sub_lt_self _ (by positivity))
  obtain ⟨d,hd,hd'⟩ := exists_between hu
  refine ⟨d,(max_lt_iff.mp hd).1,hd',?_⟩
  intro δ hδ
  have hm := (div_lt_iff₀ hK).mp ((max_lt_iff.mp hd).2.trans_le hδ)
  have h2 : 0 < δ - k * (1 - δ - (β^2/2)^2/2) := by unfold e at hm; linarith
  exact ⟨mixed_dense hb hβ' h1 h2,corners_of_mixed (mixed_dense hb hβ' h1 h2)⟩

end Szemeredi
end
end

/-! ## TreeMin -/

/-! # The one-site law and range of dependence of strict local minima -/
section
noncomputable section
open Set FreeGroup MeasureTheory Filter ProbabilityTheory
open scoped ENNReal
namespace Szemeredi.Tree

variable {Ω G ι α : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]

def first (i : ι) : Set (ι → ℝ) := {f | ∀ j, i ≠ j → f i < f j}

theorem first_meas [Countable ι] (i : ι) : MeasurableSet (first i) := by
  have he : first i = ⋂ j, ⋂ _ : i ≠ j, {f : ι → ℝ | f i < f j} := by
    ext f
    simp [first]
  rw [he]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

theorem no_tie {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h : IndepFun f g μ) (hl : μ.map g = ν) :
    ∀ᵐ ω ∂μ, f ω ≠ g ω := by
  apply (measure_eq_zero_iff_ae_notMem (μ := μ)
    (s := (fun ω => (f ω,g ω)) ⁻¹' diagonal ℝ)).mp
  rw [← Measure.map_apply (hf.prodMk hg) measurableSet_diagonal,
    h.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,hl,
    Measure.prod_apply measurableSet_diagonal]
  have he (x : ℝ) : Prod.mk x ⁻¹' diagonal ℝ = {x} := by
    ext y
    exact eq_comm
  simp [he]

/-- A vector of independent, identically distributed atomless labels has
a uniform location of its minimum. -/
theorem first_mass [Fintype ι] (U : ι → Ω → ℝ) (hm : ∀ i, Measurable (U i))
    (hi : iIndepFun U μ) (hl : ∀ i, μ.map (U i) = ν) (a : ι) :
    μ.real ((fun ω i => U i ω) ⁻¹' first a) = 1 / Fintype.card ι := by
  classical
  let E (i : ι) := (fun ω j => U j ω) ⁻¹' first i
  have hmE (i : ι) : MeasurableSet (E i) := (first_meas i).preimage (Measurable.of_eval hm)
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun ω h h' => (h j hij).asymm (h' i hij.symm)
  have hnt : ∀ᵐ ω ∂μ, ∀ i j, i ≠ j → U i ω ≠ U j ω := by
    simp only [ae_all_iff]
    exact fun i j hij => no_tie (hm i) (hm j) (hi.indepFun hij) (hl j)
  have hfull : (⋃ i, E i) =ᵐ[μ] Set.univ := by
    filter_upwards [hnt] with ω hω
    obtain ⟨i,_,hi'⟩ := Finset.univ.exists_min_image (fun j => U j ω)
      ⟨a,Finset.mem_univ _⟩
    exact propext ⟨fun _ => mem_univ _,fun _ => mem_iUnion.mpr ⟨i,
      fun j hij => lt_of_le_of_ne (hi' j (Finset.mem_univ _)) (hω i j hij)⟩⟩
  have hv (e : Equiv.Perm ι) :
      μ.real ((fun ω j => U (e j) ω) ⁻¹' first a) =
        (Measure.pi (fun _ : ι => ν)).real (first a) := by
    have hvec := (hi.precomp e.injective).map_fun_eq_pi_map
      (fun j => (hm (e j)).aemeasurable)
    simp only [hl] at hvec
    exact (show MeasurePreserving (fun ω j => U (e j) ω) μ (Measure.pi (fun _ : ι => ν)) from
      ⟨Measurable.of_eval (fun j => hm (e j)),hvec⟩).measureReal_preimage
        (first_meas a).nullMeasurableSet
  have he (i : ι) : μ.real (E i) = μ.real (E a) := by
    let e := Equiv.swap a i
    have he' : E i = (fun ω j => U (e j) ω) ⁻¹' first a := by
      ext ω
      have hea : e a = i := Equiv.swap_apply_left _ _
      change (∀ j, i ≠ j → U i ω < U j ω) ↔ ∀ j, a ≠ j → U (e a) ω < U (e j) ω
      rw [← hea]
      exact ⟨fun h j hj => h _ (e.injective.ne hj),fun h j hj => by
        obtain ⟨k,rfl⟩ := e.surjective j
        exact h k (fun heq => hj (congrArg e heq))⟩
    rw [he']
    exact (hv e).trans (hv 1).symm
  have hs := measureReal_congr hfull
  rw [measureReal_iUnion_fintype hd hmE] at hs
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨a⟩
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_comm]
  simpa [E] using hs

abbrev Site (α : Type*) := Option (α × Bool)

def offset : Site α → FreeGroup α
  | none => 1
  | some (a,true) => FreeGroup.of a
  | some (a,false) => (FreeGroup.of a)⁻¹

theorem offset_inj : Function.Injective (offset (α := α)) := by
  classical
  intro i j h
  have h' := congrArg FreeGroup.toWord h
  rcases i with _|⟨a,_|_⟩ <;> rcases j with _|⟨b,_|_⟩ <;>
    simp [offset,FreeGroup.toWord_inv,FreeGroup.invRev] at h' ⊢ <;> exact h'

def sample (U : FreeGroup α → Ω → ℝ) (x : FreeGroup α) (ω : Ω) (j : Site α) :=
  U (offset j * x) ω

def selected (U : FreeGroup α → Ω → ℝ) (x : FreeGroup α) : Set Ω :=
  {ω | x ∈ minima (fun y => U y ω)}

omit [MeasurableSpace Ω] in
theorem selected_eq (U : FreeGroup α → Ω → ℝ) (x : FreeGroup α) :
    selected U x = sample U x ⁻¹' first none := by
  ext ω
  change (∀ a, U x ω < U (of a*x) ω ∧ U x ω < U ((of a)⁻¹*x) ω) ↔
    ∀ j, none ≠ j → U (offset none*x) ω < U (offset j*x) ω
  rw [show (offset none : FreeGroup α) = 1 from rfl, one_mul]
  constructor
  · rintro h (_|⟨a,_|_⟩) hj
    · exact (hj rfl).elim
    · exact (h a).2
    · exact (h a).1
  · exact fun h a => ⟨h (some (a,true)) (by simp),h (some (a,false)) (by simp)⟩

variable [Fintype α] {U : FreeGroup α → Ω → ℝ}

theorem selected_meas (hm : ∀ x, Measurable (U x)) (x : FreeGroup α) :
    MeasurableSet (selected U x) := by
  rw [selected_eq]
  exact (first_meas none).preimage (Measurable.of_eval (fun _ => hm _))

theorem selected_mass (hm : ∀ x, Measurable (U x)) (hi : iIndepFun U μ)
    (hl : ∀ x, μ.map (U x) = ν) (x : FreeGroup α) :
    μ.real (selected U x) = 1 / (Fintype.card (Site α) : ℝ) := by
  rw [selected_eq]
  have hj : Function.Injective (fun j : Site α => offset j * x) :=
    fun _ _ h => offset_inj (mul_right_cancel h)
  exact first_mass (fun j : Site α => U (offset j * x)) (fun _ => hm _)
    (hi.precomp hj) (fun _ => hl _) none

/-- A set of at most 25 possible dependent centres for two generators.
This deliberately allows repeated offsets and uses no exact growth formula. -/
def near [DecidableEq α] (x : FreeGroup α) : Finset (FreeGroup α) :=
  (Finset.univ : Finset (Site α × Site α)).image
    (fun p => (offset p.2)⁻¹ * (offset p.1*x))

theorem near_card [DecidableEq α] (x : FreeGroup α) :
    (near x).card ≤ Fintype.card (Site α) ^ 2 := by
  unfold near
  apply Finset.card_image_le.trans
  simp [sq]

omit [IsProbabilityMeasure μ] in
theorem selected_pair [DecidableEq α] (hm : ∀ x, Measurable (U x)) (hi : iIndepFun U μ)
    (x y : FreeGroup α) (hy : y ∉ near x) :
    μ.real (selected U x ∩ selected U y) = μ.real (selected U x) * μ.real (selected U y) := by
  let W (z : FreeGroup α) := Set.range (fun i : Site α => offset i*z)
  have hd : Disjoint (W x) (W y) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
    exact hy (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,by simpa using
      (inv_mul_eq_iff_eq_mul.mpr hj.symm : (offset j)⁻¹ * (offset i*x) = y)⟩)
  let obs (z : FreeGroup α) (u : W z → ℝ) (i : Site α) :=
    u ⟨offset i*z,⟨i,rfl⟩⟩
  have hobs (z : FreeGroup α) : Measurable (obs z) :=
    Measurable.of_eval fun _ => measurable_pi_apply _
  have h' : IndepFun (sample U x) (sample U y) μ :=
    (hi.indepFun_set _ _ hd hm).comp (hobs x) (hobs y)
  rw [selected_eq,selected_eq,measureReal_def,measureReal_def,measureReal_def,
    h'.measure_inter_preimage_eq_mul _ _ (first_meas none) (first_meas none),
    ENNReal.toReal_mul]

end Szemeredi.Tree
end
end

/-! ## TreeVariance -/

/-! # Word-count convergence by the second moment method -/
section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal
namespace Szemeredi.Tree
variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem ae_zero_of_summable (f : ℕ → Ω → ℝ) (hi : ∀ n, Integrable (f n) μ)
    (hn : ∀ n ω, 0 ≤ f n ω) (hs : Summable (fun n => ∫ ω, f n ω ∂μ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => f n ω) atTop (𝓝 0) := by
  let F (n : ℕ) (ω : Ω) := ENNReal.ofReal (f n ω)
  have hm (n) : AEMeasurable (F n) μ := (hi n).aemeasurable.ennreal_ofReal
  have he (n) : (∫⁻ ω, F n ω ∂μ) = ENNReal.ofReal (∫ ω, f n ω ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall (hn n))).symm
  have ht : (∫⁻ ω, ∑' n, F n ω ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hm]
    simp_rw [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg (hn n)) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) ht] with ω hω
  have h := (ENNReal.summable_toReal hω.ne).tendsto_atTop_zero
  simpa [F, ENNReal.toReal_ofReal (hn _ _)] using h

variable [IsProbabilityMeasure μ] {p : ℝ}

def centered (A : Set Ω) (p : ℝ) (ω : Ω) : ℝ := A.indicator 1 ω - p

theorem centered_product {A B : Set Ω} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hma : μ.real A = p) (hmb : μ.real B = p) :
    Integrable (fun ω => centered A p ω * centered B p ω) μ ∧
    (∫ ω, centered A p ω * centered B p ω ∂μ) = μ.real (A ∩ B) - p^2 := by
  have he : (fun ω => centered A p ω * centered B p ω) =
      (fun ω => (A ∩ B).indicator 1 ω - A.indicator 1 ω * p - B.indicator 1 ω * p + p*p) := by
    funext ω
    by_cases hx : ω ∈ A <;> by_cases hy : ω ∈ B <;>
      simp [centered,hx,hy] <;> ring
  have hu : Integrable (1 : Ω → ℝ) μ := integrable_const _
  have h1 := hu.indicator (ha.inter hb)
  have h2 := (hu.indicator ha).mul_const p
  have h3 := (hu.indicator hb).mul_const p
  rw [he]
  refine ⟨((h1.sub h2).sub h3).add (integrable_const _),?_⟩
  have h12 : Integrable (fun ω => (A ∩ B).indicator 1 ω - A.indicator 1 ω * p) μ :=
    h1.sub h2
  have h123 : Integrable (fun ω => (A ∩ B).indicator 1 ω - A.indicator 1 ω * p -
      B.indicator 1 ω * p) μ := h12.sub h3
  rw [integral_add h123 (integrable_const _), integral_sub h12 h3,
    integral_sub h1 h2, integral_mul_const, integral_mul_const,integral_const,
    integral_indicator_one (ha.inter hb), integral_indicator_one ha, integral_indicator_one hb,
    hma,hmb]
  simp
  ring

def observed (A : G → Set Ω) (W : Finset G) (ω : Ω) : ℝ :=
  (∑ x ∈ W, (A x).indicator 1 ω) / (W.card : ℝ)

theorem variance_bound (A : G → Set Ω) (hm : ∀ x, MeasurableSet (A x))
    (hp : ∀ x, μ.real (A x) = p) (D : G → Finset G) {K : ℕ}
    (hk : ∀ x, (D x).card ≤ K)
    (hi : ∀ x y, y ∉ D x → μ.real (A x ∩ A y) = μ.real (A x) * μ.real (A y))
    (W : Finset G) (hw : 0 < W.card) :
    Integrable (fun ω => (observed A W ω - p)^2) μ ∧
      (∫ ω, (observed A W ω - p)^2 ∂μ) ≤ (K : ℝ) / W.card := by
  classical
  let Z x := centered (A x) p
  let C x y ω := Z x ω * Z y ω
  have hc (x y : G) : Integrable (C x y) μ :=
    (centered_product (hm x) (hm y) (hp x) (hp y)).1
  have hx (x : G) : Integrable (fun ω => ∑ y ∈ W, C x y ω) μ :=
    integrable_finsetSum W fun y _ => hc x y
  have hn : (0 : ℝ) < W.card := by exact_mod_cast hw
  have hform : (fun ω => (observed A W ω - p)^2) =
      (fun ω => (∑ x ∈ W, ∑ y ∈ W, C x y ω) / (W.card : ℝ)^2) := by
    funext ω
    have he : observed A W ω - p = (∑ x ∈ W, Z x ω) / (W.card : ℝ) := by
      simp only [observed,Z,centered,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
      field_simp
    rw [he,div_pow,sq,Finset.sum_mul]
    simp only [Finset.mul_sum,C]
  rw [hform]
  refine ⟨(integrable_finsetSum W fun x _ => hx x).div_const _,?_⟩
  have hpoint (x y : G) : (∫ ω, C x y ω ∂μ) ≤ if y ∈ D x then 1 else 0 := by
    have he : (∫ ω, C x y ω ∂μ) = μ.real (A x ∩ A y) - p^2 :=
      (centered_product (hm x) (hm y) (hp x) (hp y)).2
    rw [he]
    split
    · exact (sub_le_self _ (sq_nonneg p)).trans measureReal_le_one
    · next hy => rw [hi x y hy,hp,hp,sq,sub_self]
  have hrow (x : G) : (∫ ω, ∑ y ∈ W, C x y ω ∂μ) ≤ (K : ℝ) := by
    rw [integral_finsetSum W (fun y _ => hc x y)]
    apply (Finset.sum_le_sum (s := W) (fun y _ => hpoint x y)).trans
    rw [Finset.sum_boole]
    have hsub : W.filter (fun y => y ∈ D x) ⊆ D x := fun _ hy => (Finset.mem_filter.mp hy).2
    exact_mod_cast (Finset.card_le_card hsub).trans (hk x)
  rw [integral_div,integral_finsetSum W (fun x _ => hx x)]
  have htotal := Finset.sum_le_sum (s := W) fun x _ => hrow x
  rw [Finset.sum_const,nsmul_eq_mul] at htotal
  apply (div_le_div_of_nonneg_right htotal (sq_nonneg _)).trans
  exact le_of_eq (by field_simp)

theorem observed_limit (A : G → Set Ω) (hm : ∀ x, MeasurableSet (A x))
    (hp : ∀ x, μ.real (A x) = p) (D : G → Finset G) {K : ℕ}
    (hk : ∀ x, (D x).card ≤ K)
    (hi : ∀ x y, y ∉ D x → μ.real (A x ∩ A y) = μ.real (A x) * μ.real (A y))
    (W : ℕ → Finset G) (hw : ∀ n, 0 < (W n).card)
    (hs : Summable (fun n => 1 / ((W n).card : ℝ))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => observed A (W n) ω) atTop (𝓝 p) := by
  let f (n : ℕ) (ω : Ω) := (observed A (W n) ω - p)^2
  have hh (n) := variance_bound A hm hp D hk hi (W n) (hw n)
  have hsum : Summable (fun n => ∫ ω, f n ω ∂μ) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => sq_nonneg _)) _
      (hs.mul_left (K : ℝ))
    exact fun n => by simpa [f,div_eq_mul_inv] using (hh n).2
  filter_upwards [ae_zero_of_summable f (fun n => (hh n).1) (fun _ _ => sq_nonneg _) hsum]
      with ω hω
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [Function.comp_def, f, Real.sqrt_sq_eq_abs,Real.dist_eq] using
    (Real.continuous_sqrt.tendsto 0).comp hω

end Szemeredi.Tree
end
end

/-! ## TreeCounts -/

/-! # Ball and sphere frequencies versus measure-preserving density in the free group -/
section
noncomputable section
open Set FreeGroup MeasureTheory Filter ProbabilityTheory Topology
namespace Szemeredi.Tree

abbrev F := FreeGroup (Fin 2)

theorem sphere_finite (n : ℕ) : {x : F | x.norm = n}.Finite := by
  refine (Set.finite_range (fun f : Fin n → Fin 2 × Bool => FreeGroup.mk (List.ofFn f))).subset ?_
  intro x hx
  change x.toWord.length = n at hx
  subst n
  exact ⟨x.toWord.get,by simp [List.ofFn_get,mk_toWord]⟩

theorem ball_finite (n : ℕ) : {x : F | x.norm ≤ n}.Finite := by
  refine ((Set.finite_Iic n).biUnion (fun k _ => sphere_finite k)).subset ?_
  exact fun x hx => Set.mem_iUnion₂.mpr ⟨x.norm,hx,rfl⟩

def sphere (n : ℕ) : Finset F := (sphere_finite n).toFinset
def ball (n : ℕ) : Finset F := (ball_finite n).toFinset

@[simp] theorem mem_sphere {n : ℕ} {x : F} : x ∈ sphere n ↔ x.norm = n :=
  (sphere_finite n).mem_toFinset

@[simp] theorem mem_ball {n : ℕ} {x : F} : x ∈ ball n ↔ x.norm ≤ n :=
  (ball_finite n).mem_toFinset

/-- Distinct positive words give a sufficient exponential lower bound. -/
theorem sphere_growth (n : ℕ) : 2^n ≤ (sphere n).card := by
  let L (f : Fin n → Fin 2) := (List.ofFn f).map (fun a => (a,true))
  let w f := FreeGroup.mk (L f)
  have hr (f) : IsReduced (L f) :=
    (List.pairwise_map.mpr (List.pairwise_of_forall fun _ _ _ => rfl)).isChain
  have he (f) : (w f).toWord = L f :=
    FreeGroup.toWord_mk.trans (hr f).reduce_eq
  have hj : Function.Injective w := by
    intro f g h
    have h' := congrArg FreeGroup.toWord h
    rw [he,he] at h'
    apply List.ofFn_injective
    exact (List.map_injective_iff.mpr (show Function.Injective (fun a : Fin 2 => (a,true))
      from fun _ _ ha => congrArg Prod.fst ha)) h'
  have hm : Set.MapsTo w (↑(Finset.univ : Finset (Fin n → Fin 2))) ↑(sphere n) := by
    intro f _
    apply mem_sphere.mpr
    rw [FreeGroup.norm,he]
    simp [L]
  simpa [Fintype.card_fun] using Finset.card_le_card_of_injOn w hm hj.injOn

theorem ball_growth (n : ℕ) : 2^n ≤ (ball n).card :=
  (sphere_growth n).trans (Finset.card_le_card fun _ h => mem_ball.mpr (mem_sphere.mp h).le)

theorem reciprocal_sum (W : ℕ → Finset F) (hw : ∀ n, 2^n ≤ (W n).card) :
    Summable (fun n => 1 / ((W n).card : ℝ)) := by
  apply Summable.of_nonneg_of_le (fun n => by positivity) _
    (summable_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num))
  intro n
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hw n)

open Classical in
def frequency (B : Set F) (W : Finset F) : ℝ :=
  ((W.filter (· ∈ B)).card : ℝ) / W.card

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {U : F → Ω → ℝ}

omit [MeasurableSpace Ω] in
theorem observed_eq (U : F → Ω → ℝ) (W : Finset F) (ω : Ω) :
    observed (selected U) W ω = frequency (minima (fun x => U x ω)) W := by
  classical
  unfold observed frequency
  simp only [Set.indicator_apply,Pi.one_apply,selected,Set.mem_ofPred_eq,Finset.sum_boole]

theorem frequency_limit {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hm : ∀ x, Measurable (U x)) (hi : iIndepFun U μ)
    (hl : ∀ x, μ.map (U x) = ν) (W : ℕ → Finset F) (hw : ∀ n, 2^n ≤ (W n).card) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => frequency (minima (fun x => U x ω)) (W n)) atTop (𝓝 (1/5)) := by
  have h := observed_limit (selected U) (selected_meas hm) (selected_mass hm hi hl)
    near near_card (selected_pair hm hi) W (fun n => lt_of_lt_of_le (by positivity) (hw n))
    (reciprocal_sum W hw)
  simpa [observed_eq,Site] using h

abbrev unitLaw : Measure ℝ := volume.restrict (Set.Icc 0 1)

omit [IsProbabilityMeasure μ] in
theorem fair_of_uniform (hm : ∀ x, Measurable (U x)) (hi : iIndepFun U μ)
    (hl : ∀ x, μ.map (U x) = unitLaw) : FairLabels U μ := by
  refine ⟨hm,hi,fun x => ?_⟩
  have he : Iio (1/2 : ℝ) ∩ Icc 0 1 = Ico 0 (1/2) := by
    ext y
    simp only [mem_inter_iff,mem_Iio,mem_Icc,mem_Ico]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,by linarith [h.2]⟩⟩
  rw [measureReal_def,← Measure.map_apply (hm x) measurableSet_Iio, hl,
    Measure.restrict_apply measurableSet_Iio,he,Real.volume_Ico]
  norm_num

attribute [local instance] wordCountable

/-- The tree example: dmp, both word-metric limits, and exclusion of all nontrivial
subgroup cosets hold simultaneously almost surely. -/
theorem uniform_tree (hm : ∀ x, Measurable (U x)) (hi : iIndepFun U μ)
    (hl : ∀ x, μ.map (U x) = unitLaw) :
    ∀ᵐ ω ∂μ,
      let B := minima (fun x => U x ω)
      dmp B = 1/2 ∧
        Tendsto (fun n => frequency B (ball n)) atTop (𝓝 (1/5)) ∧
        Tendsto (fun n => frequency B (sphere n)) atTop (𝓝 (1/5)) ∧
        ∀ (w : F) (H : Subgroup F), H ≠ ⊥ → ∃ x ∈ H, w*x ∉ B := by
  have hp : IsProbabilityMeasure unitLaw := by
    constructor
    simp [unitLaw,Real.volume_Icc]
  filter_upwards [(fair_of_uniform hm hi hl).density_no_coset,
    frequency_limit hm hi hl ball ball_growth,frequency_limit hm hi hl sphere sphere_growth]
    with ω hω hb hs
  exact ⟨hω.1,hb,hs,hω.2⟩

/-- An unconditional realization on the canonical product space. -/
theorem tree_example :
    ∃ u : F → ℝ, (∀ x, u x ∈ Set.Icc 0 1) ∧
      dmp (minima u) = 1/2 ∧
      Tendsto (fun n => frequency (minima u) (ball n)) atTop (𝓝 (1/5)) ∧
      Tendsto (fun n => frequency (minima u) (sphere n)) atTop (𝓝 (1/5)) ∧
      (∀ (w : F) (H : Subgroup F), H ≠ ⊥ → ∃ x ∈ H, w*x ∉ minima u) ∧
      (∀ C, C ∈ hull (minima u) ↔ Independent {x | C x = true}) := by
  have hp : IsProbabilityMeasure unitLaw := by
    constructor
    simp [unitLaw,Real.volume_Icc]
  let P := Measure.infinitePi (fun _ : F => unitLaw)
  have hp' : IsProbabilityMeasure P := by unfold P; infer_instance
  let V (x : F) (ω : F → ℝ) := ω x
  have hm (x : F) : Measurable (V x) := measurable_pi_apply x
  have hi : iIndepFun V P :=
    iIndepFun_infinitePi (P := fun _ : F => unitLaw) (X := fun _ => id) (fun _ => measurable_id)
  have hl (x : F) : P.map (V x) = unitLaw :=
    Measure.infinitePi_map_eval (fun _ : F => unitLaw) x
  have hs : ∀ᵐ ω ∂P, ∀ x, V x ω ∈ Icc 0 1 := by
    apply ae_all_iff.mpr
    intro x
    rw [ae_iff]
    change P (V x ⁻¹' (Icc 0 1)ᶜ) = 0
    rw [← Measure.map_apply (hm x) measurableSet_Icc.compl,hl,
      Measure.restrict_apply measurableSet_Icc.compl,compl_inter_self,measure_empty]
  obtain ⟨ω,⟨hd,hb,hsp,hc⟩,hu,hw⟩ :=
    ((uniform_tree hm hi hl).and (hs.and (fair_of_uniform hm hi hl).density)).exists
  exact ⟨ω,hu,hd,hb,hsp,hc,hw.2⟩

end Szemeredi.Tree
end
end

/-! ## GraphTests -/

section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph

/-! # Graph limits and tests on whole faces

Each time has a law on a product of faces. The joint law may vary even
when every face marginal is fixed. We prove convergence of the tests on
the Boolean algebra of measurable rectangles. The proof uses regularity
only on the individual marginals.
-/

variable {I X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
  {μ : I → ProbabilityMeasure X}

/-- Uniform approximation from inside by closed subsets at every time. -/
def Inner (μ : I → ProbabilityMeasure X) (A : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K ⊆ A, IsClosed K ∧ ∀ i, (μ i : Measure X).real (A \ K) < ε

structure Test (μ : I → ProbabilityMeasure X) (A : Set X) : Prop where
  measurable : MeasurableSet A
  inside : Inner μ A
  outside : Inner μ Aᶜ

variable {A B : Set X}

theorem Inner.inter (ha : Inner μ A) (hb : Inner μ B) : Inner μ (A ∩ B) := by
  intro ε he
  obtain ⟨C,hC,hc,h1⟩ := ha _ (half_pos he)
  obtain ⟨D,hD,hd,h2⟩ := hb _ (half_pos he)
  refine ⟨C ∩ D,inter_subset_inter hC hD,hc.inter hd,fun i => ?_⟩
  have hs : (A ∩ B) \ (C ∩ D) ⊆ (A \ C) ∪ (B \ D) := by
    intro x hx
    simp only [Set.mem_sdiff,mem_union,mem_inter_iff] at hx ⊢
    tauto
  apply lt_of_le_of_lt ((measureReal_mono hs).trans (measureReal_union_le _ _))
  linarith [h1 i,h2 i]

theorem Inner.union (ha : Inner μ A) (hb : Inner μ B) : Inner μ (A ∪ B) := by
  intro ε he
  obtain ⟨C,hC,hc,h1⟩ := ha _ (half_pos he)
  obtain ⟨D,hD,hd,h2⟩ := hb _ (half_pos he)
  refine ⟨C ∪ D,union_subset_union hC hD,hc.union hd,fun i => ?_⟩
  have hs : (A ∪ B) \ (C ∪ D) ⊆ (A \ C) ∪ (B \ D) := by
    intro x hx
    simp only [Set.mem_sdiff,mem_union] at hx ⊢
    tauto
  apply lt_of_le_of_lt ((measureReal_mono hs).trans (measureReal_union_le _ _))
  linarith [h1 i,h2 i]

theorem Test.inter (ha : Test μ A) (hb : Test μ B) : Test μ (A ∩ B) :=
  ⟨ha.measurable.inter hb.measurable,ha.inside.inter hb.inside,
    by rw [compl_inter]; exact ha.outside.union hb.outside⟩

theorem Test.compl (ha : Test μ A) : Test μ Aᶜ :=
  ⟨ha.measurable.compl,ha.outside,by simpa using ha.inside⟩

theorem Test.union (ha : Test μ A) (hb : Test μ B) : Test μ (A ∪ B) :=
  ⟨ha.measurable.union hb.measurable,ha.inside.union hb.inside,
    by rw [compl_union]; exact ha.outside.inter hb.outside⟩

theorem Inner.closed (μ : I → ProbabilityMeasure X) (ha : IsClosed A) : Inner μ A :=
  fun _ he => ⟨A,Subset.rfl,ha,fun _ => by simpa using he⟩

variable [BorelSpace X]
theorem Test.clopen (μ : I → ProbabilityMeasure X) (ha : IsClopen A) : Test μ A :=
  ⟨ha.isClosed.measurableSet, .closed _ ha.isClosed,.closed _ ha.isOpen.isClosed_compl⟩

theorem Test.biInter {J : Type*} (F : Finset J) {E : J → Set X}
    (h : ∀ j ∈ F, Test μ (E j)) : Test μ (⋂ j ∈ F, E j) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using (Test.clopen μ isClopen_univ)
  | @insert a F ha ih =>
    rw [Finset.set_biInter_insert]
    exact (h a (Finset.mem_insert_self _ _)).inter (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

variable [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y] [MetrizableSpace Y]
  [SecondCountableTopology Y] {g : X → Y} {ν : ProbabilityMeasure Y}

omit [BorelSpace X] in
theorem Inner.marginal (hg : Continuous g)
    (hp : ∀ i, MeasurePreserving g (μ i : Measure X) (ν : Measure Y))
    {D : Set Y} (hd : MeasurableSet D) : Inner μ (g ⁻¹' D) := by
  intro ε he
  obtain ⟨K,hk,hc,hm⟩ := hd.exists_isClosed_sdiff_lt
    (measure_ne_top (ν : Measure Y) _) (ENNReal.ofReal_pos.mpr he).ne'
  refine ⟨g ⁻¹' K,preimage_mono hk,hc.preimage hg,fun i => ?_⟩
  rw [← preimage_sdiff, (hp i).measureReal_preimage
    (hd.diff hc.measurableSet).nullMeasurableSet]
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hm

theorem Test.marginal (hg : Continuous g)
    (hp : ∀ i, MeasurePreserving g (μ i : Measure X) (ν : Measure Y))
    {D : Set Y} (hd : MeasurableSet D) : Test μ (g ⁻¹' D) :=
  ⟨hd.preimage hg.measurable, .marginal hg hp hd,.marginal hg hp hd.compl⟩

variable [MetrizableSpace X] {L : Filter I} {ρ : ProbabilityMeasure X}

theorem Inner.eventually_lt (ht : Tendsto μ L (𝓝 ρ)) (ha : Inner μ A)
    {b : ℝ} (hb : (ρ : Measure X).real A < b) :
    ∀ᶠ i in L, (μ i : Measure X).real A < b := by
  obtain ⟨c,hc,hb⟩ := exists_between hb
  obtain ⟨K,hk,hcl,he⟩ := ha (b-c) (by linarith)
  have hK := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht hcl
  have hlt : (ρ : Measure X) K < ENNReal.ofReal c :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr
      ((measureReal_mono hk).trans_lt hc)
  filter_upwards [eventually_lt_of_limsup_lt (hK.trans_lt hlt)] with i hi
  have h1 : (μ i : Measure X).real K < c :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hi
  have h2 : A ⊆ K ∪ (A \ K) := by intro x hx; simp; tauto
  apply lt_of_le_of_lt ((measureReal_mono h2).trans (measureReal_union_le _ _))
  linarith [he i]

theorem Test.tendsto (ht : Tendsto μ L (𝓝 ρ)) (ha : Test μ A) :
    Tendsto (fun i => (μ i : Measure X).real A) L (𝓝 ((ρ : Measure X).real A)) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun _ hb => ha.inside.eventually_lt ht hb⟩
  have h : (ρ : Measure X).real Aᶜ < 1-b := by
    rw [probReal_compl_eq_one_sub ha.measurable]
    linarith
  filter_upwards [ha.outside.eventually_lt ht h] with i hi
  rw [probReal_compl_eq_one_sub ha.measurable] at hi
  linarith

theorem clopen_tendsto (ht : Tendsto μ L (𝓝 ρ)) (ha : IsClopen A) :
    Tendsto (fun i => (μ i : Measure X).real A) L (𝓝 ((ρ : Measure X).real A)) :=
  (Test.clopen μ ha).tendsto ht


variable [CompactSpace X]

def limit (p : Ultrafilter I) (μ : I → ProbabilityMeasure X) : ProbabilityMeasure X :=
  Ultrafilter.extend μ p

theorem limit_tendsto (p : Ultrafilter I) (μ : I → ProbabilityMeasure X) :
    Tendsto μ (p : Filter I) (𝓝 (limit p μ)) := by
  have h := (ultrafilter_extend_eq_iff (f := μ) (b := p)).mp rfl
  rwa [Ultrafilter.coe_map] at h

omit [SecondCountableTopology Y] in
theorem limit_fixed (p : Ultrafilter I) (hg : Continuous g)
    (hp : ∀ i, MeasurePreserving g (μ i : Measure X) (ν : Measure Y)) :
    MeasurePreserving g (limit p μ : Measure X) (ν : Measure Y) := by
  have ht := (ProbabilityMeasure.continuous_map hg).continuousAt.tendsto.comp (limit_tendsto p μ)
  have fixed : (fun i => (μ i).map g) = fun _ => ν :=
    funext fun i => ProbabilityMeasure.toMeasure_injective (hp i).map_eq
  have he : (limit p μ).map g = ν := tendsto_nhds_unique ht (by
    change Tendsto (fun i => (μ i).map g) _ _
    rw [fixed]
    exact tendsto_const_nhds)
  exact ⟨hg.measurable,congrArg ProbabilityMeasure.toMeasure he⟩

end Szemeredi.Graph
end
end

/-! ## GraphOperator -/

section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # The conditional expectation operator of a joining -/
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

abbrev Hilb {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X) :=
  H (μ : Measure X)

def mark (μ : ProbabilityMeasure X) {A : Set X} (ha : MeasurableSet A) : Hilb μ :=
  indicatorConstLp 2 ha (measure_ne_top _ _) 1

structure Joining (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) where
  law : ProbabilityMeasure (X × Y)
  input : MeasurePreserving Prod.fst (law : Measure (X × Y)) (μ : Measure X)
  output : MeasurePreserving Prod.snd (law : Measure (X × Y)) (ν : Measure Y)

namespace Joining
variable {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} (J : Joining μ ν)

def left : Hilb μ →ₗᵢ[ℝ] Hilb J.law := Lp.compMeasurePreservingₗᵢ ℝ _ J.input
def right : Hilb ν →ₗᵢ[ℝ] Hilb J.law := Lp.compMeasurePreservingₗᵢ ℝ _ J.output

def op : Hilb ν →L[ℝ] Hilb μ :=
  (ContinuousLinearMap.adjoint J.left.toContinuousLinearMap).comp J.right.toContinuousLinearMap

theorem pairing (f : Hilb μ) (g : Hilb ν) :
    ⟪f,J.op g⟫ = ⟪J.left f, J.right g⟫ := by
  exact ContinuousLinearMap.adjoint_inner_right J.left.toContinuousLinearMap f (J.right g)

theorem op_norm (g : Hilb ν) : ‖J.op g‖ ≤ ‖g‖ := by
  have h := real_inner_le_norm (J.left (J.op g)) (J.right g)
  rw [← J.pairing,real_inner_self_eq_norm_sq,LinearIsometry.norm_map,
    LinearIsometry.norm_map] at h
  nlinarith [norm_nonneg (J.op g),norm_nonneg g]

theorem rect {A : Set X} {B : Set Y} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    ⟪mark μ ha,J.op (mark ν hb)⟫ = (J.law : Measure _).real (A ×ˢ B) := by
  rw [J.pairing]
  exact L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
    (ha.preimage J.input.measurable) (hb.preimage J.output.measurable)

variable (D : Joining μ μ)

theorem fixed (f : Hilb μ) : D.op f = f ↔ D.left f = D.right f := by
  have he : ‖D.left f - D.right f‖^2 =
      ‖f‖^2 - 2*⟪f,D.op f⟫ + ‖f‖^2 := by
    rw [norm_sub_sq_real,D.pairing,LinearIsometry.norm_map,LinearIsometry.norm_map]
  constructor
  · intro h
    rw [h,real_inner_self_eq_norm_sq] at he
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    nlinarith
  · intro h
    apply ext_inner_left ℝ
    intro y
    rw [D.pairing,← h,LinearIsometry.inner_map_map]

theorem fixed_ae (f : Hilb μ) : D.op f = f ↔
    f ∘ Prod.fst =ᵐ[(D.law : Measure (X × X))] f ∘ Prod.snd := by
  rw [D.fixed]
  have hl : D.left f =ᵐ[(D.law : Measure _)] f ∘ Prod.fst :=
    Lp.coeFn_compMeasurePreserving f D.input
  have hr : D.right f =ᵐ[(D.law : Measure _)] f ∘ Prod.snd :=
    Lp.coeFn_compMeasurePreserving f D.output
  constructor
  · intro h
    rw [h] at hl
    exact hl.symm.trans hr
  · exact fun h => Lp.ext (hl.trans (h.trans hr.symm))

end Joining
end Szemeredi.Graph
end
end

/-! ## GraphFactor -/

section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # The stationary factor of an idempotent joining -/
namespace Joining
variable {X : Type*} [m : MeasurableSpace X] {μ : ProbabilityMeasure X} (D : Joining μ μ)

def agreed (A : Set X) : Prop :=
  MeasurableSet A ∧ ∀ᵐ z ∂(D.law : Measure (X × X)), z.1 ∈ A ↔ z.2 ∈ A

@[instance_reducible] def factor : MeasurableSpace X where
  MeasurableSet' := D.agreed
  measurableSet_empty := ⟨.empty,Eventually.of_forall fun _ => Iff.rfl⟩
  measurableSet_compl _ h := ⟨h.1.compl,h.2.mono fun _ hz => not_congr hz⟩
  measurableSet_iUnion A h := by
    refine ⟨MeasurableSet.iUnion (fun n => (h n).1),?_⟩
    filter_upwards [ae_all_iff.mpr (fun n => (h n).2)] with z hz
    simp only [mem_iUnion]
    exact exists_congr hz

theorem factor_le : D.factor ≤ m := fun _ ha => ha.1

theorem fixed_meas (f : Hilb μ) : D.op f = f ↔ Measurable[D.factor] (f : X → ℝ) := by
  rw [D.fixed_ae]
  constructor
  · intro h A hA
    refine ⟨(Lp.stronglyMeasurable f).measurable hA,?_⟩
    filter_upwards [h] with z hz
    change f z.1 = f z.2 at hz
    exact Iff.of_eq (congrArg (· ∈ A) hz)
  · intro h
    have he (r : ℚ) : ∀ᵐ z ∂(D.law : Measure (X × X)), f z.1 < r ↔ f z.2 < r :=
      (show D.agreed (f ⁻¹' Iio (r : ℝ)) from h measurableSet_Iio).2
    filter_upwards [ae_all_iff.mpr he] with z hz
    change f z.1 = f z.2
    rcases lt_trichotomy (f z.1) (f z.2) with h'|h'|h'
    · obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn h'
      exact (h₂.not_ge ((hz q).mp h₁).le).elim
    · exact h'
    · obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn h'
      exact (h₂.not_ge ((hz q).mpr h₁).le).elim

theorem fixed_aestrong (f : Hilb μ) :
    D.op f = f ↔ AEStronglyMeasurable[D.factor] f (μ : Measure X) := by
  refine ⟨fun h => ((D.fixed_meas f).mp h).stronglyMeasurable.aestronglyMeasurable,?_⟩
  intro h
  apply (D.fixed_ae f).mpr
  have hl := D.input.quasiMeasurePreserving.ae_eq_comp h.ae_eq_mk
  have hr := D.output.quasiMeasurePreserving.ae_eq_comp h.ae_eq_mk
  refine hl.trans (EventuallyEq.trans ?_ hr.symm)
  have he (r : ℚ) : ∀ᵐ z ∂(D.law : Measure (X × X)), h.mk f z.1 < r ↔ h.mk f z.2 < r :=
    (show D.agreed (h.mk f ⁻¹' Iio (r : ℝ)) from h.stronglyMeasurable_mk.measurable
      measurableSet_Iio).2
  filter_upwards [ae_all_iff.mpr he] with z hz
  change h.mk f z.1 = h.mk f z.2
  apply le_antisymm
  · by_contra! h'
    obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn h'
    exact h₂.not_ge ((hz q).mpr h₁).le
  · by_contra! h'
    obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn h'
    exact h₂.not_ge ((hz q).mp h₁).le

theorem pair_fixed (f g : Hilb μ) (hg : D.op g = g) :
    ⟪D.op f,g⟫ = ⟪f,g⟫ := by
  rw [real_inner_comm,D.pairing,(D.fixed g).mp hg,LinearIsometry.inner_map_map,real_inner_comm]

/-- An idempotent joining operator is exactly conditional expectation
onto the sigma field of events that agree at its two ends. -/
theorem op_eq_Q (hi : ∀ f, D.op (D.op f) = D.op f) :
    D.op = Q D.factor_le := by
  apply ContinuousLinearMap.ext
  intro f
  have h : D.op (D.op f - Q D.factor_le f) = D.op f - Q D.factor_le f := by
    rw [map_sub,hi,(D.fixed_aestrong _).mpr (Q_base _ _)]
  have h' := D.pair_fixed f _ h
  have h'' : ⟪Q D.factor_le f,D.op f - Q D.factor_le f⟫ = ⟪f,D.op f - Q D.factor_le f⟫ :=
    inner_condExpL2_eq_inner_fun (𝕜 := ℝ) D.factor_le f _ ((D.fixed_aestrong _).mp h)
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [← real_inner_self_eq_norm_sq,inner_sub_left,h',h'',sub_self]

end Joining
end Szemeredi.Graph
end
end

/-! ## ArrayRelative -/

/-!
# Conditional independence of array fields

The distinguished node has field m. The tests in r include the parents p.
The projection identity is equivalent to vanishing of the centered moments
on generating pi-systems. Neither the space nor the fields need be complete.
-/

section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds

variable {Ω : Type*} {m p r : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
  {A B : Set Ω}

/-- The conditional projection of the node given all the testing fields
uses only the strict parent fields. -/
def RelativeTo (μ : Measure Ω) (m r p : MeasurableSpace Ω) : Prop :=
  ∀ A, MeasurableSet[m] A → μ[A.indicator (1 : Ω → ℝ) | r] =ᵐ[μ]
    μ[A.indicator (1 : Ω → ℝ) | p]

abbrev bit (A : Set Ω) : Ω → ℝ := A.indicator 1

def residual (μ : Measure Ω) (p : MeasurableSpace Ω) (A : Set Ω) : Ω → ℝ :=
  bit A - μ[bit A | p]

omit m₀ in
theorem bit_bounds (A : Set Ω) (x : Ω) : 0 ≤ bit A x ∧ bit A x ≤ 1 := by
  by_cases h : x ∈ A <;> simp [bit, h]

omit m₀ in
theorem abs_bit_le (A : Set Ω) (x : Ω) : |bit A x| ≤ 1 :=
  (abs_of_nonneg (bit_bounds A x).1).trans_le (bit_bounds A x).2

variable [IsProbabilityMeasure μ]

theorem integrable_bit (hA : MeasurableSet A) : Integrable (bit A) μ :=
  (integrable_const (1 : ℝ)).indicator hA

omit [IsProbabilityMeasure μ] in
theorem measurable_residual (hp : p ≤ m) (hA : MeasurableSet[m] A) :
    Measurable[m] (residual μ p A) := by
  unfold residual bit
  exact (measurable_const.indicator hA).sub
    (stronglyMeasurable_condExp.measurable.mono hp le_rfl)

theorem integrable_residual (hA : MeasurableSet A) : Integrable (residual μ p A) μ :=
  (integrable_bit hA).sub integrable_condExp

theorem residual_bounded (hp : p ≤ m₀) (hA : MeasurableSet A) :
    ∀ᵐ x ∂μ, |residual μ p A x| ≤ 1 := by
  have hn : 0 ≤ᵐ[μ] μ[bit A | p] := condExp_nonneg (Eventually.of_forall fun x => (bit_bounds A x).1)
  have hu : μ[bit A | p] ≤ᵐ[μ] μ[fun _ => (1 : ℝ) | p] :=
    condExp_mono (integrable_bit hA) (integrable_const _) (Eventually.of_forall fun x =>
      (bit_bounds A x).2)
  rw [condExp_const hp] at hu
  filter_upwards [hn, hu] with x hx hy
  change 0 ≤ μ[bit A | p] x at hx
  change μ[bit A | p] x ≤ 1 at hy
  rw [residual, Pi.sub_apply, abs_le]
  constructor <;> linarith [(bit_bounds A x).1, (bit_bounds A x).2]

theorem setIntegral_residual_parent (hp : p ≤ m₀) (hA : MeasurableSet A)
    (hB : MeasurableSet[p] B) : (∫ x in B, residual μ p A x ∂μ) = 0 := by
  rw [residual, integral_sub' (integrable_bit hA).integrableOn integrable_condExp.integrableOn,
    setIntegral_condExp hp (integrable_bit hA) hB, sub_self]

theorem RelativeTo.centered (h : RelativeTo μ m r p) (hm : m ≤ m₀) (hr : r ≤ m₀)
    (hA : MeasurableSet[m] A) : μ[residual μ p A | r] =ᵐ[μ] 0 := by
  have he := h A hA
  have hi := integrable_bit (μ := μ) (hm A hA)
  have hc := condExp_sub (m := r) hi
    (show Integrable μ[bit A | p] μ from integrable_condExp)
  refine hc.trans ?_
  have h₂ := condExp_congr_ae (m := r) he.symm
  rw [condExp_of_stronglyMeasurable hr stronglyMeasurable_condExp integrable_condExp] at h₂
  filter_upwards [h₂] with x hx
  exact sub_eq_zero.mpr hx.symm

theorem RelativeTo.setIntegral_residual (h : RelativeTo μ m r p) (hm : m ≤ m₀) (hr : r ≤ m₀)
    (hA : MeasurableSet[m] A) (hB : MeasurableSet[r] B) :
    (∫ x in B, residual μ p A x ∂μ) = 0 := by
  rw [← setIntegral_condExp hr (integrable_residual (hm A hA)) hB]
  exact (integral_congr_ae (ae_restrict_of_ae (h.centered hm hr hA))).trans (integral_zero _ _)

theorem RelativeTo.integral_mul (h : RelativeTo μ m r p) (hm : m ≤ m₀) (hr : r ≤ m₀)
    (hA : MeasurableSet[m] A) {g : Ω → ℝ} (hg : Measurable[r] g)
    (hi : Integrable (residual μ p A * g) μ) :
    (∫ x, residual μ p A x * g x ∂μ) = 0 := by
  change (∫ x, (residual μ p A * g) x ∂μ) = 0
  rw [← integral_condExp hr]
  have he := condExp_mul_of_stronglyMeasurable_right hg.stronglyMeasurable hi
    (integrable_residual (hm A hA))
  have hz : μ[residual μ p A * g | r] =ᵐ[μ] 0 := by
    filter_upwards [he, h.centered hm hr hA] with x hx hy
    rw [hx, Pi.mul_apply, hy, Pi.zero_apply, zero_mul]
  exact (integral_congr_ae hz).trans (integral_zero _ _)

omit [IsProbabilityMeasure μ] in
theorem extend_zero {𝒞 : Set (Set Ω)} (hr : r ≤ m₀) (he : r = generateFrom 𝒞)
    (hc : IsPiSystem 𝒞) {f : Ω → ℝ} (hf : Integrable f μ) (hz : (∫ x, f x ∂μ) = 0)
    (ht : ∀ B ∈ 𝒞, (∫ x in B, f x ∂μ) = 0) :
    ∀ B, MeasurableSet[r] B → (∫ x in B, f x ∂μ) = 0 := by
  refine induction_on_inter (C := fun B _ => (∫ x in B, f x ∂μ) = 0) he hc (by simp) ht ?_ ?_
  · intro B hB ih
    rw [setIntegral_compl (hr _ hB) hf, ih, hz, sub_zero]
  · intro D hd hm ih
    rw [integral_iUnion (fun i => hr _ (hm i)) hd hf.integrableOn]
    exact (tsum_congr ih).trans tsum_zero

theorem relative_of_centered (hm : m ≤ m₀) (hr : r ≤ m₀) (hp : p ≤ r)
    (ht : ∀ A, MeasurableSet[m] A → ∀ B, MeasurableSet[r] B →
      (∫ x in B, residual μ p A x ∂μ) = 0) : RelativeTo μ m r p := by
  intro A hA
  have hi := integrable_bit (μ := μ) (hm A hA)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hr hi (fun _ _ _ => integrable_condExp.integrableOn)
    ?_ ((stronglyMeasurable_condExp.mono hp).aestronglyMeasurable)).symm
  intro B hB _
  have he := ht A hA B hB
  rw [residual, integral_sub' hi.integrableOn integrable_condExp.integrableOn, sub_eq_zero] at he
  exact he.symm


omit m₀ in
theorem mul_bit (A : Set Ω) (f : Ω → ℝ) : f * bit A = A.indicator f := by
  ext x
  by_cases h : x ∈ A <;> simp [bit, h]

theorem setIntegral_bit_condExp (hp : p ≤ m₀) (hB : MeasurableSet B) :
    (∫ x in B, μ[bit A | p] x ∂μ) = ∫ x, μ[bit A | p] x * μ[bit B | p] x ∂μ := by
  have hi : Integrable (μ[bit A | p] * bit B) μ := by
    rw [mul_bit]
    exact integrable_condExp.indicator hB
  have he := condExp_mul_of_stronglyMeasurable_left
    (m := p) stronglyMeasurable_condExp hi (integrable_bit hB)
  rw [← integral_indicator hB, ← mul_bit, ← integral_condExp hp]
  exact integral_congr_ae he

theorem setIntegral_residual_comm (hp : p ≤ m₀) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫ x in B, residual μ p A x ∂μ) = ∫ x in A, residual μ p B x ∂μ := by
  have he : (∫ x in B, bit A x ∂μ) = ∫ x in A, bit B x ∂μ := by
    rw [← integral_indicator hB, ← integral_indicator hA, ← mul_bit, ← mul_bit, mul_comm]
  rw [residual, residual,
    integral_sub' (integrable_bit hA).integrableOn integrable_condExp.integrableOn,
    integral_sub' (integrable_bit hB).integrableOn integrable_condExp.integrableOn, he,
    setIntegral_bit_condExp hp hA, setIntegral_bit_condExp hp hB]
  simp only [mul_comm]

theorem integral_residual_zero (hp : p ≤ m₀) (hA : MeasurableSet A) :
    (∫ x, residual μ p A x ∂μ) = 0 := by
  simpa using setIntegral_residual_parent (μ := μ) hp hA MeasurableSet.univ

theorem relative_of_generators (hm : m ≤ m₀) (hr : r ≤ m₀) (hp : p ≤ r)
    {𝒞 𝒟 : Set (Set Ω)} (he : m = generateFrom 𝒞) (hc : IsPiSystem 𝒞)
    (hf : r = generateFrom 𝒟) (hd : IsPiSystem 𝒟)
    (ht : ∀ A ∈ 𝒞, ∀ B ∈ 𝒟, (∫ x in B, residual μ p A x ∂μ) = 0) :
    RelativeTo μ m r p := by
  have hp' := hp.trans hr
  refine relative_of_centered hm hr hp fun A hA B hB => ?_
  rw [setIntegral_residual_comm hp' (hm _ hA) (hr _ hB)]
  refine extend_zero hm he hc (integrable_residual (hr _ hB))
    (integral_residual_zero hp' (hr _ hB)) (fun C hC => ?_) _ hA
  have hC' := hm C (he ▸ measurableSet_generateFrom hC)
  rw [setIntegral_residual_comm hp' (hr _ hB) hC']
  exact extend_zero hr hf hd (integrable_residual hC') (integral_residual_zero hp' hC')
    (ht C hC) B hB

end Szemeredi.Seeds
end
end

/-! ## GraphGenerator -/

section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Testing operators on a generating family of sets -/

variable {X : Type*} [m : MeasurableSpace X]

structure Generator (C : Set (Set X)) : Prop where
  generate : m = MeasurableSpace.generateFrom C
  pi : IsPiSystem C
  univ_mem : univ ∈ C

variable {C : Set (Set X)} (h : Generator C) (μ : ProbabilityMeasure X)

include h in
theorem Generator.meas {A : Set X} (ha : A ∈ C) : MeasurableSet A := by
  have hsub : MeasurableSpace.generateFrom C ≤ m := h.generate.ge
  exact hsub _ (MeasurableSpace.measurableSet_generateFrom ha)

theorem all_generator : Generator {A : Set X | MeasurableSet A} :=
  ⟨le_antisymm (by intro A ha; apply MeasurableSpace.measurableSet_generateFrom; exact ha)
    (MeasurableSpace.generateFrom_le fun _ ha => ha),
    fun _ h₁ _ h₂ _ => MeasurableSet.inter h₁ h₂,MeasurableSet.univ⟩

theorem mark_norm {A : Set X} (ha : MeasurableSet A) : ‖mark μ ha‖ ≤ 1 := by
  have h : ⟪mark μ ha,mark μ ha⟫ = (μ : Measure X).real (A ∩ A) :=
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one ha ha
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [h.le.trans measureReal_le_one]

theorem Generator.zero (f : Hilb μ)
    (hz : ∀ A, ∀ ha : A ∈ C, ⟪mark μ (h.meas ha), f⟫ = 0) : f = 0 := by
  have hi := (Lp.memLp f).integrable (by norm_num)
  have h0 (A) (ha : A ∈ C) : ∫ x in A, f x ∂(μ : Measure X) = 0 :=
    (L2.inner_indicatorConstLp_one (h.meas ha) (measure_ne_top _ _) f).symm.trans (hz A ha)
  have ht : (∫ x, f x ∂(μ : Measure X)) = 0 := by simpa using h0 _ h.univ_mem
  have hall := Seeds.extend_zero le_rfl h.generate h.pi hi ht h0
  exact Lp.ext ((hi.ae_eq_zero_of_forall_setIntegral_eq_zero
    fun s hs _ => hall s hs).trans (Lp.coeFn_zero ℝ 2 _).symm)

theorem Generator.induct {P : Hilb μ → Prop}
    (initial : ∀ A, ∀ ha : A ∈ C, P (mark μ (h.meas ha)))
    (add : ∀ f g, P f → P g → P (f+g))
    (scale : ∀ (a : ℝ) f, P f → P (a • f))
    (closed : IsClosed {f | P f}) (x : Hilb μ) : P x := by
  let S : Submodule ℝ (Hilb μ) :=
    { carrier := {f | P f}
      zero_mem' := by simpa using scale 0 _ (initial _ h.univ_mem)
      add_mem' := fun {f g} hf hg => add f g hf hg
      smul_mem' := fun a f hf => scale a f hf }
  have hc : S.topologicalClosure = ⊤ := by
    apply Submodule.topologicalClosure_eq_top_iff.mpr
    apply eq_bot_iff.mpr
    intro v hv
    apply (Submodule.mem_bot ℝ).mpr
    exact h.zero μ v fun A ha => (Submodule.mem_orthogonal S v).mp hv _ (initial A ha)
  have hx : x ∈ S.topologicalClosure := by rw [hc]; trivial
  exact S.topologicalClosure_minimal le_rfl closed hx

theorem Generator.ext {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {P Q : Hilb μ →L[ℝ] Y} (he : ∀ A, ∀ ha : A ∈ C, P (mark μ (h.meas ha)) =
    Q (mark μ (h.meas ha))) : P = Q := by
  apply ContinuousLinearMap.ext
  exact h.induct μ (P := fun f => P f = Q f) he
    (fun f g hf hg => by rw [map_add,map_add,hf,hg])
    (fun a f hf => by rw [map_smul,map_smul,hf]) (isClosed_eq P.continuous Q.continuous)

end Szemeredi.Graph
end
end

/-! ## GraphWeak -/

section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Weak limits of uniformly bounded vectors -/
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {I : Type*} {L : Filter I} {u : I → E} {v : E}

theorem closed_weak_test {c : ℝ} (hc : 0 < c) (hu : ∀ i, ‖u i‖ ≤ c) (hv : ‖v‖ ≤ c) :
    IsClosed {x | Tendsto (fun i => ⟪x,u i⟫) L (𝓝 ⟪x,v⟫)} := by
  apply isClosed_of_closure_subset
  intro x hx
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx (ε/3/c) (by positivity)
  have h (z : E) (hz : ‖z‖ ≤ c) : dist ⟪x,z⟫ ⟪y,z⟫ < ε/3 := by
    rw [Real.dist_eq,← inner_sub_left]
    rw [dist_eq_norm] at hxy
    exact (abs_real_inner_le_norm _ _).trans_lt ((mul_le_mul_of_nonneg_left hz
      (norm_nonneg _)).trans_lt ((lt_div_iff₀ hc).mp hxy))
  filter_upwards [Metric.tendsto_nhds.mp hy (ε/3) (by positivity)] with i hi
  have h1 := dist_triangle ⟪x,u i⟫ ⟪y,u i⟫ ⟪x,v⟫
  have h2 := dist_triangle ⟪y,u i⟫ ⟪y,v⟫ ⟪x,v⟫
  rw [dist_comm ⟪y,v⟫ ⟪x,v⟫] at h2
  linarith [h _ (hu i),h _ hv]

variable {X : Type*} [MeasurableSpace X] {C : Set (Set X)}
    {μ : ProbabilityMeasure X}

theorem Generator.weak (h : Generator C) {f : I → Hilb μ} {g : Hilb μ}
    {c : ℝ} (hc : 0 < c) (hf : ∀ i, ‖f i‖ ≤ c) (hg : ‖g‖ ≤ c)
    (hm : ∀ A, ∀ ha : A ∈ C, Tendsto (fun i => ⟪mark μ (h.meas ha),f i⟫) L
      (𝓝 ⟪mark μ (h.meas ha),g⟫)) (x : Hilb μ) :
    Tendsto (fun i => ⟪x,f i⟫) L (𝓝 ⟪x,g⟫) := by
  refine h.induct μ (P := fun x => Tendsto (fun i => ⟪x,f i⟫) L (𝓝 ⟪x,g⟫))
    hm ?_ ?_ (closed_weak_test hc hf hg) x
  · intro v w hv hw
    simp only [inner_add_left]
    exact hv.add hw
  · intro a v hv
    simp only [real_inner_smul_left]
    exact tendsto_const_nhds.mul hv

end Szemeredi.Graph
end
end

/-! ## GraphMotion -/

section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward


/-! # Graph of a family of face maps

The entire input has fixed law. For each output face we assume only
uniform inner approximation for its tests. The set of times where a law
is transported in the limit is closed under composition in the stated order.
-/
attribute [local instance] Ultrafilter.semigroup

variable {M X : Type*} [Semigroup M] [MeasurableSpace X]

structure Motion (M X : Type*) [Semigroup M] [MeasurableSpace X] where
  act : M → X → X
  comp : ∀ s t x, act (s*t) x = act s (act t x)
  meas : ∀ s, Measurable (act s)
  family : Set (Set X)
  gen : Generator family
  stable : ∀ s, ∀ A ∈ family, act s ⁻¹' A ∈ family

namespace Motion
variable (D : Motion M X) {ν ρ τ : ProbabilityMeasure X}

def graph (ν : ProbabilityMeasure X) (s : M) : ProbabilityMeasure (X × X) :=
  ν.map (fun x => (x,D.act s x))

theorem mp (ν : ProbabilityMeasure X) (s : M) :
    MeasurePreserving (fun x => (x,D.act s x)) (ν : Measure X) (D.graph ν s : Measure (X × X)) :=
  ⟨measurable_id.prodMk (D.meas _),rfl⟩

theorem input (ν : ProbabilityMeasure X) (s : M) :
    MeasurePreserving Prod.fst (D.graph ν s : Measure (X × X)) (ν : Measure X) := by
  refine ⟨measurable_fst,?_⟩
  rw [← (D.mp ν s).map_eq,Measure.map_map measurable_fst (D.mp ν s).measurable]
  exact Measure.map_id

def Sends (ν ρ : ProbabilityMeasure X) (p : Ultrafilter M) : Prop :=
  ∀ A ∈ D.family, Tendsto (fun s => (ν : Measure X).real (D.act s ⁻¹' A)) (p : Filter M)
    (𝓝 ((ρ : Measure X).real A))

theorem sends_closed (ν ρ : ProbabilityMeasure X) :
    IsClosed {p | D.Sends ν ρ p} := by
  have he : {p | D.Sends ν ρ p} = ⋂ A ∈ D.family,
      Stationary.atLimit (fun s => (ν : Measure X).real (D.act s ⁻¹' A))
        ((ρ : Measure X).real A) := by
    ext p
    simp only [Sends,Stationary.atLimit,mem_iInter,Set.mem_ofPred_eq]
  rw [he]
  exact isClosed_biInter fun _ _ => Stationary.atLimit_closed _ _

variable {D} {p q : Ultrafilter M}

/-- Iterating two scalar ultralimits in multiplication order. -/
theorem iterated {f g : M → ℝ} {c : ℝ}
    (h : ∀ s, Tendsto (fun t => f (s*t)) (q : Filter M) (𝓝 (g s)))
    (k : Tendsto g (p : Filter M) (𝓝 c)) :
    Tendsto f (↑(p*q) : Filter M) (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  rw [Ultrafilter.eventually_mul]
  filter_upwards [Metric.tendsto_nhds.mp k _ (half_pos hε)] with s hs
  filter_upwards [Metric.tendsto_nhds.mp (h s) _ (half_pos hε)] with t ht
  exact lt_of_le_of_lt (dist_triangle _ (g s) _) (by linarith)

theorem Sends.mul (hp : D.Sends ρ τ p) (hq : D.Sends ν ρ q) : D.Sends ν τ (p*q) := by
  intro A ha
  apply iterated _ (hp A ha)
  intro s
  have e (t : M) : D.act (s*t) ⁻¹' A = D.act t ⁻¹' (D.act s ⁻¹' A) := by
    ext x
    simp only [mem_preimage,D.comp]
  simp_rw [e]
  exact hq _ (D.stable s A ha)

variable [TopologicalSpace X] [BorelSpace X] [MetrizableSpace X]
    [SecondCountableTopology X]

def Proper (D : Motion M X) (ν : ProbabilityMeasure X) : Prop :=
  ∀ B ∈ D.family, Test (D.graph ν) (Prod.snd ⁻¹' B)

variable [CompactSpace X]

theorem Proper.output (h : D.Proper ν) (hp : D.Sends ν ρ p) :
    MeasurePreserving Prod.snd (limit p (D.graph ν) : Measure (X × X)) (ρ : Measure X) := by
  refine ⟨measurable_snd, ext_of_generate_finite D.family D.gen.generate D.gen.pi ?_ ?_⟩
  · intro A ha
    have hm := D.gen.meas ha
    have he := (h A ha).tendsto (limit_tendsto p (D.graph ν))
    rw [Measure.map_apply measurable_snd hm]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    refine tendsto_nhds_unique he ((hp A ha).congr' (Eventually.of_forall fun i => ?_))
    exact (D.mp ν i).measureReal_preimage (hm.preimage measurable_snd).nullMeasurableSet
  · simp [Measure.map_apply measurable_snd]

def Proper.join (h : D.Proper ν) (hp : D.Sends ν ρ p) : Joining ν ρ where
  law := limit p (D.graph ν)
  input := limit_fixed _ continuous_fst (D.input ν)
  output := h.output hp

theorem Proper.rectangle (h : D.Proper ν) (hp : D.Sends ν ρ p)
    {A B : Set X} (ha : MeasurableSet A) (hb : B ∈ D.family) :
    Tendsto (fun s => (ν : Measure X).real (A ∩ D.act s ⁻¹' B)) (p : Filter M)
      (𝓝 ⟪mark ν ha,(h.join hp).op (mark ρ (D.gen.meas hb))⟫) := by
  rw [Joining.rect]
  have hi := Test.marginal continuous_fst (D.input ν) ha
  have ht := (hi.inter (h B hb)).tendsto (limit_tendsto p (D.graph ν))
  apply ht.congr'
  exact Eventually.of_forall fun i => ((D.mp ν i).measureReal_preimage
    (ha.prod (D.gen.meas hb)).nullMeasurableSet).symm

end Motion
end Szemeredi.Graph
end
end

/-! ## GraphCompose -/

section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Composition of the reference and witness operators -/
attribute [local instance] Ultrafilter.semigroup
variable {M X : Type*} [Semigroup M] [MeasurableSpace X] [TopologicalSpace X]
    [BorelSpace X] [MetrizableSpace X] [SecondCountableTopology X] [CompactSpace X]
namespace Motion
variable {D : Motion M X} {ν ρ τ : ProbabilityMeasure X} {p q : Ultrafilter M}

theorem Proper.weak (h : D.Proper ν) (hp : D.Sends ν ρ p)
    {B : Set X} (hb : B ∈ D.family) (x : Hilb ν) :
    Tendsto (fun s => ⟪x,mark ν ((D.gen.meas hb).preimage (D.meas s))⟫) (p : Filter M)
      (𝓝 ⟪x,(h.join hp).op (mark ρ (D.gen.meas hb))⟫) := by
  refine all_generator.weak (c := 1) zero_lt_one (fun _ => mark_norm _ _)
    (((h.join hp).op_norm _).trans (mark_norm _ _)) ?_ x
  intro A ha
  refine (h.rectangle hp (all_generator.meas ha) hb).congr' ?_
  exact Eventually.of_forall fun i => (L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
    (all_generator.meas ha) ((D.gen.meas hb).preimage (D.meas i))).symm

theorem Proper.composition (hν : D.Proper ν) (hρ : D.Proper ρ)
    (hp : D.Sends ρ τ p) (hq : D.Sends ν ρ q) :
    (hν.join (hp.mul hq)).op = (hν.join hq).op.comp (hρ.join hp).op := by
  apply D.gen.ext
  intro B hb
  apply ext_inner_left ℝ
  intro x
  let V := (hν.join hq).op
  have ht := hρ.weak hp hb (ContinuousLinearMap.adjoint V x)
  have hi := iterated (p := p) (q := q)
    (f := fun t => ⟪x,mark ν ((D.gen.meas hb).preimage (D.meas t))⟫) (g := fun s =>
      ⟪ContinuousLinearMap.adjoint V x,mark ρ ((D.gen.meas hb).preimage (D.meas s))⟫)
    (by
      intro s
      rw [ContinuousLinearMap.adjoint_inner_left]
      refine (hν.weak hq (D.stable s B hb) x).congr' (Eventually.of_forall ?_)
      intro t
      have he : D.act t ⁻¹' (D.act s ⁻¹' B) = D.act (s*t) ⁻¹' B := by
        ext y
        simp only [mem_preimage,D.comp]
      congr 2) ht
  rw [ContinuousLinearMap.adjoint_inner_left] at hi
  exact tendsto_nhds_unique (hν.weak (hp.mul hq) hb x) hi

end Motion
end Szemeredi.Graph
end
end

/-! ## GraphMinimum -/

section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Minimal stationary factors without spectral calculus

Use a minimal closed left ideal of the admissible semigroup itself.
The graph operator reverses multiplication. For x fixed by the selected
idempotent E, the ideal identity gives E(A(Bx)) = x with ‖A(Bx)‖ ≤ ‖x‖.
Strict convexity then gives A(Bx) = x.
-/
attribute [local instance] Ultrafilter.semigroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem equal_of_contract {P : E →L[ℝ] E} (hp : ∀ x, ‖P x‖ ≤ ‖x‖)
    {x z : E} (hx : P x = x) (hz : P z = x) (hl : ‖z‖ ≤ ‖x‖) : z = x := by
  have h := hp (z + x)
  rw [map_add,hx,hz,← two_smul ℝ,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) hl 2
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ‖x‖) h 2
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [parallelogram_law_with_norm ℝ z x,norm_nonneg (z-x)]

variable {M : Type*} [Semigroup M]

theorem select_minimal (S : Set (Ultrafilter M)) (hne : S.Nonempty) (hc : IsClosed S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a*b ∈ S) :
    ∃ e ∈ S, e*e = e ∧ ∀ a ∈ S, ∃ b ∈ S, b*(a*e) = e := by
  let A : Subsemigroup (Ultrafilter M) := ⟨S,fun {x y} hx hy => hm x hx y hy⟩
  let : Nonempty A := hne.to_subtype
  let : CompactSpace A := isCompact_iff_compactSpace.mp hc.isCompact
  have ht (a : A) : Continuous (· * a) :=
    ((Ultrafilter.continuous_mul_left a.val).comp continuous_subtype_val).subtype_mk
      (fun x => A.mul_mem x.property a.property)
  obtain ⟨e,he,h⟩ := Stationary.minimal_left ht
  refine ⟨e.val,e.property,congrArg Subtype.val he,fun a ha => ?_⟩
  obtain ⟨b,hb⟩ := h ⟨a,ha⟩
  exact ⟨b.val,b.property,congrArg Subtype.val hb⟩

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [MetrizableSpace X] [SecondCountableTopology X] [CompactSpace X]
namespace Motion
variable {D : Motion M X} {ν ρ : ProbabilityMeasure X} {p q : Ultrafilter M}

theorem Proper.op_same (h : D.Proper ν) (hp : D.Sends ν ρ p)
    (hq : D.Sends ν ρ q) (he : p = q) :
    (h.join hp).op = (h.join hq).op := by subst q; rfl

theorem Proper.invariant (h : D.Proper ν) (k : D.Proper ρ)
    (hp : D.Sends ρ ρ p) (hq : D.Sends ν ρ p) (he : p*p = p) :
    (h.join hq).op = (h.join hq).op.comp (k.join hp).op :=
  (h.op_same (hp.mul hq) hq he).symm.trans (h.composition k hp hq)

theorem Proper.idem (k : D.Proper ρ) (hp : D.Sends ρ ρ p) (he : p*p = p) (x : Hilb ρ) :
    (k.join hp).op ((k.join hp).op x) = (k.join hp).op x :=
  DFunLike.congr_fun (k.invariant k hp hp he).symm x

theorem Proper.projection (k : D.Proper ρ) (hp : D.Sends ρ ρ p) (he : p*p = p) :
    (k.join hp).op = Q (k.join hp).factor_le :=
  (k.join hp).op_eq_Q (k.idem hp he)

theorem Proper.minimum (k : D.Proper ρ) (S : Set (Ultrafilter M))
    (hne : S.Nonempty) (hc : IsClosed S) (hm : ∀ a ∈ S, ∀ b ∈ S, a*b ∈ S)
    (hs : ∀ a ∈ S, D.Sends ρ ρ a) :
    ∃ e, ∃ he : e ∈ S, e*e = e ∧ ∀ x : Hilb ρ,
      (k.join (hs e he)).op x = x ↔ ∀ a, ∀ ha : a ∈ S, a*a = a →
        (k.join (hs a ha)).op x = x := by
  obtain ⟨e,he,hee,h⟩ := select_minimal S hne hc hm
  refine ⟨e,he,hee,fun x => ⟨?_,fun hx => hx e he hee⟩⟩
  intro hx a ha haa
  obtain ⟨b,hb,hbe⟩ := h a ha
  let E := k.join (hs e he)
  let A := k.join (hs a ha)
  let B := k.join (hs b hb)
  have hcomp : E.op (A.op (B.op x)) = x := by
    have hcalc := k.op_same ((hs b hb).mul ((hs a ha).mul (hs e he))) (hs e he) hbe
    rw [k.composition k (hs b hb) ((hs a ha).mul (hs e he)),
      k.composition k (hs a ha) (hs e he)] at hcalc
    exact (DFunLike.congr_fun hcalc x).trans hx
  have heq := equal_of_contract E.op_norm hx hcomp ((A.op_norm _).trans (B.op_norm x))
  exact (congrArg A.op heq.symm).trans ((k.idem (hs a ha) haa _).trans heq)

end Motion
end Szemeredi.Graph
end
end

/-! ## GraphConjugate -/

section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Equivariance of graph operators -/

variable {X : Type*} [MeasurableSpace X] {μ : ProbabilityMeasure X}
    {f : X → X}

def pull (h : MeasurePreserving f (μ : Measure X) (μ : Measure X)) :
    Hilb μ →L[ℝ] Hilb μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ h (p := 2) (E := ℝ)).toContinuousLinearMap

theorem pull_mark (h : MeasurePreserving f (μ : Measure X) (μ : Measure X)) {A : Set X}
    (ha : MeasurableSet A) :
    pull h (mark μ ha) = mark μ (ha.preimage h.measurable) := by
  have h₁ : (pull h (mark μ ha) : X → ℝ) =ᵐ[(μ : Measure X)] (mark μ ha) ∘ f :=
    Lp.coeFn_compMeasurePreserving (mark μ ha) h
  have h₂ : (mark μ ha : X → ℝ) =ᵐ[(μ : Measure X)] A.indicator (fun _ => 1) :=
    indicatorConstLp_coeFn
  have h₃ : (mark μ (ha.preimage h.measurable) : X → ℝ) =ᵐ[(μ : Measure X)]
      (f ⁻¹' A).indicator (fun _ => 1) := indicatorConstLp_coeFn
  apply Lp.ext
  refine h₁.trans ((h.quasiMeasurePreserving.ae_eq_comp h₂).trans ?_)
  refine EventuallyEq.trans ?_ h₃.symm
  exact Eventually.of_forall fun x => by by_cases hx : f x ∈ A <;> simp [Set.indicator,hx]

attribute [local instance] Ultrafilter.semigroup
variable {M : Type*} [Semigroup M] {χ : M →ₙ* M} {p : Ultrafilter M}

theorem map_idem (he : p*p = p) (χ : M →ₙ* M) :
    (p.map χ)*(p.map χ) = p.map χ := by
  have h : (p*p).map χ = p.map χ * p.map χ := by
    apply Ultrafilter.coe_inj.mp
    apply Filter.ext'
    intro P
    change (∀ᶠ s in ↑(p*p), P (χ s)) ↔ _
    rw [Ultrafilter.eventually_mul]
    simp only [map_mul]
    rw [Ultrafilter.eventually_mul]
    simp only [Ultrafilter.coe_map,eventually_map]
  rw [← h,he]

namespace Motion
variable {D : Motion M X}

theorem Sends.external {ν : ProbabilityMeasure X} (hp : D.Sends ν μ p)
    (hn : MeasurePreserving f (ν : Measure X) (ν : Measure X))
    (hm : MeasurePreserving f (μ : Measure X) (μ : Measure X))
    (hf : ∀ B ∈ D.family, f ⁻¹' B ∈ D.family)
    (hc : ∀ s x, f (D.act s x) = D.act (χ s) (f x)) :
    D.Sends ν μ (p.map χ) := by
  intro B hb
  rw [Ultrafilter.coe_map,tendsto_map'_iff,Function.comp_def,
    ← hm.measureReal_preimage (D.gen.meas hb).nullMeasurableSet]
  refine (hp _ (hf B hb)).congr' (Eventually.of_forall fun s => ?_)
  have h := hn.measureReal_preimage
    ((D.gen.meas hb).preimage (D.meas (χ s))).nullMeasurableSet
  dsimp only
  rw [← h]
  congr 1
  ext z
  simp only [mem_preimage,hc]

variable [TopologicalSpace X] [BorelSpace X] [MetrizableSpace X]
    [SecondCountableTopology X] [CompactSpace X]

theorem Proper.intertwine (h : D.Proper μ) (hp : D.Sends μ μ p)
    (hp' : D.Sends μ μ (p.map χ)) (hm : MeasurePreserving f (μ : Measure X) (μ : Measure X))
    (hf : ∀ B ∈ D.family, f ⁻¹' B ∈ D.family)
    (hc : ∀ s x, f (D.act s x) = D.act (χ s) (f x)) :
    (pull hm).comp (h.join hp').op = (h.join hp).op.comp (pull hm) := by
  apply D.gen.ext
  intro B hb
  simp only [ContinuousLinearMap.comp_apply,pull_mark]
  apply ext_inner_left ℝ
  intro x
  rw [← ContinuousLinearMap.adjoint_inner_left]
  have t := h.weak hp' hb (ContinuousLinearMap.adjoint (pull hm) x)
  rw [Ultrafilter.coe_map,tendsto_map'_iff,Function.comp_def] at t
  apply tendsto_nhds_unique t
  refine (h.weak hp (hf B hb) x).congr' (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [ContinuousLinearMap.adjoint_inner_left,pull_mark]
  have e : D.act s ⁻¹' (f ⁻¹' B) = f ⁻¹' (D.act (χ s) ⁻¹' B) := by
    ext z
    simp only [mem_preimage,hc]
  congr 2

end Motion
end Szemeredi.Graph
end
end

/-! ## GraphFaces -/

section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # A product of face spaces acted on by individual face maps -/
variable {J Y : Type*} [MeasurableSpace Y]
abbrev Cell (J Y : Type*) := J → Y

def box (A : J → Set Y) : Set (Cell J Y) := {z | ∀ j, z j ∈ A j}

def boxes (J Y : Type*) [MeasurableSpace Y] : Set (Set (Cell J Y)) :=
  {B | ∃ A : J → Set Y, (∀ j, MeasurableSet (A j)) ∧ box A = B}

theorem boxes_pi : IsPiSystem (boxes J Y) := by
  rintro _ ⟨A,ha,rfl⟩ _ ⟨B,hb,rfl⟩ _
  refine ⟨fun j => A j ∩ B j,fun j => (ha j).inter (hb j),?_⟩
  ext z
  simp [box,forall_and]

theorem cylinder {D : Set Y} (hd : MeasurableSet D) (i : J) :
    (@Function.eval J (fun _ => Y) i ⁻¹' D) ∈ boxes J Y := by
  classical
  refine ⟨fun j => if j = i then D else univ,fun j => by by_cases hj : j = i <;> simp [hj,hd],?_⟩
  ext x
  constructor
  · intro h
    simpa using h i
  · intro h j
    by_cases hj : j = i
    · subst j; simpa using h
    · simp [hj]

theorem boxes_gen [Countable J] : Generator (boxes J Y) := by
  refine ⟨le_antisymm ?_ ?_,boxes_pi,⟨fun _ => univ,fun _ => .univ,by ext; simp [box]⟩⟩
  · rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨i,A,ha,rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom (cylinder ha i)
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨A,ha,rfl⟩
    rw [box,ofPred_forall]
    exact MeasurableSet.iInter fun j => (ha j).preimage (measurable_pi_apply _)

structure FaceAction (M J Y : Type*) [Semigroup M] [MeasurableSpace Y] where
  act : M → J → Y → Y
  comp : ∀ s t j y, act (s*t) j y = act s j (act t j y)
  marg : J → ProbabilityMeasure Y
  mp : ∀ s j, MeasurePreserving (act s j) (marg j : Measure Y) (marg j : Measure Y)

variable {M : Type*} [Semigroup M]
namespace FaceAction
variable (D : FaceAction M J Y)

def consistent (ν : ProbabilityMeasure (Cell J Y)) : Prop :=
  ∀ j, MeasurePreserving (fun z => z j) (ν : Measure (Cell J Y)) (D.marg j : Measure Y)

variable [Fintype J]

def motion : Motion M (Cell J Y) where
  act s z j := D.act s j (z j)
  comp s t z := funext fun j => D.comp s t j _
  meas s := measurable_pi_iff.mpr fun j =>
    (D.mp s j).measurable.comp (measurable_pi_apply j)
  family := boxes J Y
  gen := boxes_gen
  stable s := by
    rintro _ ⟨A,ha,rfl⟩
    exact ⟨fun j => D.act s j ⁻¹' A j,fun j => (ha j).preimage (D.mp s j).measurable,rfl⟩

theorem graph_mp {ν : ProbabilityMeasure (Cell J Y)} (h : D.consistent ν) (j : J) (s : M) :
    MeasurePreserving (fun z => z.2 j)
      (D.motion.graph ν s : Measure (Cell J Y × Cell J Y)) (D.marg j : Measure Y) := by
  have hm : Measurable (fun z : Cell J Y × Cell J Y => z.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  refine ⟨hm,?_⟩
  rw [← (D.motion.mp ν s).map_eq,Measure.map_map hm (D.motion.mp ν s).measurable]
  exact ((D.mp s j).comp (h j)).map_eq

theorem proper [TopologicalSpace Y] [BorelSpace Y] [MetrizableSpace Y]
    [SecondCountableTopology Y] {ν : ProbabilityMeasure (Cell J Y)} (h : D.consistent ν) :
    D.motion.Proper ν := by
  rintro _ ⟨A,ha,rfl⟩
  let f (j : J) (z : Cell J Y × Cell J Y) := z.2 j
  have e : Prod.snd ⁻¹' box A = ⋂ j ∈ (Finset.univ : Finset J), f j ⁻¹' A j := by
    ext z
    simp [box,f]
  rw [e]
  exact Test.biInter _ fun j _ => Test.marginal ((continuous_apply j).comp continuous_snd)
    (D.graph_mp h j) (ha j)

end FaceAction
end Szemeredi.Graph
end
end

/-! ## GraphRows -/

section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Admissibility for an actual family of physical rows

We use discrepancy probabilities of measurable events. This is the
square of the L² discrepancy for indicators. Compatibility of duplicated
subfaces will follow from the limiting joint law of their coordinates.
-/
attribute [local instance] Ultrafilter.semigroup

variable {M G X J Y R : Type*} [Semigroup M] [Semigroup G]
    [MeasurableSpace X] [MeasurableSpace Y]

structure Presentation (M G X J Y R : Type*) [Semigroup M] [Semigroup G]
    [MeasurableSpace X] [MeasurableSpace Y] where
  maps : FaceAction M J Y
  time : M →ₙ* G
  face : R → J
  row : R → Y → X
  meas : ∀ r, Measurable (row r)
  move : R → G → X → X
  comp : ∀ i g h x, move i (g*h) x = move i g (move i h x)
  measurable : ∀ i g, Measurable (move i g)
  ref : ProbabilityMeasure (Cell J Y)
  wit : ProbabilityMeasure (Cell J Y)
  href : maps.consistent ref
  hwit : maps.consistent wit

namespace Presentation
variable (P : Presentation M G X J Y R)

abbrev Events (X : Type*) [MeasurableSpace X] := {A : Set X // MeasurableSet A}

def bad (i : R) (A : Set X) (s : M) : Set Y :=
  {y | ¬ (P.row i (P.maps.act s (P.face i) y) ∈ A ↔ P.move i (P.time s) (P.row i y) ∈ A)}

def cost (i : R) (A : Set X) (s : M) : ℝ :=
  (P.maps.marg (P.face i) : Measure Y).real (P.bad i A s)

theorem bad_meas (i : R) {A : Set X} (ha : MeasurableSet A) (s : M) :
    MeasurableSet (P.bad i A s) := by
  have h := ha.preimage ((P.meas i).comp (P.maps.mp s (P.face i)).measurable)
  have k := ha.preimage ((P.measurable i (P.time s)).comp (P.meas i))
  have he : P.bad i A s =
      ((P.row i ∘ P.maps.act s (P.face i)) ⁻¹' A \
         (P.move i (P.time s) ∘ P.row i) ⁻¹' A) ∪
      ((P.move i (P.time s) ∘ P.row i) ⁻¹' A \
         (P.row i ∘ P.maps.act s (P.face i)) ⁻¹' A) := by
    ext y
    simp only [bad,mem_ofPred_eq,mem_union,Set.mem_sdiff,mem_preimage,Function.comp_apply]
    tauto
  rw [he]
  exact (h.diff k).union (k.diff h)

theorem triangle (i : R) {A : Set X} (ha : MeasurableSet A) (s t : M) :
    P.cost i A (s*t) ≤ P.cost i A s + P.cost i (P.move i (P.time s) ⁻¹' A) t := by
  have hs : P.bad i A (s*t) ⊆ P.maps.act t (P.face i) ⁻¹' P.bad i A s ∪
      P.bad i (P.move i (P.time s) ⁻¹' A) t := by
    intro y hy
    simp only [bad,mem_ofPred_eq,mem_union,mem_preimage,map_mul,P.comp,P.maps.comp] at hy ⊢
    tauto
  unfold cost
  refine ((measureReal_mono hs).trans (measureReal_union_le _ _)).trans ?_
  rw [(P.maps.mp t _).measureReal_preimage (P.bad_meas i ha s).nullMeasurableSet]

def law : Bool → ProbabilityMeasure (Cell J Y)
  | false => P.ref
  | true => P.wit

variable [Fintype J]

def tests : Stationary.Tests M G (R × Events X)
    {B : Set (Cell J Y) // B ∈ P.maps.motion.family} Bool where
  time := P.time
  error i := P.cost i.1 i.2.val
  nonneg _ _ := measureReal_nonneg
  triangle i s :=
    ⟨⟨i.1, P.move i.1 (P.time s) ⁻¹' i.2.val,
      i.2.property.preimage (P.measurable _ _)⟩,P.triangle i.1 i.2.property s⟩
  evaluate l B s := (P.law l : Measure (Cell J Y)).real (P.maps.motion.act s ⁻¹' B.val)
  reference := false
  target B := (P.ref : Measure (Cell J Y)).real B.val
  compose B s := by
    refine ⟨⟨P.maps.motion.act s ⁻¹' B.val,P.maps.motion.stable s _ B.property⟩,?_,rfl⟩
    intro l t
    have h : P.maps.motion.act (s*t) ⁻¹' B.val =
        P.maps.motion.act t ⁻¹' (P.maps.motion.act s ⁻¹' B.val) := by
      ext z
      simp only [mem_preimage,P.maps.motion.comp]
    rw [h]

def admissible (p : Ultrafilter G) := P.tests.admissible p

variable {P} {p : Ultrafilter G} {q : Ultrafilter M}

theorem admissible_iff : q ∈ P.admissible p ↔ q.map P.time = p ∧
    (∀ i, ∀ A : Set X, MeasurableSet A →
      Tendsto (P.cost i A) (q : Filter M) (𝓝 0)) ∧
    P.maps.motion.Sends P.ref P.ref q ∧ P.maps.motion.Sends P.wit P.ref q := by
  simp only [admissible,Stationary.Tests.admissible,Set.mem_inter_iff,
    mem_ofPred_eq,mem_iInter,Stationary.atLimit]
  constructor
  · rintro ⟨⟨ht,he⟩,hl⟩
    exact ⟨ht,fun i A ha => he ⟨i,A,ha⟩,fun B hb => hl false ⟨B,hb⟩,fun B hb => hl true ⟨B,hb⟩⟩
  · rintro ⟨ht,he,hr,hw⟩
    refine ⟨⟨ht,fun i => he i.1 i.2.val i.2.property⟩,?_⟩
    intro l B
    cases l
    · exact hr _ B.property
    · exact hw _ B.property

end Presentation
end Szemeredi.Graph
end
end

/-! ## GraphPhysical -/

section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Physical laws from admissibility -/
attribute [local instance] Ultrafilter.semigroup
variable {M G X J Y R : Type*} [Semigroup M] [Semigroup G] [MeasurableSpace X]
    [MeasurableSpace Y]

namespace Presentation
variable (P : Presentation M G X J Y R)

def read (i : R) (z : Cell J Y) := P.row i (z (P.face i))

def event (A : R → Set X) : Set (Cell J Y) := {z | ∀ i, P.read i z ∈ A i}

def actual (A : R → Set X) (g : G) : Set X := {x | ∀ i, P.move i g x ∈ A i}

variable [Fintype R] [Fintype J]

theorem event_box {A : R → Set X} (ha : ∀ i, MeasurableSet (A i)) :
    P.event A ∈ P.maps.motion.family := by
  refine ⟨fun j => {y | ∀ i, P.face i = j → P.row i y ∈ A i},?_,?_⟩
  · intro j
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      (ha i).preimage (P.meas i)
  · ext z
    exact ⟨fun hz i => hz _ i rfl,fun hz j i e => e ▸ hz i⟩

def mistakes (A : R → Set X) (s : M) :=
  ⋃ i, (fun z : Cell J Y => z (P.face i)) ⁻¹' P.bad i (A i) s

omit [Fintype J] in
theorem mistakes_bound {A : R → Set X} (ha : ∀ i, MeasurableSet (A i)) (s : M) :
    (P.wit : Measure (Cell J Y)).real (P.mistakes A s) ≤ ∑ i, P.cost i (A i) s := by
  apply (measureReal_iUnion_fintype_le _).trans
  apply Finset.sum_le_sum
  intro i _
  exact ((P.hwit (P.face i)).measureReal_preimage (P.bad_meas i (ha i) s).nullMeasurableSet).le

def realized (A : R → Set X) (g : G) : Set (Cell J Y) :=
  {z | ∀ i, P.move i g (P.read i z) ∈ A i}

theorem compare {A : R → Set X} (ha : ∀ i, MeasurableSet (A i)) (s : M) :
    |(P.wit : Measure (Cell J Y)).real (P.realized A (P.time s)) -
      (P.wit : Measure (Cell J Y)).real (P.maps.motion.act s ⁻¹' P.event A)| ≤
      ∑ i, P.cost i (A i) s := by
  let U := P.realized A (P.time s)
  let V := P.maps.motion.act s ⁻¹' P.event A
  let W := P.mistakes A s
  have he (z) (hz : z ∉ W) : z ∈ V ↔ z ∈ U := by
    apply forall_congr'
    intro i
    exact not_not.mp (fun hn => hz (mem_iUnion.mpr ⟨i,hn⟩))
  have h₁ : U ⊆ V ∪ W := by
    intro z hz
    by_cases hw : z ∈ W
    · exact Or.inr hw
    · exact Or.inl ((he z hw).mpr hz)
  have h₂ : V ⊆ U ∪ W := by
    intro z hz
    by_cases hw : z ∈ W
    · exact Or.inr hw
    · exact Or.inl ((he z hw).mp hz)
  have upper := (measureReal_mono (μ := (P.wit : Measure (Cell J Y))) h₁).trans
    (measureReal_union_le _ _)
  have lower := (measureReal_mono (μ := (P.wit : Measure (Cell J Y))) h₂).trans
    (measureReal_union_le _ _)
  apply abs_le.mpr
  have hw := P.mistakes_bound ha s
  dsimp [U,V,W] at upper lower
  constructor <;> linarith

variable {P} {p : Ultrafilter G} {q : Ultrafilter M}

theorem physical {μ : Measure X} {x : Cell J Y → X}
    (hx : MeasurePreserving x (P.wit : Measure (Cell J Y)) μ)
    (hd : ∀ᵐ z ∂(P.wit : Measure (Cell J Y)), ∀ i, P.read i z = x z)
    (hq : q ∈ P.admissible p) {A : R → Set X} (ha : ∀ i, MeasurableSet (A i)) :
    Tendsto (fun g => μ.real (P.actual A g)) (p : Filter G)
      (𝓝 ((P.ref : Measure (Cell J Y)).real (P.event A))) := by
  obtain ⟨ht,he,_,hw⟩ := admissible_iff.mp hq
  have heq (g : G) : μ.real (P.actual A g) =
      (P.wit : Measure (Cell J Y)).real (P.realized A g) := by
    have hm : MeasurableSet (P.actual A g) := by
      rw [actual,ofPred_forall]
      exact MeasurableSet.iInter fun i => (ha i).preimage (P.measurable i g)
    rw [← hx.measureReal_preimage hm.nullMeasurableSet]
    apply measureReal_congr
    filter_upwards [hd] with z hz
    apply propext
    change (∀ i, P.move i g (x z) ∈ A i) ↔ ∀ i, P.move i g (P.read i z) ∈ A i
    simp only [hz]
  have htend : Tendsto (fun s => ∑ i, P.cost i (A i) s) (q : Filter M) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => he i _ (ha i))
  rw [← ht,Ultrafilter.coe_map,tendsto_map'_iff,Function.comp_def]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [htend.eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.mp (hw _ (P.event_box ha)) _ (half_pos hε)] with s hs hv
  rw [heq]
  refine lt_of_le_of_lt (dist_triangle _ _ _) (lt_of_lt_of_le
    (add_lt_add (lt_of_le_of_lt ?_ hs) hv) (add_halves ε).le)
  rw [Real.dist_eq]
  exact P.compare ha s

variable [TopologicalSpace Y] [BorelSpace Y] [MetrizableSpace Y] [SecondCountableTopology Y]
  [CompactSpace Y]

def kernel (P : Presentation M G X J Y R) {p : Ultrafilter G} {q : Ultrafilter M}
    (hq : q ∈ P.admissible p) :=
  (P.maps.proper P.href).join (admissible_iff.mp hq).2.2.1

omit [Fintype R] in
theorem choose_minimum (hp : p*p = p) (hn : (P.admissible p).Nonempty) :
    ∃ q, ∃ hq : q ∈ P.admissible p, q*q = q ∧ ∀ x : Hilb P.ref,
      (P.kernel hq).op x = x ↔ ∀ a, ∀ ha : a ∈ P.admissible p, a*a = a →
        (P.kernel ha).op x = x :=
  (P.maps.proper P.href).minimum (P.admissible p) hn (P.tests.closed p)
    (fun _ ha _ hb => P.tests.mul hp ha hb) (fun _ h => (admissible_iff.mp h).2.2.1)

end Presentation
end Szemeredi.Graph
end
end

/-! ## GraphExterior -/

section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Exterior symmetries preserve the smallest stationary factor -/
attribute [local instance] Ultrafilter.semigroup
namespace Presentation

variable {M G X J Y R : Type*} [Semigroup M] [Semigroup G]
    [MeasurableSpace X] [MeasurableSpace Y] (P : Presentation M G X J Y R)

structure Exterior where
  perm : M →ₙ* M
  time : ∀ s, P.time (perm s) = P.time s
  faceMap : J → Y → Y
  preserve : ∀ j, MeasurePreserving (faceMap j) (P.maps.marg j : Measure Y)
    (P.maps.marg j : Measure Y)
  reference : MeasurePreserving (fun z j => faceMap j (z j)) (P.ref : Measure (Cell J Y))
    (P.ref : Measure (Cell J Y))
  witness : MeasurePreserving (fun z j => faceMap j (z j)) (P.wit : Measure (Cell J Y))
    (P.wit : Measure (Cell J Y))
  intertwine : ∀ s j y, faceMap j (P.maps.act s j y) = P.maps.act (perm s) j (faceMap j y)
  physical : X → X
  meas : Measurable physical
  equiv : ∀ i, ∀ᵐ y ∂(P.maps.marg (P.face i) : Measure Y),
    P.row i (faceMap (P.face i) y) = physical (P.row i y)
  commute : ∀ i g x, P.move i g (physical x) = physical (P.move i g x)

namespace Exterior
variable {P} (E : Exterior P)

def transform (z : Cell J Y) (j : J) := E.faceMap j (z j)

theorem discrepancy (s : M) (i : R) {A : Set X} (ha : MeasurableSet A) :
    P.cost i A (E.perm s) = P.cost i (E.physical ⁻¹' A) s := by
  unfold cost
  rw [← (E.preserve _).measureReal_preimage (P.bad_meas i ha (E.perm s)).nullMeasurableSet]
  apply measureReal_congr
  filter_upwards [E.equiv i,(P.maps.mp s _).quasiMeasurePreserving.ae (E.equiv i)] with y h k
  change P.row i (E.faceMap (P.face i) (P.maps.act s (P.face i) y)) =
    E.physical (P.row i (P.maps.act s (P.face i) y)) at k
  simp only [mem_preimage,bad,mem_ofPred_eq,← E.intertwine,E.time,h,k,E.commute]

variable [Fintype J] {p : Ultrafilter G} {q : Ultrafilter M}

theorem stable : ∀ B ∈ P.maps.motion.family, E.transform ⁻¹' B ∈ P.maps.motion.family := by
  rintro _ ⟨A,ha,rfl⟩
  exact ⟨fun j => E.faceMap j ⁻¹' A j,fun j => (ha j).preimage (E.preserve j).measurable,rfl⟩

theorem compat (s : M) (z : Cell J Y) :
    E.transform (P.maps.motion.act s z) = P.maps.motion.act (E.perm s) (E.transform z) :=
  funext fun j => E.intertwine s j _

theorem admissible (hq : q ∈ P.admissible p) : q.map E.perm ∈ P.admissible p := by
  obtain ⟨ht,he,hr,hw⟩ := admissible_iff.mp hq
  refine admissible_iff.mpr ⟨?_,?_,hr.external E.reference E.reference E.stable E.compat,
    hw.external E.witness E.reference E.stable E.compat⟩
  · rw [← ht]
    apply Ultrafilter.coe_inj.mp
    rw [Ultrafilter.coe_map,Ultrafilter.coe_map,Ultrafilter.coe_map,Filter.map_map]
    exact congrArg (fun f => Filter.map f (q : Filter M)) (funext E.time)
  · intro i A ha
    rw [Ultrafilter.coe_map,tendsto_map'_iff,Function.comp_def]
    simp_rw [E.discrepancy _ i ha]
    exact he i _ (ha.preimage E.meas)

variable [TopologicalSpace Y] [BorelSpace Y] [MetrizableSpace Y] [SecondCountableTopology Y]
  [CompactSpace Y]

theorem preserves (hq : q ∈ P.admissible p)
    (hmin : ∀ x : Hilb P.ref, (P.kernel hq).op x = x ↔
      ∀ a, ∀ ha : a ∈ P.admissible p, a*a = a → (P.kernel ha).op x = x)
    (x : Hilb P.ref) (hx : (P.kernel hq).op x = x) :
    (P.kernel hq).op (pull E.reference x) = pull E.reference x := by
  apply (hmin _).mpr
  intro a ha he
  have hi := (P.maps.proper P.href).intertwine (admissible_iff.mp ha).2.2.1
    (admissible_iff.mp (E.admissible ha)).2.2.1 E.reference E.stable E.compat
  have eq : pull E.reference ((P.kernel (E.admissible ha)).op x) =
      (P.kernel ha).op (pull E.reference x) := DFunLike.congr_fun hi x
  rw [← eq,(hmin x).mp hx _ (E.admissible ha) (map_idem he E.perm)]

end Exterior
end Presentation

theorem Joining.fixed_mark {X : Type*} [MeasurableSpace X] {μ : ProbabilityMeasure X}
    (D : Joining μ μ) {A : Set X} (ha : MeasurableSet A) :
    D.op (mark μ ha) = mark μ ha ↔ MeasurableSet[D.factor] A := by
  rw [Joining.fixed_ae]
  have h : (mark μ ha : X → ℝ) =ᵐ[(μ : Measure X)] A.indicator (fun _ => 1) :=
    indicatorConstLp_coeFn
  have hl := D.input.quasiMeasurePreserving.ae_eq_comp h
  have hr := D.output.quasiMeasurePreserving.ae_eq_comp h
  constructor
  · intro he
    refine ⟨ha,?_⟩
    filter_upwards [hl.symm.trans (he.trans hr)] with z hz
    by_cases h₁ : z.1 ∈ A <;> by_cases h₂ : z.2 ∈ A <;>
      simp [Set.indicator,h₁,h₂] at hz ⊢
  · intro he
    refine hl.trans (EventuallyEq.trans ?_ hr.symm)
    filter_upwards [(show D.agreed A from he).2] with z hz
    by_cases h₁ : z.1 ∈ A <;> simp [Set.indicator,h₁,← hz]

namespace Presentation
variable {M G X J Y R : Type*} [Semigroup M] [Semigroup G]
    [MeasurableSpace X] [MeasurableSpace Y] [Fintype J]
    [TopologicalSpace Y] [BorelSpace Y] [MetrizableSpace Y] [SecondCountableTopology Y]
    [CompactSpace Y] {P : Presentation M G X J Y R}
    {p : Ultrafilter G} {q : Ultrafilter M}

theorem Exterior.invariant (E : Exterior P) (hq : q ∈ P.admissible p)
    (hmin : ∀ x : Hilb P.ref, (P.kernel hq).op x = x ↔
      ∀ a, ∀ ha : a ∈ P.admissible p, a*a = a → (P.kernel ha).op x = x) :
    Measurable[(P.kernel hq).factor, (P.kernel hq).factor] E.transform := by
  intro A ha
  have hb := (P.kernel hq).factor_le A ha
  have hs := E.preserves hq hmin _ (((P.kernel hq).fixed_mark hb).mpr ha)
  rw [pull_mark, (P.kernel hq).fixed_mark] at hs
  exact hs

end Presentation
end Szemeredi.Graph
end
end

/-! ## GraphLabel -/

section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

open MeasurableSpace
/-! # A countable set of tests for an arbitrary stationary factor -/

variable {X : Type*} {d : MeasurableSpace X} [m : MeasurableSpace X] {μ : Measure X}

theorem Q_eq_self (hd : d ≤ m) (x : H μ) (hx : AEStronglyMeasurable[d] x μ) :
    Q hd x = x := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  have hm : AEStronglyMeasurable[d] (Q hd x - x : H μ) μ :=
    ((Q_base hd x).sub hx).congr (Lp.coeFn_sub _ _).symm
  rw [← real_inner_self_eq_norm_sq,inner_sub_left]
  exact sub_eq_zero.mpr (inner_condExpL2_eq_inner_fun (𝕜 := ℝ) hd x _ hm)

variable [CountablyGenerated X]

def testing (X : Type*) [MeasurableSpace X] [CountablyGenerated X] (s : Finset ℕ) :=
  ⋂ i ∈ s, natGeneratingSequence X i

theorem testing_gen (X : Type*) [m : MeasurableSpace X] [CountablyGenerated X] :
    Generator (range (testing X)) := by
  refine ⟨le_antisymm ?_ ?_,?_,⟨∅,by simp [testing]⟩⟩
  · conv_lhs => rw [← generateFrom_natGeneratingSequence X]
    apply generateFrom_le
    rintro _ ⟨i,rfl⟩
    exact measurableSet_generateFrom ⟨{i},by simp [testing]⟩
  · apply generateFrom_le
    rintro _ ⟨s,rfl⟩
    exact MeasurableSet.biInter (Finset.countable_toSet s)
      fun i _ => measurableSet_natGeneratingSequence i
  · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
    refine ⟨s ∪ t,?_⟩
    ext x
    simp [testing,or_imp,forall_and]

namespace Joining
variable {ρ : ProbabilityMeasure X} (D : Joining ρ ρ)

abbrev Labels := Finset ℕ → ℝ

def label (x : X) : Labels := fun s =>
  D.op (mark ρ ((testing_gen X).meas (mem_range_self s))) x

theorem label_meas (hi : ∀ x, D.op (D.op x) = D.op x) :
    Measurable[D.factor] D.label := by
  have h (s : Finset ℕ) : Measurable[D.factor] (fun x => D.label x s) :=
    (D.fixed_meas _).mp (hi _)
  let : MeasurableSpace X := D.factor
  exact Measurable.of_eval h

theorem label_complete (hd : d ≤ m) (hl : Measurable[d] D.label) :
    (Q hd).comp D.op = D.op := by
  apply (testing_gen X).ext
  rintro _ ⟨s,rfl⟩
  have h : Measurable[d] (fun x => D.label x s) := (measurable_pi_apply s).comp hl
  apply Q_eq_self hd
  exact h.stronglyMeasurable.aestronglyMeasurable

theorem label_projection
    (hd : d ≤ D.factor) (hl : Measurable[d] D.label) :
    D.op = Q (hd.trans D.factor_le) := by
  have hs := D.label_complete (hd.trans D.factor_le) hl
  apply ContinuousLinearMap.ext
  intro x
  have hq : Q (hd.trans D.factor_le) (D.op x) = D.op x := DFunLike.congr_fun hs x
  apply ext_inner_right ℝ
  intro y
  rw [← hq]
  have ht : ⟪Q (hd.trans D.factor_le) (D.op x),y⟫ =
      ⟪D.op x,Q (hd.trans D.factor_le) y⟫ := inner_condExpL2_left_eq_right (𝕜 := ℝ) (hd.trans D.factor_le)
  have hv : ⟪Q (hd.trans D.factor_le) x,y⟫ =
      ⟪x,Q (hd.trans D.factor_le) y⟫ := inner_condExpL2_left_eq_right (𝕜 := ℝ) (hd.trans D.factor_le)
  rw [ht,hv]
  exact D.pair_fixed _ _ ((D.fixed_aestrong _).mpr ((Q_base (hd.trans D.factor_le) y).mono hd))

end Joining
end Szemeredi.Graph
end
end

/-! ## GraphRestrict -/

section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # Functoriality of replicated graph laws -/

variable {M X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [TopologicalSpace X] [BorelSpace X] [MetrizableSpace X] [SecondCountableTopology X]
  [CompactSpace X] [TopologicalSpace Y] [BorelSpace Y] [MetrizableSpace Y]
  [SecondCountableTopology Y] [CompactSpace Y]

omit [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem limit_map {μ : M → ProbabilityMeasure X} {ν : M → ProbabilityMeasure Y}
    {f : X → Y} (p : Ultrafilter M) (hf : Continuous f)
    (hm : ∀ s, MeasurePreserving f (μ s : Measure X) (ν s : Measure Y)) :
    MeasurePreserving f (limit p μ : Measure X) (limit p ν : Measure Y) := by
  have ht := (ProbabilityMeasure.continuous_map hf).continuousAt.tendsto.comp (limit_tendsto p μ)
  have he : (limit p μ).map f = limit p ν := tendsto_nhds_unique ht (by
    change Tendsto (fun i => (μ i).map f) _ _
    rw [show (fun i => (μ i).map f) = ν from funext fun i =>
      ProbabilityMeasure.toMeasure_injective (hm i).map_eq]
    exact limit_tendsto p ν)
  exact ⟨hf.measurable,congrArg ProbabilityMeasure.toMeasure he⟩

variable [Semigroup M]

theorem Motion.project {D : Motion M X} {E : Motion M Y}
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} {f : X → Y}
    (p : Ultrafilter M) (hf : Continuous f)
    (hm : MeasurePreserving f (μ : Measure X) (ν : Measure Y))
    (hc : ∀ s x, f (D.act s x) = E.act s (f x)) :
    MeasurePreserving (Prod.map f f) (limit p (D.graph μ) : Measure (X × X))
      (limit p (E.graph ν) : Measure (Y × Y)) := by
  have ht := hf.prodMap hf
  apply limit_map p ht
  intro s
  refine ⟨ht.measurable,?_⟩
  rw [← (D.mp μ s).map_eq,Measure.map_map ht.measurable (D.mp μ s).measurable,
    ← (E.mp ν s).map_eq,← hm.map_eq,Measure.map_map (E.mp ν s).measurable hm.measurable]
  congr 1
  funext x
  simp only [Function.comp_apply,Prod.map_apply,hc]

variable {J K : Type*} [Fintype J] [Fintype K]

theorem FaceAction.project {D : FaceAction M K Y} {E : FaceAction M J Y}
    {μ : ProbabilityMeasure (Cell K Y)} {ν : ProbabilityMeasure (Cell J Y)}
    (p : Ultrafilter M) (π : J → K)
    (hm : MeasurePreserving (fun z => z ∘ π) (μ : Measure (Cell K Y)) (ν : Measure (Cell J Y)))
    (hc : ∀ s j, D.act s (π j) = E.act s j) :
    MeasurePreserving (fun z => (z.1 ∘ π,z.2 ∘ π))
      (limit p (D.motion.graph μ) : Measure (Cell K Y × Cell K Y))
      (limit p (E.motion.graph ν) : Measure (Cell J Y × Cell J Y)) := by
  refine Motion.project (D := D.motion) (E := E.motion) p
    (continuous_pi fun i => continuous_apply (π i)) hm ?_
  intro s x
  funext j
  exact congrFun (hc s j) _

end Szemeredi.Graph
end
end

/-! ## NullIPWords -/

/-! # Adjacent pairs in reduced words on two generators -/
section
noncomputable section
open FreeGroup
namespace Szemeredi.NullIP

abbrev F := FreeGroup (Fin 2)
abbrev Letter := Fin 2 × Bool

/-- Admissibility of a two-letter junction. -/
def Link (a b : Letter) : Prop := a.1 = b.1 → a.2 = b.2

instance (a b : Letter) : Decidable (Link a b) := by unfold Link; infer_instance

def flip (a : Letter) : Letter := (a.1,!a.2)

theorem link_self (a : Letter) : Link a a := fun _ => rfl

theorem Link.symm {a b : Letter} (h : Link a b) : Link b a :=
  fun he => (h he.symm).symm

theorem link_flip {a b : Letter} : Link a (flip b) ↔ a ≠ b := by
  rcases a with ⟨a,_|_⟩ <;> rcases b with ⟨b,_|_⟩ <;> simp [Link,flip]

theorem link_diff {a b : Letter} (h : a.1 ≠ b.1) : Link a b :=
  fun he => (h he).elim

def letter (a : Letter) : F := FreeGroup.mk [a]

@[simp] theorem toWord_letter (a : Letter) : (letter a).toWord = [a] :=
  FreeGroup.toWord_mk.trans IsReduced.singleton.reduce_eq

@[simp] theorem letter_flip (a : Letter) : letter (flip a) = (letter a)⁻¹ := by
  apply FreeGroup.toWord_injective
  simp [FreeGroup.toWord_inv,FreeGroup.invRev,flip]

structure Ends (x : F) (a b : Letter) : Prop where
  hd : x.toWord.head? = some a
  last : x.toWord.getLast? = some b

variable {x y : F} {a b c d : Letter}

theorem ends_of_ne (h : x ≠ 1) : ∃ a b, Ends x a b := by
  have hne := mt FreeGroup.toWord_eq_nil_iff.mp h
  exact ⟨_,_,List.head?_eq_some_head hne,List.getLast?_eq_some_getLast hne⟩

theorem ends_letter (a : Letter) : Ends (letter a) a a := by
  constructor <;> simp

theorem Ends.unique (h : Ends x a b) (h' : Ends x c d) : a = c ∧ b = d :=
  ⟨Option.some.inj (h.hd.symm.trans h'.hd), Option.some.inj (h.last.symm.trans h'.last)⟩

theorem Ends.inv (h : Ends x a b) : Ends x⁻¹ (flip b) (flip a) := by
  constructor <;> simp [FreeGroup.toWord_inv,FreeGroup.invRev,h.hd,h.last,flip]

theorem Ends.cyclic (h : Ends x a b) : IsCyclicallyReduced x.toWord ↔ Link b a := by
  rw [isCyclicallyReduced_iff]
  simp [isReduced_toWord,h.hd,h.last,Link]

theorem Ends.concat (h : Ends x a b) (h' : Ends y c d) (j : Link b c) :
    (x*y).toWord = x.toWord ++ y.toWord := by
  rw [FreeGroup.toWord_mul]
  apply IsReduced.reduce_eq
  apply List.isChain_append.mpr
  refine ⟨isReduced_toWord,isReduced_toWord,?_⟩
  simpa [h.last,h'.hd,Link] using j

theorem Ends.mul (h : Ends x a b) (h' : Ends y c d) (j : Link b c) :
    Ends (x*y) a d := by
  constructor
  · rw [h.concat h' j]
    exact List.mem_head?_append_of_mem_head? h.hd
  · rw [h.concat h' j]
    exact List.mem_getLast?_append_of_mem_getLast? h'.last

/-- Count occurrences with overlap. In particular a run of length three
has two adjacent pairs, not one. -/
def pairCount (p : Letter × Letter) : List Letter → ℕ
  | [] => 0
  | [_] => 0
  | u :: v :: w => (if (u,v) = p then 1 else 0) + pairCount p (v :: w)

theorem pairCount_append (p : Letter × Letter) {L M : List Letter}
    (hl : L.getLast? = some b) (hr : M.head? = some c) :
    pairCount p (L ++ M) = pairCount p L + (if (b,c) = p then 1 else 0) + pairCount p M := by
  induction L with
  | nil => simp at hl
  | cons u L ih =>
    cases L with
    | nil =>
      cases M with
      | nil => simp at hr
      | cons v M =>
        simp at hl hr
        subst b c
        simp [pairCount]
    | cons v L =>
      rw [List.getLast?_cons_cons] at hl
      simp only [List.cons_append,pairCount,List.cons_append] at *
      rw [ih hl]
      omega

def q (p : Letter × Letter) (x : F) : ZMod 2 := pairCount p x.toWord

def edge (p : Letter × Letter) (a b : Letter) : ZMod 2 :=
  if (a,b) = p then 1 else 0

theorem Ends.q_mul (h : Ends x a b) (h' : Ends y c d) (j : Link b c)
    (p : Letter × Letter) :
    q p (x*y) = q p x + edge p b c + q p y := by
  unfold q edge
  rw [h.concat h' j,pairCount_append p h.last h'.hd]
  split <;> simp

@[simp] theorem q_letter (p : Letter × Letter) (a : Letter) : q p (letter a) = 0 := by
  simp [q,pairCount]

theorem q_odd (p : Letter × Letter) (x : F) : q p x = 1 ↔ Odd (pairCount p x.toWord) := by
  rw [Nat.odd_iff,← ZMod.val_natCast]
  change q p x = 1 ↔ (q p x).val = 1
  constructor
  · intro h
    rw [h,ZMod.val_one]
  · intro h
    rw [← ZMod.natCast_zmod_val (q p x),h,Nat.cast_one]

theorem bit_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have hz := z.val_lt
  rw [← ZMod.natCast_zmod_val z]
  rcases (show z.val = 0 ∨ z.val = 1 by omega) with h|h <;> simp [h]

/-- Test the coordinate from the last letter back to the first, whenever it
is admissible and the word is nonempty. -/
def B : Set F := {x | ∀ a b, Ends x a b → Link b a → q (b,a) x = 1}

theorem mem_iff (x : F) : x ∈ B ↔ x = 1 ∨ ¬ IsCyclicallyReduced x.toWord ∨
    ∃ a b, Ends x a b ∧ IsCyclicallyReduced x.toWord ∧ Odd (pairCount (b,a) x.toWord) := by
  constructor
  · intro h
    by_cases hx : x = 1
    · exact Or.inl hx
    obtain ⟨a,b,hab⟩ := ends_of_ne hx
    by_cases hc : IsCyclicallyReduced x.toWord
    · exact Or.inr (Or.inr ⟨a,b,hab,hc,(q_odd _ _).mp (h a b hab (hab.cyclic.mp hc))⟩)
    · exact Or.inr (Or.inl hc)
  · rintro (rfl|hc|⟨a,b,hab,_,ho⟩) u v huv j
    · have := huv.hd
      simp at this
    · exact (hc (huv.cyclic.mpr j)).elim
    · obtain ⟨rfl,rfl⟩ := hab.unique huv
      exact (q_odd _ _).mpr ho

theorem outside (h : x ∉ B) :
    ∃ a b, Ends x a b ∧ Link b a ∧ q (b,a) x = 0 := by
  by_contra hn
  apply h
  intro u v huv j
  exact (bit_cases _).resolve_left (fun h0 => hn ⟨u,v,huv,j,h0⟩)

end Szemeredi.NullIP
end
end

/-! ## NullIPPatterns -/

/-! # A finite obstruction to common right translation
For each ordered choice of two letters on different generators use two
positive words. Both have the same endpoints, and their self-pair
parities differ. The powers in different words are allowed to vary.
-/
section
noncomputable section
namespace Szemeredi.NullIP

variable {a b c d : Letter} {x y : F} {n m k : ℕ}

theorem Ends.pow (h : Ends x a b) (j : Link b a) (hn : 0 < n) :
    Ends (x^n) a b := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa
    | succ n =>
      rw [pow_succ]
      exact (ih (Nat.succ_pos _)).mul h j

theorem add_self (z : ZMod 2) : z+z = 0 := by
  rcases bit_cases z with rfl|rfl <;> decide

theorem Ends.q_pow (h : Ends x a b) (j : Link b a) (hn : 0 < n)
    {p : Letter × Letter} (hq : q p x = edge p b a) :
    q p (x^n) = edge p b a := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simpa
    | succ n =>
      rw [pow_succ,(h.pow j (Nat.succ_pos _)).q_mul h j,ih (Nat.succ_pos _),add_self,
        zero_add,hq]

theorem square_ends (a : Letter) : Ends (letter a ^ 2) a a := by
  rw [sq]
  exact (ends_letter a).mul (ends_letter a) (link_self a)

theorem q_square (a : Letter) (p : Letter × Letter) : q p (letter a ^ 2) = edge p a a := by
  rw [sq,(ends_letter a).q_mul (ends_letter a) (link_self a)]
  simp

def runs (a d : Letter) (n m : ℕ) := (letter a ^ 2)^n * (letter d ^ 2)^m

def alternating (a d : Letter) (k : ℕ) := (letter a * letter d)^k

theorem ends_runs (j : Link a d) (hn : 0 < n) (hm : 0 < m) :
    Ends (runs a d n m) a d :=
  ((square_ends a).pow (link_self _) hn).mul ((square_ends d).pow (link_self _) hm) j

theorem q_runs (j : Link a d) (hn : 0 < n) (hm : 0 < m) (p : Letter × Letter) :
    q p (runs a d n m) = edge p a a + edge p a d + edge p d d := by
  unfold runs
  rw [((square_ends a).pow (link_self _) hn).q_mul
    ((square_ends d).pow (link_self _) hm) j,
    (square_ends a).q_pow (link_self _) hn (q_square a p),
    (square_ends d).q_pow (link_self _) hm (q_square d p)]

theorem runs_outside (h : a.1 ≠ d.1) (hn : 0 < n) (hm : 0 < m) : runs a d n m ∉ B := by
  have had : a ≠ d := fun he => h (congrArg Prod.fst he)
  intro hi
  have ho := hi a d (ends_runs (link_diff h) hn hm) (link_diff h).symm
  rw [q_runs (link_diff h) hn hm] at ho
  simp [edge,had,had.symm] at ho

theorem ends_alternating (j : Link a d) (hk : 0 < k) :
    Ends (alternating a d k) a d :=
  ((ends_letter a).mul (ends_letter d) j).pow j.symm hk

theorem q_alternating (h : a.1 ≠ d.1) (hk : 0 < k) :
    q (a,a) (alternating a d k) = 0 := by
  have had : a ≠ d := fun he => h (congrArg Prod.fst he)
  have hq : q (a,a) (letter a * letter d) = edge (a,a) d a := by
    rw [(ends_letter a).q_mul (ends_letter d) (link_diff h)]
    simp [edge,had.symm]
  unfold alternating
  rw [((ends_letter a).mul (ends_letter d) (link_diff h)).q_pow (link_diff h).symm hk hq]
  simp [edge,had.symm]

/-- For a nonempty suffix x, a is its last letter. Attaching either word
places a at both ends. Exactly one parity changes. -/
theorem incompatible (hx : Ends x b a) (h : a.1 ≠ d.1) (j : Link d b)
    (hn : 0 < n) (hm : 0 < m) (hk : 0 < k) :
    runs a d n m * x ∈ B → alternating a d k * x ∉ B := by
  intro hr ht
  have he := ends_runs (link_diff h) hn hm
  have he' := ends_alternating (link_diff h) hk
  have hp := hr a a (he.mul hx j) (link_self a)
  have hp' := ht a a (he'.mul hx j) (link_self a)
  rw [he.q_mul hx j,q_runs (link_diff h) hn hm] at hp
  rw [he'.q_mul hx j,q_alternating h hk] at hp'
  have had : a ≠ d := fun h' => h (congrArg Prod.fst h')
  simp [edge,had.symm] at hp hp'
  exact zero_ne_one (hp.symm.trans hp')

theorem partner (a b : Letter) : ∃ d, a.1 ≠ d.1 ∧ Link d b := by
  have h : ∃ i : Fin 2, a.1 ≠ i := by
    by_cases he : a.1 = 0
    · exact ⟨1,by rw [he]; decide⟩
    · exact ⟨0,he⟩
  obtain ⟨i,hi⟩ := h
  exact ⟨(i,b.2),hi,fun _ => rfl⟩

/-- No common translate works. The choice of all exponents may depend on both letters. -/
theorem obstruction (x : F)
    (h : ∀ a d : Letter, ∃ n m k : ℕ, 0 < n ∧ 0 < m ∧ 0 < k ∧
      runs a d n m * x ∈ B ∧ alternating a d k * x ∈ B) : False := by
  by_cases hx : x = 1
  · obtain ⟨n,m,_,hn,hm,_,hr,_⟩ := h (0,true) (1,true)
    rw [hx,mul_one] at hr
    exact runs_outside (a := (0,true)) (d := (1,true)) (by decide) hn hm hr
  obtain ⟨b,a,he⟩ := ends_of_ne hx
  obtain ⟨d,hd,j⟩ := partner a b
  obtain ⟨n,m,k,hn,hm,hk,hr,ht⟩ := h a d
  exact incompatible he hd j hn hm hk hr ht

end Szemeredi.NullIP
end
end

/-! ## NullIPDensity -/

/-! # Zero density by repeated pair recurrence
A positive event admits a positive intersection with a positive power
of any prescribed shift. Each restriction preserves all earlier tests.
Using three such restrictions per pair of letters supplies both words
needed for the obstruction.
-/
section
noncomputable section
open Set MeasureTheory
namespace Szemeredi.NullIP

section Recurrence
variable {S ι : Type*} [Monoid S] {D : Set S}
  {μ : ProbabilityMeasure (hull D)}

/-- Pair recurrence for any prescribed hull shift. -/
theorem power_return (hi : Invariant μ) (g : S) {A : Set (hull D)}
    (ha : MeasurableSet A) (hp : 0 < (μ : Measure (hull D)).real A) :
    ∃ n : ℕ, 0 < n ∧
      0 < (μ : Measure (hull D)).real (A ∩ shift D (g^n) ⁻¹' A) := by
  let p := (μ : Measure (hull D)).real A
  have hp' : 0 < p := hp
  obtain ⟨N,hN⟩ := exists_nat_gt (p / p^2)
  have hn : 0 < N := by exact_mod_cast (show (0 : ℝ) < N from lt_trans (by positivity) hN)
  let E (i : Fin N) := shift D (g^i.val) ⁻¹' A
  have hm (i : Fin N) : MeasurableSet (E i) := ha.preimage (hi _).measurable
  have hd (i : Fin N) : (μ : Measure (hull D)).real (E i) = p :=
    (hi _).measureReal_preimage ha.nullMeasurableSet
  have hbound : p - 0 < (N : ℝ) * (p^2 - 0) := by
    rw [sub_zero,sub_zero]
    exact (div_lt_iff₀ (by positivity)).mp hN
  obtain ⟨i,j,hij,hle⟩ := largeIntersection E hm hd hn hbound
  have hle' : i.val ≤ j.val := (Fin.lt_def.mp hij).le
  let n := j.val-i.val
  let J := A ∩ shift D (g^n) ⁻¹' A
  have he : E i ∩ E j = shift D (g^i.val) ⁻¹' J := by
    ext C
    simp only [E,J,mem_inter_iff,mem_preimage,← shift_mul,← pow_add,n,Nat.sub_add_cancel hle']
  have hj : MeasurableSet J := ha.inter (ha.preimage (hi _).measurable)
  rw [he,(hi _).measureReal_preimage hj.nullMeasurableSet] at hle
  exact ⟨n,Nat.sub_pos_of_lt (Fin.lt_def.mp hij),hle⟩

def realized (u v w : S) (C : hull D) : Prop :=
  ∃ n m k : ℕ, 0 < n ∧ 0 < m ∧ 0 < k ∧ C.val (u^n * v^m) = true ∧ C.val (w^k) = true

theorem realize_finite [Countable S] (hi : Invariant μ)
    (hp : 0 < (μ : Measure (hull D)).real (hit D))
    (u v w : ι → S) (I : Finset ι) :
    ∃ A : Set (hull D), MeasurableSet A ∧ 0 < (μ : Measure (hull D)).real A ∧
      ∀ C ∈ A, C ∈ hit D ∧ ∀ i ∈ I, realized (u i) (v i) (w i) C := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨hit D,(hit_clopen D).isClosed.measurableSet,hp,fun _ hx => ⟨hx,by simp⟩⟩
  | @insert i I _ ih =>
    obtain ⟨A,ha,ha',hs⟩ := ih
    obtain ⟨n,hn,h₁⟩ := power_return hi (u i) ha ha'
    let A₁ := A ∩ shift D ((u i)^n) ⁻¹' A
    have ha₁ : MeasurableSet A₁ := ha.inter (ha.preimage (hi _).measurable)
    obtain ⟨m,hm,h₂⟩ := power_return hi (v i) ha₁ h₁
    let A₂ := A₁ ∩ shift D ((v i)^m) ⁻¹' A₁
    have ha₂ : MeasurableSet A₂ := ha₁.inter (ha₁.preimage (hi _).measurable)
    obtain ⟨k,hk,h₃⟩ := power_return hi (w i) ha₂ h₂
    refine ⟨_,ha₂.inter (ha₂.preimage (hi _).measurable),h₃,?_⟩
    intro C hC
    obtain ⟨he,hI⟩ := hs C hC.1.1.1
    refine ⟨he,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj'
    · refine ⟨n,m,k,hn,hm,hk,?_,?_⟩
      · have h := (hs _ hC.1.2.2).1
        change shift D ((u j)^n) (shift D ((v j)^m) C) ∈ hit D at h
        rw [← shift_mul] at h
        change C.val (1 * ((u j)^n * (v j)^m)) = true at h
        rwa [one_mul] at h
      · have h := (hs _ hC.2.1.1).1
        change C.val (1 * (w j)^k) = true at h
        rwa [one_mul] at h
    · exact hI _ hj'

/-- A necessary condition for positive density, applicable to countable monoids.
The multiplier is common to every member of the finite family. -/
theorem positive_patterns [Countable S] [Fintype ι] (hp : 0 < dmp D) (u v w : ι → S) :
    ∃ t : S, ∀ i, ∃ n m k : ℕ, 0 < n ∧ 0 < m ∧ 0 < k ∧
      (u i)^n * (v i)^m * t ∈ D ∧ (w i)^k * t ∈ D := by
  classical
  obtain ⟨ν,hi,hm,_⟩ := attaining D
  rw [← hm] at hp
  obtain ⟨A,_,hpA,hA⟩ := realize_finite hi hp u v w Finset.univ
  have hn : A.Nonempty := by
    by_contra hh
    rw [Set.not_nonempty_iff_eq_empty.mp hh,measureReal_empty] at hpA
    exact (lt_irrefl _ hpA)
  obtain ⟨C,hC⟩ := hn
  choose n m k hn hm hk hx hy using fun i => (hA C hC).2 i (Finset.mem_univ _)
  let X i := (u i)^(n i) * (v i)^(m i)
  let Y i := (w i)^(k i)
  let W := Finset.univ.image X ∪ Finset.univ.image Y
  have hW : ∀ g ∈ W, C.val g = true := by
    intro g hg
    rcases Finset.mem_union.mp hg with h|h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hx i
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hy i
  obtain ⟨t,ht⟩ := C.property W hW
  exact ⟨t,fun i => ⟨n i,m i,k i,hn i,hm i,hk i,
    ht (X i) (Finset.mem_union_left _ (Finset.mem_image_of_mem X (Finset.mem_univ i))),
    ht (Y i) (Finset.mem_union_right _ (Finset.mem_image_of_mem Y (Finset.mem_univ i)))⟩⟩

end Recurrence

local instance wordCountable : Countable F := inferInstanceAs (Countable (Quot _))

theorem zero : dmp B = 0 := by
  apply le_antisymm _ (dmp_nonneg B)
  by_contra! h
  obtain ⟨t,ht⟩ := positive_patterns (ι := Letter × Letter) h
    (fun p => letter p.1 ^ 2) (fun p => letter p.2 ^ 2)
    (fun p => letter p.1 * letter p.2)
  exact obstruction t fun a d => ht (a,d)

end Szemeredi.NullIP
end
end

/-! ## NullIPRank -/

/-! # The twelve endpoint types imply rank thirteen, in both orders -/
section
noncomputable section
namespace Szemeredi.NullIP

abbrev TypePair := {p : Letter × Letter // Link p.2 p.1}

theorem twelve : Fintype.card TypePair = 12 := by decide

theorem junction {x y : F} {a b : Letter} (hx : Ends x a b) (hy : Ends y a b)
    (hj : Link b a) (hx' : q (b,a) x = 0) (hy' : q (b,a) y = 0) : x*y ∈ B := by
  intro u v huv _
  obtain ⟨rfl,rfl⟩ := huv.unique (hx.mul hy hj)
  rw [hx.q_mul hy hj,hx',hy']
  simp [edge]

theorem colorable :
    ∃ f : F → TypePair, ∀ x y, x ∉ B → y ∉ B → f x = f y → x*y ∈ B := by
  have h (x : F) : ∃ p : TypePair, x ∉ B →
      Ends x p.val.1 p.val.2 ∧ q (p.val.2,p.val.1) x = 0 := by
    by_cases hx : x ∈ B
    · exact ⟨⟨((0,true),(0,true)),link_self _⟩,fun hn => (hn hx).elim⟩
    obtain ⟨a,b,hx',hj,hq⟩ := outside hx
    exact ⟨⟨(a,b),hj⟩,fun _ => ⟨hx',hq⟩⟩
  choose f hf using h
  refine ⟨f,fun x y hx hy he => ?_⟩
  have hy' := hf y hy
  rw [← he] at hy'
  exact junction (hf x hx).1 hy'.1 (f x).property (hf x hx).2 hy'.2

theorem both_orders (l : List F) (hl : l.length = 13) :
    ∃ t : List F, t.Sublist l ∧ t ≠ [] ∧ t.length ≤ 2 ∧ t.prod ∈ B ∧ t.reverse.prod ∈ B := by
  obtain ⟨f,hf⟩ := colorable
  have h (s : List F) (hs : s.Sublist l)
      (hn : ¬ ∃ t : List F, t.Sublist l ∧ t ≠ [] ∧ t.length ≤ 2 ∧
        t.prod ∈ B ∧ t.reverse.prod ∈ B) :
      (s.map f).Nodup := by
    have he (x : F) (hx : x ∈ l) : x ∉ B := by
      intro hb
      exact hn ⟨[x],List.singleton_sublist.mpr hx,by simp,by simp,by simpa,by simpa⟩
    induction s with
    | nil => simp
    | cons x s ih =>
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_,ih ((List.sublist_cons_self _ _).trans hs)⟩
      intro hm
      obtain ⟨y,hy,heq⟩ := List.mem_map.mp hm
      have hx' := he x (hs.subset List.mem_cons_self)
      have hy' := he y (hs.subset (List.mem_cons_of_mem x hy))
      have hxy : [x,y].Sublist (x :: s) :=
        List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hy)
      exact hn ⟨[x,y],hxy.trans hs,by simp,by simp,
        by simpa using hf x y hx' hy' heq.symm,
        by simpa using hf y x hy' hx' heq⟩
  by_contra hn
  have hc := (h l (.refl _) hn).length_le_card
  rw [List.length_map, hl, twelve] at hc
  omega

theorem rank : IPstar 13 B := by
  intro l hl
  obtain ⟨t,hs,hne,_,hp,_⟩ := both_orders l hl
  exact ⟨t.prod,⟨t,hs,hne,rfl⟩,hp⟩

theorem reverse_rank (l : List F) (hl : l.length = 13) :
    ∃ t : List F, t.Sublist l ∧ t ≠ [] ∧ t.reverse.prod ∈ B := by
  obtain ⟨t,hs,hne,_,_,hp⟩ := both_orders l hl
  exact ⟨t,hs,hne,hp⟩

end Szemeredi.NullIP
end
end

/-! ## NullIP -/

/-! # The null set of rank thirteen contains no coset of a nontrivial normal subgroup -/
section
noncomputable section
namespace Szemeredi.NullIP

variable {a b c d : Letter} {x y w : F} {N : Subgroup F}

theorem flip_flip (a : Letter) : flip (flip a) = a := by simp [flip]
theorem flip_ne (a : Letter) : flip a ≠ a := by
  rcases a with ⟨i,_|_⟩ <;> simp [flip]

/-- Among four letters we can avoid any three. -/
theorem avoid (a b c : Letter) : ∃ d, a ≠ d ∧ b ≠ d ∧ c ≠ d := by
  have h : ({a,b,c} : Finset Letter).card < (Finset.univ : Finset Letter).card := by
    have h₁ := Finset.card_insert_le a ({b,c} : Finset Letter)
    have h₂ := Finset.card_insert_le b ({c} : Finset Letter)
    rw [Finset.card_singleton] at h₂
    rw [Finset.card_univ,show Fintype.card Letter = 4 by decide]
    omega
  obtain ⟨d,_,hd⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  exact ⟨d,fun e => hd (Or.inl e.symm),fun e => hd (Or.inr (Or.inl e.symm)),
    fun e => hd (Or.inr (Or.inr e.symm))⟩

theorem connector (c u v : Letter) : ∃ d, Link c d ∧ Link d u ∧ Link v (flip d) := by
  obtain ⟨d,hc,hu,hv⟩ := avoid (flip c) (flip u) v
  exact ⟨d,by simpa [flip_flip] using (link_flip.mpr hc.symm).symm,
    by simpa [flip_flip] using link_flip.mpr hu.symm,link_flip.mpr hv⟩

/-- Conjugation by a reduced two-letter word suffices to prescribe the first
and last letters, even when the original element is not cyclically reduced. -/
theorem prepare [N.Normal] (hN : N ≠ ⊥) (c : Letter) :
    ∃ x ∈ N, Ends x c (flip c) := by
  obtain ⟨z,hz⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN
  obtain ⟨u,v,he⟩ := ends_of_ne (x := z.val) fun h => hz (Subtype.ext h)
  obtain ⟨d,j₁,j₂,j₃⟩ := connector c u v
  have hp := (ends_letter c).mul (ends_letter d) j₁
  exact ⟨_,Subgroup.Normal.conj_mem _ z.property (letter c * letter d),
    (hp.mul he j₂).mul hp.inv j₃⟩

def wrap (a : Letter) (x : F) : F := letter a * x * (letter a)⁻¹

theorem wrap_mem [N.Normal] (hx : x ∈ N) (a : Letter) : wrap a x ∈ N :=
  Subgroup.Normal.conj_mem _ hx (letter a)

theorem wrap_ends (hx : Ends x c (flip c)) (h : a.1 ≠ c.1) :
    Ends (wrap a x) a (flip a) :=
  ((ends_letter a).mul hx (link_diff h)).mul (ends_letter a).inv (link_diff h.symm)

theorem extend_ends (hx : Ends x a (flip a)) :
    Ends (wrap a x) a (flip a) :=
  ((ends_letter a).mul hx (link_self _)).mul (ends_letter a).inv (link_self _)

theorem extend_parity (hx : Ends x a (flip a)) :
    q (a,a) (wrap a x) = 1 + q (a,a) x := by
  unfold wrap
  rw [((ends_letter a).mul hx (link_self _)).q_mul (ends_letter a).inv (link_self _),
    (ends_letter a).q_mul hx (link_self _),← letter_flip]
  simp [edge,flip_ne,-letter_flip]

theorem incompatible_wrapping (hx : Ends x a (flip a)) (hy : Ends y b a)
    (j : Link (flip a) b) : x*y ∈ B → wrap a x * y ∉ B := by
  intro h h'
  have hp := h a a (hx.mul hy j) (link_self _)
  have hp' := h' a a ((extend_ends hx).mul hy j) (link_self _)
  rw [hx.q_mul hy j,add_assoc] at hp
  rw [(extend_ends hx).q_mul hy j,extend_parity hx,add_assoc,add_assoc,hp] at hp'
  exact one_ne_zero (add_right_cancel (hp'.trans (zero_add _).symm))

theorem fresh (w : F) : ∃ a, ∀ u v, Ends w u v → u ≠ a ∧ v ≠ a := by
  by_cases hw : w = 1
  · refine ⟨(0,true),fun u v h => ?_⟩
    have := h.hd
    simp [hw] at this
  obtain ⟨u,v,he⟩ := ends_of_ne hw
  obtain ⟨a,hu,hv,_⟩ := avoid u v v
  refine ⟨a,fun b c h => ?_⟩
  obtain ⟨rfl,rfl⟩ := he.unique h
  exact ⟨hu,hv⟩

theorem suffix (ha : ∀ u v, Ends w u v → u ≠ a ∧ v ≠ a) (hy : Ends y (flip a) a) :
    ∃ b, Ends (w*y) b a ∧ Link (flip a) b := by
  by_cases hw : w = 1
  · rw [hw,one_mul]
    exact ⟨_,hy,link_self _⟩
  obtain ⟨u,v,he⟩ := ends_of_ne hw
  obtain ⟨hu,hv⟩ := ha u v he
  exact ⟨u,he.mul hy (link_flip.mpr hv),(link_flip.mpr hu).symm⟩

/-- Both conjugates lie in the normal subgroup. At least one resulting
word in the chosen coset fails the defining parity test. -/
theorem no_coset (w : F) (N : Subgroup F) [hn : N.Normal] (hN : N ≠ ⊥) :
    ∃ z ∈ N, w*z ∉ B := by
  obtain ⟨a,ha⟩ := fresh w
  obtain ⟨c,hc,_⟩ := partner a a
  obtain ⟨m,hm,he⟩ := prepare hN c
  have hx := wrap_ends he hc
  have hy := wrap_ends (a := flip a) he hc
  rw [flip_flip] at hy
  obtain ⟨b,hb,j⟩ := suffix ha hy
  by_contra! h
  have hr (z : F) (hz : z ∈ N) : z * (w * wrap (flip a) m) ∈ B := by
    have h' := h _ (N.mul_mem (hn.conj_mem' _ hz w) (wrap_mem hm (flip a)))
    simpa only [mul_assoc,mul_inv_cancel_left] using h'
  exact incompatible_wrapping hx hb j (hr _ (wrap_mem hm a))
    (hr _ (wrap_mem (wrap_mem hm a) a))

theorem not_pullback {H : Type*} [Group H] (π : F →* H) (hπ : ¬Function.Injective π)
    (D : Set H) : B ≠ π ⁻¹' D := by
  intro he
  have hm : (1 : F) ∈ B := (mem_iff 1).mpr (Or.inl rfl)
  obtain ⟨z,hz,hbad⟩ := no_coset 1 π.ker (mt π.ker_eq_bot_iff.mp hπ)
  rw [he,Set.mem_preimage] at hm hbad
  rw [map_mul,MonoidHom.mem_ker.mp hz,mul_one] at hbad
  exact hbad hm

attribute [local instance] wordCountable

theorem null_example :
    IPstar 13 B ∧
    (∀ l : List F, l.length = 13 →
      ∃ t : List F, t.Sublist l ∧ t ≠ [] ∧ t.length ≤ 2 ∧ t.prod ∈ B ∧ t.reverse.prod ∈ B) ∧
    dmp B = 0 ∧
    ∀ (w : F) (N : Subgroup F) [N.Normal], N ≠ ⊥ → ∃ z ∈ N, w*z ∉ B :=
  ⟨rank,both_orders,zero,fun w N _ => no_coset w N⟩

end Szemeredi.NullIP
end
end

/-! ## ArrayCube -/

/-! # Integrated cube inequality and collision estimate for local sampling -/

section
noncomputable section

open MeasureTheory Set Filter Finset
open scoped BigOperators

namespace Szemeredi.Seeds

variable {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype X]

def UnitTest (μ : Measure Ω) (f : Ω → ℝ) : Prop :=
  Measurable f ∧ ∀ᵐ x ∂μ, |f x| ≤ 1

namespace UnitTest

variable {f g : Ω → ℝ}

theorem bit_test {A : Set Ω} (hA : MeasurableSet A) : UnitTest μ (bit A) :=
  ⟨measurable_const.indicator hA, Eventually.of_forall (abs_bit_le A)⟩

theorem mul (hf : UnitTest μ f) (hg : UnitTest μ g) :
    UnitTest μ (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  filter_upwards [hf.2, hg.2] with x hx hy
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hx

theorem pow (hf : UnitTest μ f) (n : ℕ) : UnitTest μ (fun x => f x ^ n) := by
  refine ⟨hf.1.pow_const _, ?_⟩
  filter_upwards [hf.2] with x hx
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) hx

omit [Fintype X] in
theorem prod {F : X → Ω → ℝ} (s : Finset X) (h : ∀ i, UnitTest μ (F i)) :
    UnitTest μ (fun x => ∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact ⟨measurable_const, by simp⟩
  | @insert a s ha ih =>
    simp_rw [prod_insert ha]
    exact (h a).mul ih

theorem avg {F : X → Ω → ℝ} [Nonempty X] (h : ∀ i, UnitTest μ (F i)) :
    UnitTest μ (fun x => 𝔼 i, F i x) := by
  constructor
  · simp_rw [expect_eq_sum_div_card]
    exact (Finset.measurable_fun_sum _ fun i _ => (h i).1).div_const _
  · filter_upwards [ae_all_iff.mpr (fun i => (h i).2)] with x hx
    exact (abs_expect_le _ _).trans (expect_le univ_nonempty fun i _ => hx i)

variable [IsProbabilityMeasure μ]

theorem integrable (hf : UnitTest μ f) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf.1.aestronglyMeasurable (by simpa using hf.2)

theorem integral_le (hf : UnitTest μ f) : (∫ x, f x ∂μ) ≤ 1 := by
  have h := integral_mono_ae hf.integrable (integrable_const (1 : ℝ))
    (hf.2.mono fun x hx => le_trans (le_abs_self _) hx)
  simpa using h

theorem integral_avg {F : X → Ω → ℝ} (h : ∀ i, UnitTest μ (F i)) :
    (∫ x, 𝔼 i, F i x ∂μ) = 𝔼 i, ∫ x, F i x ∂μ := by
  simp_rw [expect_eq_sum_div_card]
  rw [integral_div, integral_finsetSum _ (fun i _ => (h i).integrable)]

private theorem square (hf : UnitTest μ f) :
    (∫ x, f x ∂μ)^2 ≤ ∫ x, (f x)^2 ∂μ := by
  let c := ∫ x, f x ∂μ
  have h : (∫ x, 2*c * f x - c^2 ∂μ) ≤ ∫ x, f x ^ 2 ∂μ :=
    integral_mono ((hf.integrable.const_mul (2*c)).sub (integrable_const _))
      (hf.pow 2).integrable fun x => by
        change 2*c * f x - c^2 ≤ f x ^ 2
        nlinarith [sq_nonneg (c - f x)]
  rw [integral_sub (hf.integrable.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul] at h
  unfold c at h
  linarith

theorem integral_pow (hf : UnitTest μ f) (d : ℕ) :
    (∫ x, f x ∂μ) ^ (2^d) ≤ ∫ x, f x ^ (2^d) ∂μ := by
  induction d generalizing f with
  | zero => simp
  | succ d ih =>
    simp_rw [pow_succ', pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) hf.square _).trans (ih (hf.pow 2))

end UnitTest

def selectVertex {d : ℕ} (x y : Fin d → X) (α : Fin d → Bool) (i : Fin d) :=
  if α i then y i else x i

omit [Fintype X] in
theorem selectVertex_injective {d : ℕ} {x y : Fin d → X} (h : ∀ i, x i ≠ y i) :
    Function.Injective (selectVertex x y) := by
  intro a b h₀
  funext i
  have h₁ := congrFun h₀ i
  cases ha : a i <;> cases hb : b i <;>
    simp [selectVertex, ha, hb, h i, (h i).symm] at h₁ ⊢

private theorem avg_cons {Z : Type*} [Fintype Z] {d : ℕ} (f : (Fin (d+1) → Z) → ℝ) :
    (𝔼 x, f x) = 𝔼 r, 𝔼 y, f (Fin.cons r y) := by
  rw [← expect_product', univ_product_univ]
  exact (Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (d+1) => Z)) _ _ (fun _ => rfl)).symm

private theorem prod_cons {d : ℕ} (f : (Fin (d + 1) → Bool) → ℝ) :
    (∏ x, f x) = ∏ y, (f (Fin.cons false y) * f (Fin.cons true y)) := by
  rw [← Fintype.prod_equiv (Fin.consEquiv (fun _ : Fin (d+1) => Bool))
    (fun x => f (Fin.cons x.1 x.2)) f (fun _ => rfl), Fintype.prod_prod_type,
    Fintype.prod_bool, mul_comm, prod_mul_distrib]

omit [Fintype X] in
private theorem vertex_cons {d : ℕ} (x y : Fin d → X) (r s : X) (b : Bool) (α : Fin d → Bool) :
    selectVertex (Fin.cons r x) (Fin.cons s y) (Fin.cons b α) =
      Fin.cons (if b then s else r) (selectVertex x y α) := by
  funext i
  cases i using Fin.cases <;> simp [selectVertex]

theorem cubeMean_eq (d : ℕ) (a : (Fin d → X) → ℝ) :
    cubeMean d a = 𝔼 x, 𝔼 y, ∏ α, a (selectVertex x y α) := by
  induction d with
  | zero => simp [cubeMean]; exact congrArg a (Subsingleton.elim _ _)
  | succ d ih =>
    rw [cubeMean, avg_cons]
    refine expect_congr rfl fun r _ => ?_
    have hh : ∀ x, (𝔼 y, ∏ α, a (selectVertex (Fin.cons r x) y α)) =
        𝔼 s, 𝔼 y, ∏ α, a (selectVertex (Fin.cons r x) (Fin.cons s y) α) := fun _ => avg_cons _
    simp_rw [hh]
    rw [expect_comm univ univ (fun x s => 𝔼 y, ∏ α, a (selectVertex (Fin.cons r x)
      (Fin.cons s y) α))]
    refine expect_congr rfl fun s _ => ?_
    rw [ih]
    refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
    rw [prod_cons]
    simp only [vertex_cons, Bool.false_eq_true, ite_true, ite_false]


variable [IsProbabilityMeasure μ] [Nonempty X]

/-- Finite sampling estimate with the separated moments supplied
by independence of the innovations. -/
theorem integrated_cube_bound {d : ℕ} (a : (Fin d → X) → Ω → ℝ)
    (b : Fin d → (Fin d → X) → Ω → ℝ)
    (ha : ∀ x, UnitTest μ (a x)) (hb : ∀ i x, UnitTest μ (b i x))
    (ho : ∀ i x y, (∀ j, j ≠ i → x j = y j) → b i x = b i y)
    (hz : ∀ x y, (∀ i, x i ≠ y i) →
      (∫ w, ∏ α, a (selectVertex x y α) w ∂μ) = 0)
    {t : ℝ} (ht : ∀ x, (∫ w, a x w * ∏ i, b i x w ∂μ) = t) :
    t^(2^d) ≤ (d : ℝ) / Fintype.card X := by
  let F := fun x w => a x w * ∏ i, b i x w
  let G := fun x y w => ∏ α, a (selectVertex x y α) w
  have hF : ∀ x, UnitTest μ (F x) :=
    fun x => (ha x).mul (UnitTest.prod _ (fun i => hb i x))
  have hG : ∀ x y, UnitTest μ (G x y) :=
    fun x y => UnitTest.prod _ fun _ => ha _
  have h₁ : (∫ w, 𝔼 x, F x w ∂μ) = t := by
    rw [UnitTest.integral_avg hF]
    simp only [F, ht, Fintype.expect_const]
  rw [← h₁]
  refine ((UnitTest.avg hF).integral_pow d).trans ?_
  refine (integral_mono_ae ((UnitTest.avg hF).pow _).integrable
    (UnitTest.avg (fun x => UnitTest.avg (hG x))).integrable ?_).trans ?_
  · filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun x => (hb i x).2))] with w hw
    have h := cube_bound d (fun x => a x w) (fun i x => b i x w) hw
      (fun i x y he => congrFun (ho i x y he) w)
    rw [cubeMean_eq] at h
    exact h
  · rw [UnitTest.integral_avg (fun x => UnitTest.avg (hG x))]
    simp_rw [fun x => UnitTest.integral_avg (hG x)]
    exact collision_bound d _ (fun x y => (hG x y).integral_le) hz

end Szemeredi.Seeds
end
end

/-! ## ArraySites -/

/-!
# Replicated nodes and mixed moments

One node type is needed at a time in local sampling. The permutations
T x move the designated copy to x. A distinct copy of the same type
lies in the outside field. Conditioning on that field gives the kernel
over the strict parents.
-/

section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds

variable {Ω : Type*} {m p r : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
  {T : Ω → Ω} {A B : Set Ω}

theorem mp_integral (h : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : Measurable f) :
    (∫ x, f (T x) ∂μ) = ∫ x, f x ∂μ := by
  rw [← integral_map h.measurable.aemeasurable hf.aestronglyMeasurable, h.map_eq]

theorem mp_setIntegral (h : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : Measurable f)
    (hB : MeasurableSet B) :
    (∫ x in T ⁻¹' B, f (T x) ∂μ) = ∫ x in B, f x ∂μ := by
  rw [← setIntegral_map hB hf.aestronglyMeasurable h.measurable.aemeasurable, h.map_eq]

theorem UnitTest.comp_mp {f : Ω → ℝ} (hf : UnitTest μ f) (h : MeasurePreserving T μ μ) :
    UnitTest μ (fun x => f (T x)) :=
  ⟨hf.1.comp h.measurable, h.quasiMeasurePreserving.ae hf.2⟩

variable [IsProbabilityMeasure μ]

theorem mp_condExp (h : MeasurePreserving T μ μ) (hp : p ≤ m₀)
    {f : Ω → ℝ} (hf : Integrable f μ) (hg : Measurable f) :
    μ[f ∘ T | p.comap T] =ᵐ[μ] μ[f | p] ∘ T := by
  have hle : p.comap T ≤ m₀ := (comap_mono hp).trans h.measurable.comap_le
  have hm : Measurable[p.comap T] (μ[f | p] ∘ T) :=
    stronglyMeasurable_condExp.measurable.comp (comap_measurable T)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle (h.integrable_comp_of_integrable hf)
    (fun _ _ _ => (h.integrable_comp_of_integrable integrable_condExp).integrableOn)
    ?_ hm.aestronglyMeasurable).symm
  intro D hD _
  obtain ⟨C, hC, rfl⟩ := measurableSet_comap.mp hD
  have hh : Measurable μ[f | p] := stronglyMeasurable_condExp.measurable.mono hp le_rfl
  simp only [Function.comp_apply]
  rw [mp_setIntegral h hh (hp _ hC), mp_setIntegral h hg (hp _ hC), setIntegral_condExp hp hf hC]

theorem mp_residual (h : MeasurePreserving T μ μ) (hp : p ≤ m₀) (hA : MeasurableSet A) :
    residual μ (p.comap T) (T ⁻¹' A) =ᵐ[μ] residual μ p A ∘ T := by
  have hb : bit (T ⁻¹' A) = bit A ∘ T := by
    ext x
    by_cases hx : T x ∈ A <;> simp [bit, hx]
  unfold residual
  rw [hb]
  filter_upwards [mp_condExp h hp (integrable_bit hA) (measurable_const.indicator hA)] with x hx
  simp only [Pi.sub_apply, Function.comp_apply] at hx ⊢
  rw [hx]

structure Replicated (μ : Measure Ω) (d : ℕ) where
  T : (Fin d → ℕ) → Ω → Ω
  mp : ∀ x, MeasurePreserving (T x) μ μ
  node : MeasurableSpace Ω
  parent : MeasurableSpace Ω
  node_le : node ≤ m₀
  parent_le : parent ≤ node
  outside : (Fin d → ℕ) → MeasurableSpace Ω
  outside_le : ∀ x, outside x ≤ m₀
  other_le : ∀ x y, y ≠ x → node.comap (T y) ≤ outside x
  relative : ∀ x, @RelativeTo Ω m₀ μ (node.comap (T x)) (outside x) (parent.comap (T x))

namespace Replicated

variable {d : ℕ} (H : Replicated μ d)

omit [IsProbabilityMeasure μ] in
theorem shifted_node (x : Fin d → ℕ) : H.node.comap (H.T x) ≤ m₀ :=
  (comap_mono H.node_le).trans (H.mp x).measurable.comap_le

def innovation (A : Set Ω) (x : Fin d → ℕ) : Ω → ℝ :=
  residual μ (H.parent.comap (H.T x)) (H.T x ⁻¹' A)

omit [IsProbabilityMeasure μ] in
theorem innovation_meas (hA : MeasurableSet[H.node] A) (x : Fin d → ℕ) :
    Measurable[H.node.comap (H.T x)] (H.innovation A x) :=
  measurable_residual (comap_mono H.parent_le) ⟨A, hA, rfl⟩

theorem innovation_test (hA : MeasurableSet[H.node] A) (x : Fin d → ℕ) :
    UnitTest μ (H.innovation A x) :=
  ⟨(H.innovation_meas hA x).mono (H.shifted_node x) le_rfl,
    residual_bounded ((comap_mono H.parent_le).trans (H.shifted_node x))
      ((H.mp x).measurable (H.node_le A hA))⟩

theorem innovation_moment (hA : MeasurableSet[H.node] A)
    {I : Type*} [Fintype I] (i : I) {s : I → Fin d → ℕ} (hs : Function.Injective s) :
    (∫ w, ∏ j, H.innovation A (s j) w ∂μ) = 0 := by
  classical
  let g := fun w => ∏ j ∈ Finset.univ.erase i, H.innovation A (s j) w
  have hg : Measurable[H.outside (s i)] g := by
    have hh : ∀ j ∈ Finset.univ.erase i, Measurable[H.outside (s i)] (H.innovation A (s j)) :=
      fun j hj => (H.innovation_meas hA (s j)).mono
        (H.other_le _ _ (hs.ne (Finset.mem_erase.mp hj).1)) le_rfl
    let _ : MeasurableSpace Ω := H.outside (s i)
    exact Finset.measurable_fun_prod _ hh
  have hu : UnitTest μ g := UnitTest.prod _ fun j => H.innovation_test hA (s j)
  have he : (fun w => ∏ j, H.innovation A (s j) w) =
      fun w => H.innovation A (s i) w * g w := by
    funext w
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  rw [he]
  exact (H.relative (s i)).integral_mul (H.shifted_node _) (H.outside_le _)
    ⟨A, hA, rfl⟩ hg ((H.innovation_test hA _).mul hu).integrable

end Replicated
end Szemeredi.Seeds
end
end

/-! ## ArrayLocal -/

/-!
# Local sampling, conditional independence statement

The joint field missing direction i may include arbitrary auxiliary
observations. It need only be insensitive to moving the i-th index.
The proof bounds the same correlation on grids of every side length.
-/

section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds

variable {Ω J : Type*} [Fintype J]

def rectangles (R : J → MeasurableSpace Ω) : Set (Set Ω) :=
  {D | ∃ B : J → Set Ω, (∀ i, MeasurableSet[R i] (B i)) ∧ D = ⋂ i, B i}

omit [Fintype J] in
theorem rectangles_pi (R : J → MeasurableSpace Ω) : IsPiSystem (rectangles R) := by
  rintro _ ⟨B,hB,rfl⟩ _ ⟨C,hC,rfl⟩ _
  refine ⟨fun i => B i ∩ C i, fun i => (hB i).inter (hC i), ?_⟩
  ext x
  simp only [mem_inter_iff, mem_iInter, forall_and]

theorem rectangles_gen (R : J → MeasurableSpace Ω) :
    (⨆ i, R i) = generateFrom (rectangles R) := by
  classical
  refine le_antisymm (iSup_le fun i B hB => ?_) (generateFrom_le ?_)
  · refine measurableSet_generateFrom ⟨fun j => if i = j then B else univ, ?_, ?_⟩
    · intro j
      by_cases h : i = j
      · subst j; simpa
      · simp [h]
    · ext x
      simp only [mem_iInter]
      exact ⟨fun hx j => by split <;> simp [hx], fun h => by simpa using h i⟩
  · rintro _ ⟨B, hB, rfl⟩
    exact MeasurableSet.iInter fun i => (le_iSup R i) _ (hB i)

theorem prod_bit_eq (B : J → Set Ω) (x : Ω) :
    (∏ i, bit (B i) x) = bit (⋂ i, B i) x := by
  by_cases h : x ∈ ⋂ i, B i
  · rw [bit, Set.indicator_of_mem h]
    exact Finset.prod_eq_one fun i _ => Set.indicator_of_mem (mem_iInter.mp h i) _
  rw [show bit (⋂ i, B i) x = 0 from Set.indicator_of_notMem h _]
  obtain ⟨i, hi⟩ := not_forall.mp (mt mem_iInter.mpr h)
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)

variable [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {d : ℕ} (H : Replicated μ d) (R : Fin d → MeasurableSpace Ω)

/-- The field at a node missing index i does not see the i-th permutation. -/
def OmitsField : Prop :=
  ∀ i (x y : Fin d → ℕ), (∀ j, j ≠ i → x j = y j) → ∀ B, MeasurableSet[R i] B →
    H.T x ⁻¹' B = H.T y ⁻¹' B

theorem local_bound (hR : ∀ i, R i ≤ m₀) (ho : OmitsField H R)
    {A : Set Ω} (hA : MeasurableSet[H.node] A) (B : Fin d → Set Ω)
    (hB : ∀ i, MeasurableSet[R i] (B i)) (n : ℕ) [NeZero n] :
    (∫ x in ⋂ i, B i, residual μ H.parent A x ∂μ) ^ (2^d) ≤ (d : ℝ) / n := by
  let s := fun (x : Fin d → Fin n) (i : Fin d) => (x i).val
  let a := fun x => H.innovation A (s x)
  let b := fun i x => bit (H.T (s x) ⁻¹' B i)
  have ha : ∀ x, UnitTest μ (a x) := fun x => H.innovation_test hA _
  have hb : ∀ i x, UnitTest μ (b i x) := fun i x =>
    UnitTest.bit_test ((H.mp _).measurable (hR i _ (hB i)))
  apply le_trans (b := (d : ℝ) / Fintype.card (Fin n)) _ (by simp)
  refine integrated_cube_bound a b ha hb ?_ ?_ ?_
  · intro i x y h
    exact congrArg bit (ho i (s x) (s y) (fun j hj => congrArg Fin.val (h j hj)) _ (hB i))
  · intro x y hx
    have he : Function.Injective s := fun u v h => funext fun i => Fin.ext (congrFun h i)
    exact H.innovation_moment hA (fun _ => false) (he.comp (selectVertex_injective hx))
  · intro x
    let D := ⋂ i, B i
    have hD : MeasurableSet D := MeasurableSet.iInter fun i => hR i _ (hB i)
    have hf : Measurable (residual μ H.parent A) :=
      measurable_residual (H.parent_le.trans H.node_le) (H.node_le _ hA)
    rw [← mp_setIntegral (H.mp (s x)) hf hD, ← integral_indicator ((H.mp (s x)).measurable hD)]
    apply integral_congr_ae
    filter_upwards [mp_residual (H.mp (s x)) (H.parent_le.trans H.node_le)
      (H.node_le _ hA)] with w hw
    change a x w = residual μ H.parent A (H.T (s x) w) at hw
    rw [hw]
    unfold b
    rw [prod_bit_eq, ← preimage_iInter]
    change (fun w => residual μ H.parent A (H.T (s x) w) * bit (H.T (s x) ⁻¹' D) w) w =
      (H.T (s x) ⁻¹' D).indicator (fun w => residual μ H.parent A (H.T (s x) w)) w
    exact congrFun (mul_bit (H.T (s x) ⁻¹' D) (fun w => residual μ H.parent A (H.T (s x) w))) w


/-- Local sampling for nonempty types. The projection of a distinguished
node onto the lower joint fields is exactly its strict-parent projection. -/
theorem local_sampling (hd : d ≠ 0) (hR : ∀ i, R i ≤ m₀) (ho : OmitsField H R)
    (hp : H.parent ≤ ⨆ i, R i) : RelativeTo μ H.node (⨆ i, R i) H.parent := by
  have hr : (⨆ i, R i) ≤ m₀ := iSup_le hR
  refine relative_of_centered H.node_le hr hp fun A hA => ?_
  have ha := H.node_le _ hA
  have hp' := H.parent_le.trans H.node_le
  refine extend_zero hr (rectangles_gen R) (rectangles_pi R)
    (integrable_residual ha) (integral_residual_zero hp' ha) ?_
  rintro _ ⟨B,hB,rfl⟩
  let t := ∫ x in ⋂ i, B i, residual μ H.parent A x ∂μ
  change t = 0
  by_contra h
  have ht : 0 < t ^ (2^d) := by
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hd
    rw [he, pow_succ', pow_mul]
    exact pow_pos (sq_pos_of_ne_zero h) _
  obtain ⟨n, hn⟩ := exists_nat_gt ((d : ℝ) / t ^ (2^d))
  have hpos : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have ne : NeZero n := ⟨Nat.ne_of_gt (by exact_mod_cast hpos)⟩
  have hu : (d : ℝ) / n < t ^ (2^d) := by
    rw [div_lt_iff₀ hpos, mul_comm]
    exact (div_lt_iff₀ ht).mp hn
  exact hu.not_ge (local_bound H R hR ho hA B hB n)

end Szemeredi.Seeds
end
end

/-! ## ArrayApprox -/

/-! # L¹ approximation on a finite list of events -/

section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open scoped Topology

namespace Szemeredi.Seeds

variable {Ω : Type*} {m p r : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
  {μ : Measure Ω} {𝒞 : Set (Set Ω)} {f g : Ω → ℝ}

theorem setIntegral_dist (hf : Integrable f μ) (hg : Integrable g μ)
    (D : Set Ω) :
    |(∫ x in D, f x ∂μ) - ∫ x in D, g x ∂μ| ≤ ∫ x, |f x - g x| ∂μ := by
  rw [← integral_sub hf.integrableOn hg.integrableOn, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [Real.norm_eq_abs]
  exact setIntegral_le_integral (hf.sub hg).abs (Eventually.of_forall fun x => abs_nonneg _)

variable [IsProbabilityMeasure μ]

/-- The finite subfamily is independent of the set over which the
integral of the approximation error will be tested. -/
theorem finite_approx (hm : m ≤ m₀) (hc : 𝒞.Countable) (he : m = generateFrom 𝒞)
    (hf : Measurable[m] f) (hi : Integrable f μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ⊆ 𝒞, C.Finite ∧ ∃ g : Ω → ℝ, Measurable[generateFrom C] g ∧
      Integrable g μ ∧ (∫ x, |g x - f x| ∂μ) < ε := by
  let K := hc.finiteExhaustion
  have hs : ∀ n, K n ⊆ 𝒞 := fun n => (subset_iUnion K n).trans K.iUnion_eq.subset
  let F : Filtration ℕ m₀ :=
    { seq := fun n => generateFrom (K n)
      mono' := fun _ _ h => generateFrom_mono (K.mono h)
      le' := fun n => (generateFrom_mono (hs n)).trans (he ▸ hm) }
  have hF : (⨆ n, F n) = m := by
    change (⨆ n, generateFrom (K n)) = m
    rw [iSup_generateFrom, K.iUnion_eq, ← he]
  have hs' : StronglyMeasurable[⨆ n, F n] f := hF ▸ hf.stronglyMeasurable
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hi.tendsto_eLpNorm_condExp hs')
  rw [ENNReal.toReal_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨K n, hs n, K.finite n, μ[f | F n], stronglyMeasurable_condExp.measurable,
    integrable_condExp, ?_⟩
  have hI : Integrable (μ[f | F n] - f) μ := integrable_condExp.sub hi
  change (eLpNorm (μ[f | F n] - f) 1 μ).toReal < ε at hn
  rw [eLpNorm_one_eq_lintegral_enorm hI.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_enorm hI.aestronglyMeasurable] at hn
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using hn

end Szemeredi.Seeds
end
end

/-! ## ArrayReservoir -/

/-!
# Moving finite observations into the auxiliary reservoir

The test on the selected node is approximated in L¹ using a finite
family of generators. A permutation fixes this family and places all
outside tests in the parent field.
-/

section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds

variable {Ω : Type*} {𝒞 𝒟 : Set (Set Ω)}

/-- Finite intersections, including the empty one. -/
def finiteMeets (𝒟 : Set (Set Ω)) : Set (Set Ω) :=
  {D | ∃ C ⊆ 𝒟, C.Finite ∧ D = ⋂₀ C}

theorem finiteMeets_pi (𝒟 : Set (Set Ω)) : IsPiSystem (finiteMeets 𝒟) := by
  rintro _ ⟨B,hB,hb,rfl⟩ _ ⟨C,hC,hc,rfl⟩ _
  exact ⟨B ∪ C, union_subset hB hC, hb.union hc, (sInter_union B C).symm⟩

theorem generate_finiteMeets (𝒟 : Set (Set Ω)) :
    generateFrom 𝒟 = generateFrom (finiteMeets 𝒟) := by
  refine le_antisymm (generateFrom_mono ?_) (generateFrom_le ?_)
  · exact fun D h => ⟨{D}, singleton_subset_iff.mpr h, finite_singleton _, by simp⟩
  · rintro _ ⟨B,hB,hb,rfl⟩
    exact MeasurableSet.sInter hb.countable fun D hd => measurableSet_generateFrom (hB hd)

theorem fixed_by_events {T : Ω → Ω}
    (hT : ∀ B ∈ 𝒞, T ⁻¹' B = B) {D : Set Ω} (hD : MeasurableSet[generateFrom 𝒞] D) :
    T ⁻¹' D = D := by
  induction D, hD using generateFrom_induction 𝒞 with
  | hC B hB => exact hT B hB
  | empty => simp
  | compl B _ ih => rw [preimage_compl, ih]
  | iUnion f _ ih => rw [preimage_iUnion]; simp_rw [ih]

theorem fixed_by_events_real {T : Ω → Ω} (hT : ∀ B ∈ 𝒞, T ⁻¹' B = B) {g : Ω → ℝ}
    (hg : Measurable[generateFrom 𝒞] g) (w : Ω) : g (T w) = g w := by
  have h : w ∈ T ⁻¹' (g ⁻¹' {g w}) := by
    rw [fixed_by_events hT (hg (measurableSet_singleton (g w)))]
    exact rfl
  exact h

variable {m p r : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A finite family of node generators can be left fixed while a finite
family of outside generators is moved into the strict parent field. -/
def Movable (μ : Measure Ω) (𝒞 𝒟 : Set (Set Ω)) (p : MeasurableSpace Ω) : Prop :=
  ∀ C ⊆ 𝒞, C.Finite → ∀ D ⊆ 𝒟, D.Finite →
    ∃ T : Ω → Ω, @MeasurePreserving Ω Ω m₀ m₀ T μ μ ∧
      (∀ A ∈ C, T ⁻¹' A = A) ∧ ∀ B ∈ D, MeasurableSet[p] (T ⁻¹' B)

theorem reservoir (hm : m ≤ m₀) (hr : r ≤ m₀) (hp : p ≤ m) (hp' : p ≤ r)
    (hc : 𝒞.Countable) (he : m = generateFrom 𝒞) (hf : r = generateFrom 𝒟)
    (hmove : Movable μ 𝒞 𝒟 p) : RelativeTo μ m r p := by
  refine relative_of_centered hm hr hp' fun A hA => ?_
  let f := residual μ p A
  have hi : Integrable f μ := integrable_residual (hm _ hA)
  have hzero : (∫ x, f x ∂μ) = 0 := integral_residual_zero (hp.trans hm) (hm _ hA)
  refine extend_zero hr (hf.trans (generate_finiteMeets 𝒟)) (finiteMeets_pi _) hi hzero ?_
  rintro _ ⟨D,hD,hfin,rfl⟩
  by_contra hn
  let ε := |∫ x in ⋂₀ D, f x ∂μ| / 2
  have hε : 0 < ε := half_pos (abs_pos.mpr hn)
  obtain ⟨C,hC,hcf,g,hg,hgi,herr⟩ :=
    finite_approx hm hc he (measurable_residual hp hA) hi hε
  obtain ⟨T,hT,hfix,hgo⟩ := hmove C hC hcf D hD hfin
  have hB : MeasurableSet (⋂₀ D) :=
    hr _ (hf ▸ MeasurableSet.sInter hfin.countable fun B hb => measurableSet_generateFrom (hD hb))
  have hg' : Measurable g :=
    hg.mono ((generateFrom_mono hC).trans (he ▸ hm)) le_rfl
  have heq := mp_setIntegral hT hg' hB
  simp_rw [fixed_by_events_real hfix hg] at heq
  have hmoved : MeasurableSet[p] (T ⁻¹' ⋂₀ D) := by
    rw [preimage_sInter]
    exact MeasurableSet.biInter hfin.countable hgo
  have h₁ := (setIntegral_dist hgi hi (⋂₀ D)).trans_lt herr
  have h₂ := (setIntegral_dist hgi hi (T ⁻¹' ⋂₀ D)).trans_lt herr
  have hz : (∫ x in T ⁻¹' ⋂₀ D, f x ∂μ) = 0 :=
    setIntegral_residual_parent (hp.trans hm) (hm _ hA) hmoved
  rw [heq, hz, sub_zero] at h₂
  have hs := abs_sub_le (∫ x in ⋂₀ D, f x ∂μ) (∫ x in ⋂₀ D, g x ∂μ) 0
  rw [sub_zero, sub_zero, abs_sub_comm] at hs
  unfold ε at h₁ h₂
  linarith

end Szemeredi.Seeds
end
end

/-! ## ArrayPerm -/

/-! # Finite permutations and binary exchangeable arrays -/

section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds

def finiteSupport (σ : Equiv.Perm ℕ) : Prop := {n | σ n ≠ n}.Finite

theorem swap_finite (a b : ℕ) : finiteSupport (Equiv.swap a b) := by
  refine (finite_singleton b |>.insert a).subset ?_
  intro x hx
  by_contra h
  exact hx (Equiv.swap_apply_of_ne_of_ne
    (fun he => h (Or.inl he)) (fun he => h (Or.inr he)))

theorem finiteSupport.trans {σ τ : Equiv.Perm ℕ} (hs : finiteSupport σ)
    (ht : finiteSupport τ) : finiteSupport (σ.trans τ) := by
  refine (Set.Finite.union hs ht).subset ?_
  intro x hx
  by_cases h : σ x = x
  · exact Or.inr fun he => hx (by rw [Equiv.trans_apply, h, he])
  · exact Or.inl h

/-- A finite permutation fixes the specified indices K in an infinite
reservoir and places a finite family D inside that reservoir. -/
theorem move_finite {B K D : Set ℕ} (hB : B.Infinite) (hK : K.Finite)
    (hk : K ⊆ B) (hD : D.Finite) :
    ∃ σ : Equiv.Perm ℕ, finiteSupport σ ∧ (∀ k ∈ K, σ k = k) ∧ MapsTo σ D B := by
  induction D, hD using Set.Finite.induction_on with
  | empty =>
    exact ⟨Equiv.refl _, by simp [finiteSupport], fun _ _ => rfl, mapsTo_empty _ _⟩
  | @insert a D _ hD ih =>
    obtain ⟨σ,hs,hfix,hgo⟩ := ih
    by_cases h : σ a ∈ B
    · exact ⟨σ,hs,hfix,fun x hx => (mem_insert_iff.mp hx).elim
        (fun he => he.symm ▸ h) (fun hy => hgo hy)⟩
    obtain ⟨b,hb,hb'⟩ := hB.exists_notMem_finite (hK.union (hD.image σ))
    refine ⟨σ.trans (Equiv.swap (σ a) b), hs.trans (swap_finite _ _), ?_, ?_⟩
    · intro x hx
      rw [Equiv.trans_apply, hfix x hx, Equiv.swap_apply_of_ne_of_ne
        (ne_of_mem_of_not_mem (hk hx) h) (ne_of_mem_of_not_mem (Or.inl hx : x ∈ K ∪ σ '' D) hb')]
    · intro x hx
      rw [Equiv.trans_apply]
      rcases mem_insert_iff.mp hx with rfl | hd
      · rw [Equiv.swap_apply_left]; exact hb
      rw [Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem (hgo hd) h)
        (ne_of_mem_of_not_mem (Or.inr (mem_image_of_mem σ hd) : σ x ∈ K ∪ σ '' D) hb')]
      exact hgo hd

namespace Array

abbrev Cell (d : ℕ) := Fin d → ℕ
abbrev Addr (d : ℕ) := Cell d × ℕ
abbrev Bits (d : ℕ) (Ω : Type*) := Addr d → Set Ω

variable {Ω : Type*} {d : ℕ}

def rename (σ : Fin d → Equiv.Perm ℕ) (a : Addr d) : Addr d :=
  (fun i => σ i (a.1 i), a.2)

/-- All observations are on one probability space. A permutation in
each part acts on every bit. A partial-face observation may be copied
to every full cell extending that face. -/
def Exchangeable [MeasurableSpace Ω] (μ : Measure Ω) (A : Bits d Ω) : Prop :=
  ∀ σ : Fin d → Equiv.Perm ℕ, (∀ i, finiteSupport (σ i)) →
    ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧ ∀ a, T ⁻¹' A a = A (rename σ a)

def allowed (B : Set ℕ) (x : Cell d) : Set (Addr d) :=
  {a | ∀ i, a.1 i ∈ insert (x i) B}

def missesIndex (x : Cell d) : Set (Addr d) := {a | ∃ i, a.1 i ≠ x i}

abbrev field (A : Bits d Ω) (S : Set (Addr d)) : MeasurableSpace Ω :=
  generateFrom (A '' S)

abbrev node (A : Bits d Ω) (B : Set ℕ) (x : Cell d) :=
  field A (allowed B x)

abbrev parent (A : Bits d Ω) (B : Set ℕ) (x : Cell d) :=
  field A (allowed B x ∩ missesIndex x)

abbrev outside (A : Bits d Ω) (x : Cell d) := field A (missesIndex x)

theorem field_mono (A : Bits d Ω) {S U : Set (Addr d)} (hs : S ⊆ U) :
    field A S ≤ field A U :=
  generateFrom_mono (image_mono hs)

theorem field_le [m₀ : MeasurableSpace Ω] {A : Bits d Ω} (hA : ∀ a, MeasurableSet (A a))
    (S : Set (Addr d)) : field A S ≤ m₀ := by
  apply generateFrom_le
  rintro _ ⟨a,_,rfl⟩
  exact hA a

theorem bit_meas (A : Bits d Ω) {S : Set (Addr d)} {a : Addr d} (ha : a ∈ S) :
    MeasurableSet[field A S] (A a) :=
  measurableSet_generateFrom (mem_image_of_mem _ ha)

theorem node_le_outside (A : Bits d Ω) {B : Set ℕ} {x y : Cell d}
    (hx : ∀ i, x i ∉ B) (hy : y ≠ x) : node A B y ≤ outside A x := by
  apply field_mono
  intro a ha
  obtain ⟨i,hi⟩ := not_forall.mp (mt funext hy)
  refine ⟨i, ?_⟩
  rcases mem_insert_iff.mp (ha i) with h | h
  · exact h.symm ▸ hi
  · exact ne_of_mem_of_not_mem h (hx i)

end Array
end Szemeredi.Seeds
end
end

/-! ## ArrayGrid -/

/-!
# Subgrid fields of separately exchangeable binary arrays

The field formed by allowing one distinguished index in each part and
a countable auxiliary reservoir is relatively independent of every
noncontaining field over its strict parents.
-/

section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds.Array

variable {d : ℕ} {B : Set ℕ} {x : Cell d} {Ω : Type*} {A : Bits d Ω}

private theorem move_addresses (hB : B.Infinite)
    {c D : Set (Addr d)} (hC : c ⊆ allowed B x) (hc : c.Finite)
    (hD : D ⊆ missesIndex x) (hd : D.Finite) :
    ∃ σ : Fin d → Equiv.Perm ℕ, (∀ i, finiteSupport (σ i)) ∧
      (∀ a ∈ c, rename σ a = a) ∧ MapsTo (rename σ) D (allowed B x ∩ missesIndex x) := by
  let K := fun i => insert (x i) ((fun a : Addr d => a.1 i) '' c)
  have hk : ∀ i, K i ⊆ insert (x i) B := by
    intro i t ht
    rcases mem_insert_iff.mp ht with h | ⟨a,ha,rfl⟩
    · exact Or.inl h
    · exact hC ha i
  choose σ hσ hf hg using fun i =>
    move_finite (hB.mono (subset_insert (x i) B)) ((hc.image _).insert _) (hk i)
      (hd.image (fun a : Addr d => a.1 i))
  refine ⟨σ,hσ,?_,?_⟩
  · intro a ha
    refine Prod.ext (funext fun i => ?_) rfl
    exact hf i _ (Or.inr (mem_image_of_mem _ ha))
  · intro a ha
    refine ⟨fun i => hg i (mem_image_of_mem _ ha), ?_⟩
    obtain ⟨i,hi⟩ := hD ha
    exact ⟨i, fun hh => hi ((σ i).injective (hh.trans (hf i (x i) (Or.inl rfl)).symm))⟩

variable [m₀ : MeasurableSpace Ω] {μ : Measure Ω}

theorem grid_movable (hB : B.Infinite) (he : Exchangeable μ A) (x : Cell d) :
    Movable μ (A '' allowed B x) (A '' missesIndex x) (parent A B x) := by
  intro C hC hc D hD hd
  obtain ⟨c,hc',hcf,rfl⟩ := (exists_subset_image_finite_and (f := A)
    (s := allowed B x) (p := fun t => t = C)).mp ⟨C,hC,hc,rfl⟩
  obtain ⟨u,hu,huf,rfl⟩ := (exists_subset_image_finite_and (f := A)
    (s := missesIndex x) (p := fun t => t = D)).mp ⟨D,hD,hd,rfl⟩
  obtain ⟨σ,hs,hf,hg⟩ := move_addresses hB hc' hcf hu huf
  obtain ⟨T,hT,ht⟩ := he σ hs
  refine ⟨T,hT,?_,?_⟩
  · rintro _ ⟨a,ha,rfl⟩
    rw [ht, hf a ha]
  · rintro _ ⟨a,ha,rfl⟩
    rw [ht]
    exact bit_meas A (hg ha)

theorem subgrid_fields [IsProbabilityMeasure μ] (hB : B.Infinite)
    (hA : ∀ a, MeasurableSet (A a)) (he : Exchangeable μ A) (x : Cell d) :
    RelativeTo μ (node A B x) (outside A x) (parent A B x) :=
  reservoir (field_le hA _) (field_le hA _) (field_mono A inter_subset_left)
    (field_mono A inter_subset_right) ((to_countable (allowed B x)).image A)
    rfl rfl (grid_movable hB he x)

omit m₀ in
theorem comap_field {T : Ω → Ω} {S U : Set (Addr d)} {σ : Fin d → Equiv.Perm ℕ}
    (hT : ∀ a, T ⁻¹' A a = A (rename σ a)) (h : rename σ '' S = U) :
    (field A S).comap T = field A U := by
  rw [field, comap_generateFrom, field, ← h]
  apply congrArg generateFrom
  ext D
  constructor
  · rintro ⟨_, ⟨a,ha,rfl⟩, rfl⟩
    exact ⟨rename σ a, mem_image_of_mem _ ha, (hT a).symm⟩
  · rintro ⟨_, ⟨a,ha,rfl⟩, rfl⟩
    exact ⟨A a, mem_image_of_mem _ ha, hT a⟩

omit m₀ in
theorem swap_allowed {y : Cell d} (hx : ∀ i, x i ∉ B) (hy : ∀ i, y i ∉ B) :
    rename (fun i => Equiv.swap (x i) (y i)) '' allowed B x = allowed B y := by
  have ha : ∀ u v : Cell d, (∀ i, u i ∉ B) → (∀ i, v i ∉ B) →
      MapsTo (rename (fun i => Equiv.swap (u i) (v i))) (allowed B u) (allowed B v) := by
    intro u v hu hv a h i
    change Equiv.swap (u i) (v i) (a.1 i) ∈ insert (v i) B
    rcases mem_insert_iff.mp (h i) with h' | h'
    · rw [h', Equiv.swap_apply_left]; exact mem_insert _ _
    · rw [Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem h' (hu i))
        (ne_of_mem_of_not_mem h' (hv i))]
      exact Or.inr h'
  refine subset_antisymm (ha _ _ hx hy).image_subset ?_
  intro a h
  refine ⟨_, ha _ _ hy hx h, Prod.ext (funext fun i => ?_) rfl⟩
  change Equiv.swap (x i) (y i) (Equiv.swap (y i) (x i) (a.1 i)) = a.1 i
  rw [Equiv.swap_comm (y i), Equiv.swap_apply_self]

omit m₀ in
theorem swap_parent {y : Cell d} (hx : ∀ i, x i ∉ B) (hy : ∀ i, y i ∉ B) :
    rename (fun i => Equiv.swap (x i) (y i)) '' (allowed B x ∩ missesIndex x) =
      allowed B y ∩ missesIndex y := by
  let σ := fun i => Equiv.swap (x i) (y i)
  have hm : ∀ a, rename σ a ∈ missesIndex y ↔ a ∈ missesIndex x := by
    intro a
    apply exists_congr
    intro i
    change σ i (a.1 i) ≠ y i ↔ a.1 i ≠ x i
    rw [← show σ i (x i) = y i from Equiv.swap_apply_left _ _, (σ i).injective.ne_iff]
  rw [← swap_allowed hx hy]
  ext a
  constructor
  · rintro ⟨b,⟨hb,h⟩,rfl⟩
    exact ⟨mem_image_of_mem _ hb, (hm b).mpr h⟩
  · rintro ⟨⟨b,hb,rfl⟩,h⟩
    exact ⟨b,⟨hb,(hm b).mp h⟩,rfl⟩

end Szemeredi.Seeds.Array
end
end

/-! ## ArrayLabels -/

/-!
# Splitting old observations over label observations

Use fresh choices outside the reservoir. The permutations transporting
the distinguished indices act jointly on both arrays.
-/

section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds.Array

variable {d : ℕ} {B : Set ℕ} {x : Cell d} {Ω : Type*} {A F : Bits d Ω}

abbrev lower (A : Bits d Ω) (B : Set ℕ) (x : Cell d) (i : Fin d) :=
  field A (allowed B x ∩ {a | a.1 i ≠ x i})

theorem parent_eq (A : Bits d Ω) (B : Set ℕ) (x : Cell d) :
    parent A B x = ⨆ i, lower A B x i := by
  apply le_antisymm
  · apply generateFrom_le
    rintro _ ⟨a,⟨ha,i,hi⟩,rfl⟩
    exact (le_iSup (lower A B x) i) _ (bit_meas A ⟨ha,hi⟩)
  · exact iSup_le fun i => field_mono _ fun a h => ⟨h.1, i, h.2⟩

theorem equal_preimages {S : Set (Addr d)} {T U : Ω → Ω}
    (he : ∀ a ∈ S, T ⁻¹' A a = U ⁻¹' A a) :
    ∀ D, MeasurableSet[field A S] D → T ⁻¹' D = U ⁻¹' D := by
  intro D hD
  induction D, hD using generateFrom_induction (A '' S) with
  | hC D hD _ =>
    obtain ⟨a,ha,rfl⟩ := hD
    exact he a ha
  | empty => simp
  | compl _ _ ih => rw [preimage_compl,preimage_compl,ih]
  | iUnion _ _ ih => rw [preimage_iUnion,preimage_iUnion]; simp_rw [ih]

variable [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def Joint (μ : Measure Ω) (A F : Bits d Ω) : Prop :=
  ∀ σ : Fin d → Equiv.Perm ℕ, (∀ i, finiteSupport (σ i)) →
    ∃ T : Ω → Ω, MeasurePreserving T μ μ ∧
      (∀ a, T ⁻¹' A a = A (rename σ a)) ∧ ∀ a, T ⁻¹' F a = F (rename σ a)

omit [IsProbabilityMeasure μ] in
theorem Joint.left (h : Joint μ A F) : Exchangeable μ A := by
  intro σ hs
  obtain ⟨T,hT,ha,_⟩ := h σ hs
  exact ⟨T,hT,ha⟩

omit [IsProbabilityMeasure μ] in
theorem Joint.right (h : Joint μ A F) : Exchangeable μ F := by
  intro σ hs
  obtain ⟨T,hT,_,hf⟩ := h σ hs
  exact ⟨T,hT,hf⟩

/-- Relative independence of the selected label field and the joint lower
fields, given the strict parent label fields. This is (Hlower). -/
theorem split_labels (hB : B.Infinite) (hB' : Bᶜ.Infinite) (hx : ∀ i, x i ∉ B)
    (hA : ∀ a, MeasurableSet (A a)) (hF : ∀ a, MeasurableSet (F a))
    (hj : Joint μ A F) (hsub : parent A B x ≤ parent F B x) :
    RelativeTo μ (node A B x) (parent F B x) (parent A B x) := by
  by_cases hd : d = 0
  · have hp : parent A B x = parent F B x := by
      have he : missesIndex x = ∅ := by
        ext a
        exact ⟨fun ⟨i,_⟩ => by have := i.isLt; omega, False.elim⟩
      simp [parent, field, he]
    rw [hp]
    exact fun _ _ => EventuallyEq.rfl
  let e := Set.Infinite.natEmbedding _ hB'
  let y := fun (t : Cell d) (i : Fin d) => (e (t i)).val
  have hy : ∀ t i, y t i ∉ B := fun t i => (e (t i)).prop
  have hi : Function.Injective y := fun a b h =>
    funext fun i => e.injective (Subtype.ext (congrFun h i))
  let σ := fun (t : Cell d) i => Equiv.swap (x i) (y t i)
  choose T hT hTA hTF using fun t => hj (σ t) (fun _ => swap_finite _ _)
  have hn : ∀ t, (node A B x).comap (T t) = node A B (y t) :=
    fun t => comap_field (hTA t) (swap_allowed hx (hy t))
  have hp : ∀ t, (parent A B x).comap (T t) = parent A B (y t) :=
    fun t => comap_field (hTA t) (swap_parent hx (hy t))
  let H : Replicated μ d :=
    { T := T
      mp := hT
      node := node A B x
      parent := parent A B x
      node_le := field_le hA _
      parent_le := field_mono A inter_subset_left
      outside := fun t => outside A (y t)
      outside_le := fun _ => field_le hA _
      other_le := fun t u h => (hn u).le.trans (node_le_outside A (hy t) (hi.ne h))
      relative := fun t => by
        rw [hn, hp]
        exact subgrid_fields hB hA hj.left _ }
  have ho : OmitsField H (lower F B x) := by
    intro i t u h
    refine equal_preimages ?_
    rintro a ⟨ha,hi'⟩
    change T t ⁻¹' F a = T u ⁻¹' F a
    rw [hTF, hTF]
    apply congrArg F
    refine Prod.ext (funext fun j => ?_) rfl
    by_cases he : j = i
    · subst j
      have hb : a.1 i ∈ B := (mem_insert_iff.mp (ha i)).resolve_left hi'
      change Equiv.swap (x i) (y t i) (a.1 i) = Equiv.swap (x i) (y u i) (a.1 i)
      rw [Equiv.swap_apply_of_ne_of_ne hi' (ne_of_mem_of_not_mem hb (hy t i)),
        Equiv.swap_apply_of_ne_of_ne hi' (ne_of_mem_of_not_mem hb (hy u i))]
    · simp only [rename, σ, y, h j he]
  rw [parent_eq F] at hsub ⊢
  exact local_sampling H _ hd (fun _ => field_le hF _) ho hsub

/-- In a proper hierarchy the entire distinguished old field is
contained in the strict parents. Thus the origin label can be read
from the punctured labels. -/
theorem recover_split (hB : B.Infinite) (hB' : Bᶜ.Infinite) (hx : ∀ i, x i ∉ B)
    (hA : ∀ a, MeasurableSet (A a)) (hF : ∀ a, MeasurableSet (F a))
    (hj : Joint μ A F) (hproper : node A B x ≤ parent F B x)
    {D : Set Ω} (hD : MeasurableSet[node A B x] D) :
    ∃ E, MeasurableSet[parent A B x] E ∧ ∀ᵐ w ∂μ, w ∈ E ↔ w ∈ D := by
  have hsub : parent A B x ≤ parent F B x :=
    (field_mono A inter_subset_left).trans hproper
  exact trace_event _ _ (field_le hF _) ⟨D,hproper _ hD, Eventually.of_forall fun _ => Iff.rfl⟩
    (split_labels hB hB' hx hA hF hj hsub D hD)

end Szemeredi.Seeds.Array
end
end

/-! ## ArrayFreeze -/

/-!
# Freezing outside seeds in the enlargement argument

The mask at a node retains the seeds of that entire face and takes
all remaining seeds from an independent copy. Once the second copy is
held fixed, every other observation misses some argument of the face.
This permits a direct choice of parent events by the first moment method.
-/

section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds

variable {Ω U : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}

structure Faces (μ : Measure Ω) (U : Type*) where
  cut : U → Ω × Ω → Ω
  mp : ∀ u, MeasurePreserving (cut u) (μ.prod μ) μ
  field : U → MeasurableSpace Ω
  le : ∀ u, field u ≤ m₀
  dim : U → ℕ
  lower : (u : U) → Fin (dim u) → U
  outside : U → Set U
  subset : ∀ u i, field (lower u i) ≤ field u
  mem : ∀ u i, lower u i ∈ outside u
  fixed : ∀ u A, MeasurableSet[field u] A → ∀ x y, cut u (x,y) ∈ A ↔ x ∈ A
  omit_index : ∀ u v, v ∈ outside u → ∃ i,
    ∀ D, MeasurableSet[field v] D → ∀ y, MeasurableSet[field (lower u i)]
      ((fun x => cut u (x,y)) ⁻¹' D)

namespace Faces

variable (S : Faces μ U) {u : U} {f : Ω → ℝ}

theorem fixed_real (hf : Measurable[S.field u] f) (x y : Ω) :
    f (S.cut u (x,y)) = f x :=
  (S.fixed u _ (hf (measurableSet_singleton (f x))) x y).mpr rfl

variable [IsProbabilityMeasure μ]

theorem freeze (hf : Measurable[S.field u] f) (hi : Integrable f μ)
    {D : Set Ω} (hD : MeasurableSet D) :
    ∃ y, |∫ x in D, f x ∂μ| ≤ |∫ x in (fun x => S.cut u (x,y)) ⁻¹' D, f x ∂μ| := by
  let F := D.indicator f ∘ S.cut u
  have hF : Integrable F (μ.prod μ) := (S.mp u).integrable_comp_of_integrable (hi.indicator hD)
  have he : (∫ x in D, f x ∂μ) = ∫ y, ∫ x, F (x,y) ∂μ ∂μ := by
    rw [← integral_prod_symm _ hF, ← integral_indicator hD]
    have hm := (hf.mono (S.le _) le_rfl).indicator hD
    unfold F
    simp only [Function.comp_apply]
    rw [← integral_map (S.mp u).measurable.aemeasurable hm.aestronglyMeasurable, (S.mp u).map_eq]
  obtain ⟨y,hy⟩ := exists_integral_le hF.integral_prod_right.abs
  refine ⟨y, ?_⟩
  rw [he]
  refine (abs_integral_le_integral_abs).trans (hy.trans_eq ?_)
  have hm : Measurable (fun x => S.cut u (x,y)) :=
    (S.mp u).measurable.comp (measurable_id.prodMk measurable_const)
  rw [← integral_indicator (hm hD)]
  congr 2
  funext x
  by_cases h : S.cut u (x,y) ∈ D <;> simp [F,h,S.fixed_real hf]

/-- For any one finite outside rectangle, there is a single parent
rectangle dominating its absolute correlation with the face test. -/
theorem parent_rectangle (hf : Measurable[S.field u] f) (hi : Integrable f μ)
    {J : Type*} (K : Finset J) (D : J → Set Ω)
    (hd : ∀ j ∈ K, ∃ v ∈ S.outside u, MeasurableSet[S.field v] (D j)) :
    ∃ P : Fin (S.dim u) → Set Ω, (∀ i, MeasurableSet[S.field (S.lower u i)] (P i)) ∧
      |∫ x in ⋂ j ∈ K, D j, f x ∂μ| ≤ |∫ x in ⋂ i, P i, f x ∂μ| := by
  have hD : MeasurableSet (⋂ j ∈ K, D j) := by
    apply K.measurableSet_biInter
    intro j hj
    obtain ⟨v,_,hv⟩ := hd j hj
    exact S.le v _ hv
  obtain ⟨y,hy⟩ := S.freeze hf hi hD
  let g := fun x => S.cut u (x,y)
  have h : ∀ j : K, ∃ i, MeasurableSet[S.field (S.lower u i)] (g ⁻¹' D j.val) := by
    intro j
    obtain ⟨v,hv,hvj⟩ := hd j.val j.prop
    obtain ⟨i,hv'⟩ := S.omit_index u v hv
    exact ⟨i,hv' _ hvj y⟩
  choose k hk using h
  let P := fun i => ⋂ j : K, ⋂ (_ : k j = i), g ⁻¹' D j.val
  have he : g ⁻¹' (⋂ j ∈ K, D j) = ⋂ i, P i := by
    ext x
    simp only [P, mem_preimage, mem_iInter]
    exact ⟨fun h _ j _ => h j.val j.prop, fun h j hj => h (k ⟨j,hj⟩) ⟨j,hj⟩ rfl⟩
  refine ⟨P, ?_, by rw [← he]; exact hy⟩
  intro i
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => ?_
  exact hj ▸ hk j

end Faces
end Szemeredi.Seeds
end
end

/-! ## ArrayClosure -/

/-! # Countable closure under parent witnesses -/

section
noncomputable section

open Set

namespace Szemeredi.Seeds

variable {α U : Type*}

/-- The finite choices are the node bit list, the parent bit list, a
rational table on parent patterns and the outside bit list. -/
abbrev SearchRule (α U : Type*) :=
  U → Finset α → (P : Finset α) → ((P → Bool) → ℚ) → Finset α → Finset α

namespace SearchRule

def small (L : Set α) : Set (Finset α) := {K | (K : Set α) ⊆ L}

theorem small_countable {L : Set α} (h : L.Countable) : (small L).Countable := by
  apply (countable_ofPred_finite_subset h).preimage (f := fun K : Finset α => (K : Set α))
    Finset.coe_injective |>.mono
  exact fun K hK => ⟨K.finite_toSet,hK⟩

variable (R : SearchRule α U) (extra : α → Set α)

def step (L : Set α) : Set α :=
  L ∪ (⋃ a ∈ L, extra a) ∪
    ⋃ u, ⋃ A ∈ small L, ⋃ P ∈ small L, ⋃ q, ⋃ D ∈ small L, (R u A P q D : Set α)

theorem le_step (L : Set α) : L ⊆ step R extra L := fun _ h => Or.inl (Or.inl h)

theorem step_countable [Countable U] {L : Set α} (hl : L.Countable)
    (he : ∀ a, (extra a).Countable) : (step R extra L).Countable := by
  have hs := small_countable hl
  exact (hl.union (hl.biUnion fun a _ => he a)).union <| countable_iUnion fun u =>
    hs.biUnion fun A _ => hs.biUnion fun P _ => countable_iUnion fun q =>
      hs.biUnion fun D _ => (R u A P q D).finite_toSet.countable

theorem finite_stage {L : ℕ → Set α} (hl : Monotone L)
    {K : Set α} (hk : K.Finite) (hs : K ⊆ ⋃ n, L n) : ∃ n, K ⊆ L n := by
  induction K, hk using Set.Finite.induction_on with
  | empty => exact ⟨0, empty_subset _⟩
  | @insert a K _ _ ih =>
    obtain ⟨n,hn⟩ := mem_iUnion.mp (hs (mem_insert a _))
    obtain ⟨m,hm⟩ := ih ((subset_insert _ _).trans hs)
    exact ⟨max n m,insert_subset (hl (le_max_left _ _) hn) (hm.trans (hl (le_max_right _ _)))⟩

theorem closure [Countable U] (he : ∀ a, (extra a).Countable)
    {L : Set α} (hl : L.Countable) :
    ∃ F : Set α, L ⊆ F ∧ F.Countable ∧ (∀ a ∈ F, extra a ⊆ F) ∧
      ∀ u (A : Finset α), (A : Set α) ⊆ F → ∀ P : Finset α, (P : Set α) ⊆ F →
      ∀ q (D : Finset α), (D : Set α) ⊆ F → (R u A P q D : Set α) ⊆ F := by
  let C := fun n : ℕ => (step R extra)^[n] L
  have hs : ∀ n, C (n+1) = step R extra (C n) := fun n => Function.iterate_succ_apply' _ _ _
  have hm : Monotone C := monotone_nat_of_le_succ fun n => (hs n).symm ▸ le_step R extra (C n)
  have hc : ∀ n, (C n).Countable := by
    intro n
    induction n with
    | zero => exact hl
    | succ n ih => rw [hs]; exact step_countable R extra ih he
  refine ⟨⋃ n, C n, subset_iUnion C 0, countable_iUnion hc, ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨n,hn⟩ := mem_iUnion.mp ha
    apply mem_iUnion.mpr
    refine ⟨n+1, ?_⟩
    rw [hs]
    exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨a,hn,hb⟩))
  · intro u A ha P hp q D hd
    obtain ⟨n,hn⟩ := finite_stage hm
      ((A.finite_toSet.union P.finite_toSet).union D.finite_toSet)
      (union_subset (union_subset ha hp) hd)
    refine subset_trans ?_ (subset_iUnion C (n+1))
    rw [hs]
    intro b hb
    apply Or.inr
    exact mem_iUnion.mpr ⟨u, mem_iUnion₂.mpr ⟨A, fun _ h => hn (Or.inl (Or.inl h)),
      mem_iUnion₂.mpr ⟨P, fun _ h => hn (Or.inl (Or.inr h)), mem_iUnion.mpr ⟨q,
        mem_iUnion₂.mpr ⟨D, fun _ h => hn (Or.inr h),hb⟩⟩⟩⟩⟩

end SearchRule
end Szemeredi.Seeds
end
end

/-! ## ArrayTable -/

/-!
# Boolean cylinders and rational tables

These are used both on the physical space and on the compact space
of the limiting lists. Equalities are literal equalities of tests.
-/

section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds.Table

variable {α Ω : Type*} (v : α → Ω → Bool)

def event (i : α) : Set Ω := {x | v i x = true}

def gate (P : Finset α) : Set Ω := ⋂ i ∈ P, event v i

def row (P : Finset α) (x : Ω) : P → Bool := fun i => v i.val x

def table (P : Finset α) (q : (P → Bool) → ℚ) : Ω → ℝ :=
  fun x => q (row v P x)

def score (A P : Finset α) (q : (P → Bool) → ℚ) (D : Finset α) : Ω → ℝ :=
  (gate v D).indicator (bit (gate v A) - table v P q)

abbrev generated (G : Set α) := generateFrom (event v '' G)

theorem event_meas {G : Set α} {i : α} (hi : i ∈ G) :
    MeasurableSet[generated v G] (event v i) :=
  measurableSet_generateFrom (mem_image_of_mem _ hi)

theorem gate_meas {G : Set α} {P : Finset α} (h : (P : Set α) ⊆ G) :
    MeasurableSet[generated v G] (gate v P) :=
  P.measurableSet_biInter fun _ hi => event_meas v (h hi)

theorem gate_generators {G : Set α} {A : Set Ω}
    (h : A ∈ finiteMeets (event v '' G)) : ∃ P : Finset α, (P : Set α) ⊆ G ∧ A = gate v P := by
  classical
  obtain ⟨C,hC,hf,rfl⟩ := h
  obtain ⟨D,hd,hf',rfl⟩ := (exists_subset_image_finite_and (f := event v)
    (s := G) (p := fun t => t = C)).mp ⟨C,hC,hf,rfl⟩
  refine ⟨hf'.toFinset, by simpa using hd, ?_⟩
  simp [gate, sInter_image]

theorem gate_preimage {Y : Type*} (g : Y → Ω) (P : Finset α) :
    g ⁻¹' gate v P = gate (fun i => v i ∘ g) P := by
  simp only [gate, preimage_iInter]; rfl

theorem congr_gate {w : α → Ω → Bool} {P : Finset α} (h : ∀ i ∈ P, v i = w i) :
    gate v P = gate w P := by
  ext x
  simp only [gate, event, mem_iInter, mem_ofPred_eq]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [h i hi]

theorem congr_score {Y : Type*} {w : α → Y → Bool} (g : Y → Ω)
    {A P D : Finset α} (q : (P → Bool) → ℚ)
    (hA : ∀ i ∈ A, v i ∘ g = w i) (hP : ∀ i ∈ P, v i ∘ g = w i)
    (hD : ∀ i ∈ D, v i ∘ g = w i) :
    score v A P q D ∘ g = score w A P q D := by
  have he : ∀ x, row v P (g x) = row w P x :=
    fun x => funext fun i => congrFun (hP i.val i.prop) x
  have h₁ : g ⁻¹' gate v D = gate w D := (gate_preimage _ _ _).trans (congr_gate _ hD)
  have h₂ : g ⁻¹' gate v A = gate w A := (gate_preimage _ _ _).trans (congr_gate _ hA)
  ext x
  have hd : g x ∈ gate v D ↔ x ∈ gate w D := Set.ext_iff.mp h₁ x
  have ha : g x ∈ gate v A ↔ x ∈ gate w A := Set.ext_iff.mp h₂ x
  by_cases hd' : x ∈ gate w D
  · rw [Function.comp_apply, score, score, indicator_of_mem (hd.mpr hd'), indicator_of_mem hd',
      Pi.sub_apply, Pi.sub_apply]
    by_cases ha' : x ∈ gate w A
    · rw [bit, bit, indicator_of_mem (ha.mpr ha'), indicator_of_mem ha']
      simp only [table, he, Pi.one_apply]
    · rw [bit, bit, indicator_of_notMem (mt ha.mp ha'), indicator_of_notMem ha']
      simp only [table, he]
  · rw [Function.comp_apply, score, score, indicator_of_notMem (mt hd.mp hd'),
      indicator_of_notMem hd']

variable [MeasurableSpace Ω]

theorem measurable_table {P : Finset α} (q : (P → Bool) → ℚ)
    (h : ∀ i ∈ P, Measurable (v i)) : Measurable (table v P q) :=
  (measurable_of_finite (fun t => ((q t : ℚ) : ℝ))).comp
    (show Measurable (row v P) from Measurable.of_eval fun i => h i.val i.prop)

theorem integrable_table {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Finset α} (q : (P → Bool) → ℚ)
    (h : ∀ i ∈ P, Measurable (v i)) : Integrable (table v P q) μ := by
  obtain ⟨c,hc⟩ := (finite_range (fun t => |(q t : ℝ)|)).bddAbove
  apply (integrable_const c).mono' (measurable_table v q h).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]
    exact hc (mem_range_self (f := fun t => |(q t : ℝ)|) (row v P x))

omit [MeasurableSpace Ω] in
theorem continuous_score [TopologicalSpace Ω] {A P D : Finset α}
    (q : (P → Bool) → ℚ) (h : ∀ i, Continuous (v i)) : Continuous (score v A P q D) := by
  have hc : ∀ C : Finset α, IsClopen (gate v C) := fun C =>
    isClopen_biInter_finset fun i _ => (isClopen_discrete ({true} : Set Bool)).preimage (h i)
  have ht : Continuous (table v P q) :=
    (continuous_of_discreteTopology (f := fun t => ((q t : ℚ) : ℝ))).comp
      (show Continuous (row v P) from continuous_pi fun i => h i.val)
  exact (hc D).continuous_indicator (((hc A).continuous_indicator continuous_one).sub ht)

end Szemeredi.Seeds.Table
end
end

/-! ## ArrayDensity -/

/-!
# A countable criterion for the limiting hierarchy

An inequality for rational tables implies the full projection identity.
This avoids evaluating any conditional probabilities at a zero-mass atom.
-/

section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Seeds.Table

variable {α Ω : Type*} (v : α → Ω → Bool) {G : Set α}

theorem pattern_field (P : Finset α) :
    generated v (P : Set α) ≤ MeasurableSpace.comap (row v P) inferInstance := by
  apply generateFrom_le
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨{z | z (⟨i, hi⟩ : P) = true}, (show Measurable (fun z : P → Bool => z ⟨i, hi⟩) from
    measurable_pi_apply _) (measurableSet_singleton true), rfl⟩

theorem uniform_approx [Nonempty Ω] {P : Finset α} {f : Ω → ℝ}
    (hf : Measurable[generated v (P : Set α)] f) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : (P → Bool) → ℚ, ∀ x, |table v P q x - f x| ≤ ε := by
  let g := fun t => f (Function.invFun (row v P) t)
  choose q hq using fun t : P → Bool =>
    exists_rat_btwn (show g t - ε < g t + ε by linarith)
  refine ⟨q, fun x => ?_⟩
  obtain ⟨D,_,he⟩ := measurableSet_comap.mp
    (pattern_field v P _ (hf (measurableSet_singleton (f x))))
  have hx : row v P x ∈ D := by
    change x ∈ row v P ⁻¹' D
    rw [he]
    exact rfl
  have heq : g (row v P x) = f x := by
    change Function.invFun (row v P) (row v P x) ∈ f ⁻¹' {f x}
    rw [← he, mem_preimage, Function.invFun_eq (f := row v P) ⟨x,rfl⟩]
    exact hx
  obtain ⟨hl,hu⟩ := hq (row v P x)
  rw [heq] at hl hu
  rw [table, abs_le]
  constructor <;> linarith

variable [m₀ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem generated_le (hv : ∀ i, Measurable (v i)) (G : Set α) : generated v G ≤ m₀ := by
  apply generateFrom_le
  rintro _ ⟨i,_,rfl⟩
  exact hv i (measurableSet_singleton true)

theorem approx_table (hv : ∀ i, Measurable (v i)) (hG : G.Countable)
    {f : Ω → ℝ} (hf : Measurable[generated v G] f) (hi : Integrable f μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset α, (P : Set α) ⊆ G ∧ ∃ q : (P → Bool) → ℚ,
      ∀ D : Set Ω, |(∫ x in D, table v P q x ∂μ) - ∫ x in D, f x ∂μ| < ε := by
  classical
  have ne := nonempty_of_isProbabilityMeasure μ
  obtain ⟨C,hC,hf',g,hg,hgi,herr⟩ :=
    finite_approx (generated_le v hv G) (hG.image (event v)) rfl hf hi (half_pos hε)
  obtain ⟨S,hS,hs,rfl⟩ := (exists_subset_image_finite_and (f := event v)
    (s := G) (p := fun t => t = C)).mp ⟨C,hC,hf',rfl⟩
  let P := hs.toFinset
  have hP : (P : Set α) = S := hs.coe_toFinset
  have hg' : Measurable[generated v (P : Set α)] g := by rw [hP]; exact hg
  obtain ⟨q,hq⟩ := uniform_approx v hg' (half_pos hε)
  refine ⟨P,hP ▸ hS,q,fun D => ?_⟩
  have ht := integrable_table (μ := μ) v q (fun i _ => hv i)
  have h₁ := (setIntegral_dist ht hgi D).trans
    (integral_mono (ht.sub hgi).abs (integrable_const (ε/2)) hq)
  rw [integral_const, probReal_univ, one_smul] at h₁
  have h₂ := (setIntegral_dist hgi hi D).trans_lt herr
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt h₁ h₂).trans_eq (add_halves _))

theorem score_eq (hv : ∀ i, Measurable (v i)) (A P : Finset α) (q : (P → Bool) → ℚ)
    (D : Finset α) : (∫ x, score v A P q D x ∂μ) =
      (∫ x in gate v D, bit (gate v A) x ∂μ) - ∫ x in gate v D, table v P q x ∂μ := by
  have hm : ∀ K, MeasurableSet (gate v K) := fun K =>
    (generated_le v hv _) _ (gate_meas v (subset_refl _))
  rw [score, integral_indicator (hm D), integral_sub'
    (integrable_bit (hm A)).integrableOn (integrable_table v q (fun i _ => hv i)).integrableOn]

/-- Every outside gate is dominated in each rational-table test by
some parent gate. The parent gate can depend on the whole test. -/
def Dominated (μ : Measure Ω) (M R G : Set α) : Prop :=
  ∀ A : Finset α, (A : Set α) ⊆ M → ∀ P : Finset α, (P : Set α) ⊆ G →
    ∀ q (D : Finset α), (D : Set α) ⊆ R → ∃ K : Finset α, (K : Set α) ⊆ G ∧
      |∫ x, score v A P q D x ∂μ| ≤ |∫ x, score v A P q K x ∂μ|


/-- The countable family of inequalities is sufficient for relative
independence on the full generated sigma fields. -/
theorem relative_of_dominated (hv : ∀ i, Measurable (v i)) (hG : G.Countable)
    {M R : Set α} (hsub : G ⊆ R) (hdom : Dominated v μ M R G) :
    RelativeTo μ (generated v M) (generated v R) (generated v G) := by
  have hm := generated_le v hv M
  have hr := generated_le v hv R
  have hp : generated v G ≤ generated v R := generateFrom_mono (image_mono hsub)
  refine relative_of_generators hm hr hp (generate_finiteMeets _) (finiteMeets_pi _)
    (generate_finiteMeets _) (finiteMeets_pi _) ?_
  intro E hE B hB
  obtain ⟨A,hA,rfl⟩ := gate_generators v hE
  obtain ⟨D,hD,rfl⟩ := gate_generators v hB
  let g := μ[bit (gate v A) | generated v G]
  let t := (∫ x in gate v D, bit (gate v A) x ∂μ) - ∫ x in gate v D, g x ∂μ
  have hi := integrable_bit (μ := μ) (hm _ (gate_meas v hA))
  rw [residual, integral_sub' hi.integrableOn integrable_condExp.integrableOn]
  change t = 0
  by_contra hn
  have hε := half_pos (abs_pos.mpr hn)
  have hg : Measurable[generated v G] g := stronglyMeasurable_condExp.measurable
  obtain ⟨P,hP,q,hq⟩ := approx_table (μ := μ) v hv hG hg integrable_condExp hε
  obtain ⟨K,hK,hb⟩ := hdom A hA P hP q D hD
  rw [score_eq v hv, score_eq v hv] at hb
  have hK' := hq (gate v K)
  unfold g at hK'
  rw [setIntegral_condExp (hp.trans hr) hi (gate_meas v hK), abs_sub_comm] at hK'
  have hs := (abs_sub_le _ _ _).trans_lt (add_lt_add (hb.trans_lt hK') (hq (gate v D)))
  exact hs.ne (add_halves |t|).symm

end Szemeredi.Seeds.Table
end
end

/-! ## ArrayPhysical -/

/-!
# Choosing the additional bits at actual times

A sequence of events is one bit. Parent witnesses are chosen separately
at each time, then recorded as sequences in their own parent fields.
-/

section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open Szemeredi.Seeds.Table

namespace Szemeredi.Seeds

abbrev Obs (I Ω : Type*) [MeasurableSpace Ω] := {X : I → Set Ω // ∀ s, MeasurableSet (X s)}

variable {I Ω U : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}

def readBit (s : I) (a : Obs I Ω) (x : Ω) : Bool := by
  classical
  exact decide (x ∈ a.val s)

theorem event_readBit (s : I) (a : Obs I Ω) : event (readBit s) a = a.val s := by
  ext x
  simp [event, readBit]

theorem measurable_readBit (s : I) (a : Obs I Ω) : Measurable (readBit s a) := by
  apply measurable_to_bool
  change MeasurableSet (event (readBit s) a)
  rw [event_readBit]
  exact a.prop s

namespace Faces

variable (S : Faces μ U)

def observations (u : U) : Set (Obs I Ω) :=
  {a | ∀ s, MeasurableSet[S.field u] (a.val s)}

def parents (u : U) : Set (Obs I Ω) :=
  ⋃ i, observations (I := I) S (S.lower u i)

def external (u : U) : Set (Obs I Ω) :=
  ⋃ v ∈ S.outside u, observations (I := I) S v

theorem parents_node (u : U) : S.parents (I := I) u ⊆ S.observations u := by
  intro a ha
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha
  exact fun s => S.subset u i _ (hi s)

theorem parents_external (u : U) : S.parents (I := I) u ⊆ S.external u := by
  intro a ha
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha
  exact mem_iUnion₂.mpr ⟨_, S.mem u i, hi⟩

theorem measurable_readBit_node {u : U} {a : Obs I Ω} (ha : a ∈ S.observations u)
    (s : I) : Measurable[S.field u] (readBit s a) := by
  have he : MeasurableSet[S.field u] (event (readBit s) a) := by rw [event_readBit]; exact ha s
  let _ : MeasurableSpace Ω := S.field u
  apply measurable_to_bool
  exact he

variable [IsProbabilityMeasure μ]

theorem physical_witness (u : U) (A P : Finset (Obs I Ω)) (q : (P → Bool) → ℚ)
    (D : Finset (Obs I Ω)) (ha : (A : Set (Obs I Ω)) ⊆ S.observations u)
    (hp : (P : Set (Obs I Ω)) ⊆ S.parents u)
    (hd : (D : Set (Obs I Ω)) ⊆ S.external u) :
    ∃ K : Finset (Obs I Ω), (K : Set (Obs I Ω)) ⊆ S.parents u ∧
      ∀ s, |∫ x, score (readBit s) A P q D x ∂μ| ≤ |∫ x, score (readBit s) A P q K x ∂μ| := by
  classical
  let f := fun s => bit (gate (readBit s) A) - table (readBit s) P q
  have hA : ∀ s, MeasurableSet[S.field u] (gate (readBit s) A) := by
    intro s
    refine A.measurableSet_biInter fun a h => ?_
    rw [event_readBit]
    exact ha h s
  have hf : ∀ s, Measurable[S.field u] (f s) := by
    intro s
    have ht : ∀ a ∈ P, Measurable[S.field u] (readBit s a) :=
      fun a h => S.measurable_readBit_node (S.parents_node u (hp h)) s
    exact (measurable_const.indicator (hA s)).sub (@measurable_table _ _ _ (S.field u) P q ht)
  have hi : ∀ s, Integrable (f s) μ := fun s =>
    (integrable_bit (S.le u _ (hA s))).sub (integrable_table _ q (fun i _ => measurable_readBit s i))
  have hD : ∀ (s : I) a, a ∈ D → ∃ v ∈ S.outside u,
      MeasurableSet[S.field v] (event (readBit s) a) := by
    intro s a h
    obtain ⟨v,hv,hx⟩ := mem_iUnion₂.mp (hd h)
    rw [event_readBit]
    exact ⟨v,hv,hx s⟩
  choose R hr hb using fun s =>
    S.parent_rectangle (hf s) (hi s) D (event (readBit s)) (hD s)
  let a : Fin (S.dim u) → Obs I Ω := fun i =>
    ⟨fun s => R s i, fun s => S.le _ _ (hr s i)⟩
  let K := Finset.univ.image a
  refine ⟨K, ?_, ?_⟩
  · intro b h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact mem_iUnion.mpr ⟨i,fun s => hr s i⟩
  intro s
  have hg : ∀ E : Finset (Obs I Ω), MeasurableSet (gate (readBit s) E) := fun E =>
    E.measurableSet_biInter fun b _ => (measurable_readBit s b) (measurableSet_singleton true)
  have he : gate (readBit s) K = ⋂ i, R s i := by
    ext x
    simp [gate,K,event_readBit,a]
  rw [score, score, integral_indicator (hg D), integral_indicator (hg K),he]
  exact hb s

end Faces
end Szemeredi.Seeds
end
end

/-! ## ArrayLaws -/

/-! # Array laws on countable lists of moving bits -/

section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open scoped Topology
open Szemeredi.Seeds.Table

namespace Szemeredi.Seeds

variable {I Ω U : Type*} [m₀ : MeasurableSpace Ω]

structure Lists (I Ω : Type*) [MeasurableSpace Ω] where
  tests : Set (Obs I Ω)
  countable : tests.Countable

namespace Lists

variable (L : Lists I Ω)

instance testCountable : Countable L.tests := L.countable.to_subtype

abbrev Space := L.tests → Bool

def coord (a : Obs I Ω) (z : L.Space) : Bool := by
  classical
  exact if ha : a ∈ L.tests then z ⟨a, ha⟩ else false

theorem coord_mem {a : Obs I Ω} (ha : a ∈ L.tests) (z : L.Space) :
    L.coord a z = z ⟨a,ha⟩ := by simp [coord,ha]

theorem continuous_coord (a : Obs I Ω) : Continuous (L.coord a) := by
  unfold coord
  by_cases h : a ∈ L.tests
  · simp only [dite_eq_left h]
    exact continuous_apply _
  simp only [dite_eq_right h]
  exact continuous_const

theorem measurable_coord (a : Obs I Ω) : Measurable (L.coord a) :=
  (L.continuous_coord a).measurable

def encode (s : I) (x : Ω) : L.Space := fun i => readBit s i.val x

theorem measurable_encode (s : I) : Measurable (L.encode s) :=
  Measurable.of_eval fun i => measurable_readBit _ i.val

theorem coord_encode {a : Obs I Ω} (ha : a ∈ L.tests) (s : I) :
    L.coord a ∘ L.encode s = readBit s a :=
  funext fun _ => L.coord_mem ha _

abbrev visible (C : Set (Obs I Ω)) : MeasurableSpace L.Space :=
  generated L.coord (L.tests ∩ C)

theorem visible_le (C : Set (Obs I Ω)) : L.visible C ≤ (inferInstance : MeasurableSpace L.Space) :=
  generated_le L.coord L.measurable_coord _

theorem visible_mono {C D : Set (Obs I Ω)} (h : C ⊆ D) :
    L.visible C ≤ L.visible D :=
  generateFrom_mono (image_mono (inter_subset_inter Subset.rfl h))

theorem visible_iUnion {J : Type*} (C : J → Set (Obs I Ω)) :
    L.visible (⋃ j, C j) = ⨆ j, L.visible (C j) := by
  refine le_antisymm (generateFrom_le ?_) (iSup_le fun j => L.visible_mono (subset_iUnion _ j))
  rintro _ ⟨a,⟨ha,hh⟩,rfl⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hh
  exact (le_iSup (fun j => L.visible (C j)) j) _ (event_meas L.coord ⟨ha,hj⟩)

def law (μ : ProbabilityMeasure Ω) (p : Ultrafilter I) : ProbabilityMeasure L.Space :=
  Graph.limit p (fun s => μ.map (L.encode s))

theorem law_tendsto (μ : ProbabilityMeasure Ω) (p : Ultrafilter I) :
    Tendsto (fun s => μ.map (L.encode s)) (p : Filter I) (𝓝 (L.law μ p)) :=
  Graph.limit_tendsto _ _

theorem clopen_tendsto (μ : ProbabilityMeasure Ω) (p : Ultrafilter I)
    {E : Set L.Space} (he : IsClopen E) :
    Tendsto (fun s => (μ : Measure Ω).real (L.encode s ⁻¹' E)) (p : Filter I)
      (𝓝 ((L.law μ p : Measure L.Space).real E)) := by
  apply (Graph.clopen_tendsto (L.law_tendsto μ p) he).congr'
  exact Eventually.of_forall fun s => congrArg ENNReal.toReal
    (μ.map_apply' (L.measurable_encode s).aemeasurable he.isOpen.measurableSet)

theorem score_tendsto (μ : ProbabilityMeasure Ω) (p : Ultrafilter I)
    {A P D : Finset (Obs I Ω)} (q : (P → Bool) → ℚ)
    (ha : (A : Set (Obs I Ω)) ⊆ L.tests)
    (hp : (P : Set (Obs I Ω)) ⊆ L.tests)
    (hd : (D : Set (Obs I Ω)) ⊆ L.tests) :
    Tendsto (fun s => ∫ x, score (readBit s) A P q D x ∂(μ : Measure Ω)) (p : Filter I)
      (𝓝 (∫ z, score L.coord A P q D z ∂(L.law μ p : Measure L.Space))) := by
  have hc := continuous_score L.coord (A := A) (D := D) q L.continuous_coord
  let g := BoundedContinuousFunction.mkOfCompact ⟨_,hc⟩
  have ht := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).continuousAt.tendsto.comp
    (L.law_tendsto μ p)
  apply ht.congr'
  refine Eventually.of_forall fun s => ?_
  change (∫ z, score L.coord A P q D z ∂((μ : Measure Ω).map (L.encode s))) = _
  rw [integral_map (L.measurable_encode s).aemeasurable hc.measurable.aestronglyMeasurable]
  exact integral_congr_ae (Eventually.of_forall (congrFun
    (congr_score L.coord (L.encode s) q (fun i h => L.coord_encode (ha h) s)
      (fun i h => L.coord_encode (hp h) s) (fun i h => L.coord_encode (hd h) s))))

end Lists
end Szemeredi.Seeds
end
end

/-! ## ArrayEnlarge -/

/-!
# Enlargement of a countable list of binary observations

The closure is chosen before the ultrafilter. At each stage it includes
parent witnesses for finite rational-table tests and any specified
countable list of copies of each observation. Thus the same lists work
for every ultrafilter on the time parameter.
-/

section
noncomputable section
open MeasureTheory Set Filter MeasurableSpace
open scoped Topology
open Szemeredi.Seeds.Table

namespace Szemeredi.Seeds

variable {I Ω U : Type*} [m₀ : MeasurableSpace Ω] {μ : ProbabilityMeasure Ω}
    (S : Faces (μ : Measure Ω) U)

namespace Faces

def Ready (R : SearchRule (Obs I Ω) U) : Prop :=
  ∀ u (A P : Finset (Obs I Ω)) (q : (P → Bool) → ℚ) (D : Finset (Obs I Ω)), (A : Set (Obs I Ω)) ⊆ S.observations u →
    (P : Set (Obs I Ω)) ⊆ S.parents u → (D : Set (Obs I Ω)) ⊆ S.external u →
    (R u A P q D : Set (Obs I Ω)) ⊆ S.parents u ∧ ∀ s,
      |∫ x, score (readBit s) A P q D x ∂(μ : Measure Ω)| ≤
        |∫ x, score (readBit s) A P q (R u A P q D) x ∂(μ : Measure Ω)|

theorem ready_exists : ∃ R : SearchRule (Obs I Ω) U, S.Ready R := by
  classical
  have hx : ∀ u (A P : Finset (Obs I Ω)) (q : (P → Bool) → ℚ) (D : Finset (Obs I Ω)),
      ∃ K : Finset (Obs I Ω), (A : Set (Obs I Ω)) ⊆ S.observations u →
        (P : Set (Obs I Ω)) ⊆ S.parents u → (D : Set (Obs I Ω)) ⊆ S.external u →
        (K : Set (Obs I Ω)) ⊆ S.parents u ∧ ∀ s,
          |∫ x, score (readBit s) A P q D x ∂(μ : Measure Ω)| ≤
            |∫ x, score (readBit s) A P q K x ∂(μ : Measure Ω)| := by
    intro u A P q D
    by_cases h : (A : Set (Obs I Ω)) ⊆ S.observations u ∧
        (P : Set (Obs I Ω)) ⊆ S.parents u ∧ (D : Set (Obs I Ω)) ⊆ S.external u
    · obtain ⟨K,hK⟩ := S.physical_witness u A P q D h.1 h.2.1 h.2.2
      exact ⟨K,fun _ _ _ => hK⟩
    · exact ⟨∅,fun a b c => (h ⟨a,b,c⟩).elim⟩
  choose R hR using hx
  exact ⟨R,hR⟩

end Faces

namespace Lists

variable (L : Lists I Ω)

abbrev node (u : U) := L.visible (S.observations u)

theorem parent_sup (u : U) :
    L.visible (S.parents u) = ⨆ i, L.node S (S.lower u i) :=
  L.visible_iUnion _

theorem outside_sup (u : U) :
    L.visible (S.external u) = ⨆ v ∈ S.outside u, L.node S v := by
  refine le_antisymm (generateFrom_le ?_) (iSup_le fun v => iSup_le fun hv =>
    L.visible_mono (subset_iUnion₂_of_subset v hv Subset.rfl))
  rintro _ ⟨a,⟨ha,h⟩,rfl⟩
  obtain ⟨v,hv,hx⟩ := mem_iUnion₂.mp h
  have hv' : L.node S v ≤ ⨆ w ∈ S.outside u, L.node S w := le_iSup_of_le v (le_iSup_of_le hv le_rfl)
  exact hv' _ (event_meas L.coord ⟨ha,hx⟩)

/-- Every selected node contains the selected lists at its parents. -/
theorem lower_le (u : U) (i : Fin (S.dim u)) :
    L.node S (S.lower u i) ≤ L.node S u :=
  L.visible_mono (fun _ ha s => S.subset u i _ (ha s))

/-- Hierarchy of the limiting lists, in the conditional kernel
formulation. At rank zero the parent field is trivial. -/
def Hierarchy (p : Ultrafilter I) : Prop :=
  ∀ u, RelativeTo (L.law μ p : Measure L.Space) (L.node S u)
    (⨆ v ∈ S.outside u, L.node S v) (⨆ i, L.node S (S.lower u i))

theorem hierarchy_of_ready {R : SearchRule (Obs I Ω) U} (hr : S.Ready R)
    (hc : ∀ u (A : Finset (Obs I Ω)), (A : Set (Obs I Ω)) ⊆ L.tests →
      ∀ P : Finset (Obs I Ω), (P : Set (Obs I Ω)) ⊆ L.tests →
      ∀ q (D : Finset (Obs I Ω)), (D : Set (Obs I Ω)) ⊆ L.tests →
      (R u A P q D : Set (Obs I Ω)) ⊆ L.tests)
    (p : Ultrafilter I) : L.Hierarchy S p := by
  intro u
  rw [← L.parent_sup S u, ← L.outside_sup S u]
  refine relative_of_dominated L.coord L.measurable_coord
    (L.countable.mono inter_subset_left) (inter_subset_inter Subset.rfl (S.parents_external u)) ?_
  intro A ha P hp q D hd
  have ha' := ha.trans inter_subset_left
  have hp' := hp.trans inter_subset_left
  have hd' := hd.trans inter_subset_left
  obtain ⟨hK,hi⟩ := hr u A P q D (ha.trans inter_subset_right) (hp.trans inter_subset_right)
    (hd.trans inter_subset_right)
  have hK' := hc u A ha' P hp' q D hd'
  refine ⟨R u A P q D, subset_inter hK' hK, ?_⟩
  exact le_of_tendsto_of_tendsto'
    (L.score_tendsto μ p q ha' hp' hd').abs (L.score_tendsto μ p q ha' hp' hK').abs hi

end Lists

/-- Simultaneous enlargement, including closure under prescribed
countably many additional copies or transformations per bit. -/
theorem enlargement [Countable U] (extra : Obs I Ω → Set (Obs I Ω))
    (he : ∀ a, (extra a).Countable) {base : Set (Obs I Ω)} (hb : base.Countable) :
    ∃ L : Lists I Ω, base ⊆ L.tests ∧ (∀ a ∈ L.tests, extra a ⊆ L.tests) ∧
      ∀ p : Ultrafilter I, L.Hierarchy S p := by
  obtain ⟨R,hr⟩ := S.ready_exists (I := I)
  obtain ⟨F,hb',hf,he',hc⟩ := R.closure extra he hb
  let L : Lists I Ω := ⟨F,hf⟩
  exact ⟨L,hb',he',L.hierarchy_of_ready S hr hc⟩

end Szemeredi.Seeds
end
end

/-! ## MomentsFace -/

section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments

variable {Ω X : Type*} {Y L : MeasurableSpace Ω} {m C : MeasurableSpace X}
  [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} {x : Ω → X}

/-! ## A section on an entire face

Pullback by a measure-preserving observation is an L² isometry. Its adjoint
is the section obtained by integrating out all variables other than that
observation. Both are constructed for arbitrary probability spaces. -/

theorem innerQ (hY : Y ≤ mo) (a b : H μ) :
    ⟪Q hY a, b⟫ = ⟪a, Q hY b⟫ :=
  inner_condExpL2_left_eq_right (𝕜 := ℝ) hY

theorem innerQ_of_base (hY : Y ≤ mo) (a : H μ) {b : H μ}
    (hb : AEStronglyMeasurable[Y] b μ) : ⟪Q hY a, b⟫ = ⟪a, b⟫ :=
  inner_condExpL2_eq_inner_fun (𝕜 := ℝ) hY a b hb

theorem Q_fix (hY : Y ≤ mo) {a : H μ} (ha : AEStronglyMeasurable[Y] a μ) :
    Q hY a = a := by
  apply ext_inner_left ℝ
  intro v
  rw [← innerQ, innerQ_of_base hY v ha]

theorem Q_tower (hY : Y ≤ mo) (hL : L ≤ mo) (h : Y ≤ L) (a : H μ) :
    Q hY (Q hL a) = Q hY a := by
  apply ext_inner_right ℝ
  intro v
  rw [innerQ, innerQ_of_base hL a ((Q_base hY v).mono h), innerQ]

variable (hx : MeasurePreserving x μ ν)

def pull : H ν →ₗᵢ[ℝ] H μ := Lp.compMeasurePreservingₗᵢ ℝ x hx

theorem pull_ae (a : H ν) : pull hx a =ᵐ[μ] a ∘ x :=
  Lp.coeFn_compMeasurePreserving a hx

theorem pull_base (a : H ν) : AEStronglyMeasurable[mx.comap x] (pull hx a) μ :=
  ⟨a ∘ x, (Lp.stronglyMeasurable a).comp_measurable (comap_measurable x),
    pull_ae hx a⟩

theorem pull_sub {a : H ν} (ha : AEStronglyMeasurable[m] a ν) :
    AEStronglyMeasurable[m.comap x] (pull hx a) μ :=
  ⟨ha.mk a ∘ x, ha.stronglyMeasurable_mk.comp_measurable (comap_measurable x),
    (pull_ae hx a).trans (hx.quasiMeasurePreserving.ae_eq_comp ha.ae_eq_mk)⟩

theorem pull_bdd {a : H ν} {B : ℝ} (ha : Bdd B a) : Bdd B (pull hx a) := by
  filter_upwards [pull_ae hx a, hx.quasiMeasurePreserving.ae ha] with y hy hz
  rw [hy]
  exact hz

theorem of_pull_bdd {a : H ν} {B : ℝ} (ha : Bdd B (pull hx a)) : Bdd B a := by
  have hm : MeasurableSet {t | ‖a t‖ ≤ B} :=
    measurableSet_le (Lp.stronglyMeasurable a).measurable.norm measurable_const
  have h : ∀ᵐ y ∂μ, ‖a (x y)‖ ≤ B := by
    filter_upwards [pull_ae hx a, ha] with y hy hz
    rwa [hy] at hz
  have := (ae_map_iff hx.measurable.aemeasurable hm).mpr h
  rwa [hx.map_eq] at this

theorem pull_prod {z a b : H ν} (hz : Product z a b) :
    Product (pull hx z) (pull hx a) (pull hx b) := by
  filter_upwards [pull_ae hx z, pull_ae hx a, pull_ae hx b,
    hx.quasiMeasurePreserving.ae_eq_comp hz] with y hy ha hb ht
  rw [Pi.mul_apply, hy, ha, hb]
  exact ht

theorem pull_exists {z : H μ} (hz : AEStronglyMeasurable[mx.comap x] z μ) :
    ∃ a : H ν, pull hx a = z := by
  obtain ⟨g, hg, he⟩ := hz.stronglyMeasurable_mk.exists_eq_measurable_comp
  have hz' : (z : Ω → ℝ) =ᵐ[μ] g ∘ x := he ▸ hz.ae_eq_mk
  have hmem : MemLp g 2 ν := by
    rw [← hx.map_eq, memLp_map_measure_iff hg.aestronglyMeasurable hx.measurable.aemeasurable]
    exact (Lp.memLp z).ae_eq hz'
  refine ⟨hmem.toLp _, Lp.ext ?_⟩
  exact ((pull_ae hx _).trans (hx.quasiMeasurePreserving.ae_eq_comp hmem.coeFn_toLp)).trans
    hz'.symm

/-- Integrate a graph observation over all variables given its entire face. -/
def collapse : H μ →ₗ[ℝ] H ν where
  toFun a := (pull_exists hx (Q_base hx.measurable.comap_le a)).choose
  map_add' a b := by
    apply (pull hx).injective
    rw [map_add (pull hx), (pull_exists hx (Q_base hx.measurable.comap_le (a + b))).choose_spec,
      (pull_exists hx (Q_base hx.measurable.comap_le a)).choose_spec,
      (pull_exists hx (Q_base hx.measurable.comap_le b)).choose_spec, map_add]
  map_smul' r a := by
    apply (pull hx).injective
    rw [map_smul (pull hx), (pull_exists hx (Q_base hx.measurable.comap_le (r • a))).choose_spec,
      (pull_exists hx (Q_base hx.measurable.comap_le a)).choose_spec, map_smul]
    rfl

theorem pull_collapse (a : H μ) :
    pull hx (collapse hx a) = Q hx.measurable.comap_le a :=
  (pull_exists hx (Q_base hx.measurable.comap_le a)).choose_spec

theorem collapse_pull (a : H ν) : collapse hx (pull hx a) = a := by
  apply (pull hx).injective
  rw [pull_collapse, Q_fix _ (pull_base hx a)]

theorem collapse_norm (a : H μ) : ‖collapse hx a‖ ≤ ‖a‖ := by
  rw [← (pull hx).norm_map, pull_collapse]
  exact Q_norm _ _

theorem inner_collapse (a : H μ) (b : H ν) : ⟪collapse hx a, b⟫ = ⟪a, pull hx b⟫ := by
  rw [← (pull hx).inner_map_map, pull_collapse, innerQ_of_base _ _ (pull_base hx _)]

/-- The old node is fresh given the other old nodes, relative to its strict parents. -/
def Fresh (hm : m ≤ mx) (hY : Y ≤ mo) : Prop :=
  ∀ a : H ν, Q hY (pull hx a) = pull hx (Q hm a)

theorem collapse_base {hm : m ≤ mx} {hY : Y ≤ mo} (hf : Fresh hx hm hY)
    {b : H μ} (hb : AEStronglyMeasurable[Y] b μ) :
    AEStronglyMeasurable[m] (collapse hx b) ν := by
  have h : collapse hx b = Q hm (collapse hx b) := by
    apply ext_inner_right ℝ
    intro v
    rw [innerQ, inner_collapse, inner_collapse, ← hf, ← innerQ, Q_fix _ hb]
  exact h.symm ▸ (Q_base hm (collapse hx b))

variable {a b c u v w z : H μ} {B D : ℝ}

theorem prod_unique (h : Product z a b) (k : Product w a b) : z = w :=
  Lp.ext (EventuallyEq.trans h (EventuallyEq.symm k))

theorem prod_bdd (hz : Product z a b) (ha : Bdd B a) (hb : Bdd D b) : Bdd (B * D) z := by
  filter_upwards [hz, ha, hb] with y hy hx hw
  rw [hy, Pi.mul_apply, norm_mul]
  exact mul_le_mul hx hw (norm_nonneg _) ((norm_nonneg _).trans hx)

theorem prod_base (hz : Product z a b) (ha : AEStronglyMeasurable[Y] a μ)
    (hb : AEStronglyMeasurable[Y] b μ) : AEStronglyMeasurable[Y] z μ :=
  (ha.mul hb).congr (EventuallyEq.symm hz)

theorem prod_assoc (hz : Product z a b) (hw : Product w b c) (hu : Product u a w) :
    Product u z c := by
  filter_upwards [hz, hw, hu] with y hy hx ht
  rw [ht, Pi.mul_apply, Pi.mul_apply, hy, hx, Pi.mul_apply, Pi.mul_apply, mul_assoc]

theorem inner_prod (hz : Product z a b) (hw : Product w a c) : ⟪z, c⟫ = ⟪b, w⟫ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hz, hw] with t ht hs
  rw [ht, hs, Pi.mul_apply, Pi.mul_apply, Real.inner_apply, Real.inner_apply]
  ring

/-- Multiplication by an essentially bounded coefficient. -/
def weight (ha : Bdd B a) : H μ →ₗ[ℝ] H μ where
  toFun b := (exists_product ha b).choose
  map_add' b c := by
    apply Lp.ext
    filter_upwards [(exists_product ha (b + c)).choose_spec,
      Lp.coeFn_add (exists_product ha b).choose (exists_product ha c).choose,
      (exists_product ha b).choose_spec, (exists_product ha c).choose_spec,
      Lp.coeFn_add b c] with t ht hu hv hw hy
    rw [ht, hu, Pi.add_apply, hv, hw, Pi.mul_apply, hy, Pi.mul_apply, Pi.mul_apply,
      Pi.add_apply, mul_add]
  map_smul' r b := by
    apply Lp.ext
    filter_upwards [(exists_product ha (r • b)).choose_spec,
      Lp.coeFn_smul r (exists_product ha b).choose,
      (exists_product ha b).choose_spec, Lp.coeFn_smul r b] with t ht hu hv hw
    change _ = (r • (exists_product ha b).choose : H μ) t
    rw [ht, hu, Pi.smul_apply, hv, Pi.mul_apply, hw, Pi.mul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem weight_prod (ha : Bdd B a) (b : H μ) : Product (weight ha b) a b :=
  (exists_product ha b).choose_spec

theorem weight_norm (ha : Bdd B a) (b : H μ) : ‖weight ha b‖ ≤ B * ‖b‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [weight_prod ha b, ha] with t ht h
  rw [ht, Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

variable [IsProbabilityMeasure μ]

theorem collapse_bdd (ha : Bdd B a) : Bdd B (collapse hx a) := by
  apply of_pull_bdd hx
  rw [pull_collapse]
  exact ha.cond _

theorem collapse_prod {e : H ν} (hz : Product z a (pull hx e)) (ha : Bdd B a) :
    Product (collapse hx z) (collapse hx a) e := by
  obtain ⟨u, hu⟩ := exists_product (collapse_bdd hx ha) e
  have h : collapse hx z = u := by
    apply (pull hx).injective
    rw [pull_collapse]
    have ht := (hz.comm.cond hx.measurable.comap_le (pull_base hx e)).comm
    rw [← pull_collapse hx a] at ht
    exact prod_unique ht (pull_prod hx hu)
  rw [h]
  exact hu

end Szemeredi.Moments
end
end

/-! ## MomentsGraph -/

section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments

variable {Ω X : Type*} {Y L K : MeasurableSpace Ω} {m C : MeasurableSpace X}
  [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} {x : Ω → X}


variable {S : Type*} {y : Ω → X}
  {R : S → X → X} {q : Ultrafilter S}

/-! ## Scalar graph limits for elimination of a maximal node

A test consists of an observation on the other nodes at finite times and
its interpretation on the joint graph. The finite-time version must be
readable from the old other nodes alone. -/

structure Test (S : Type*) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) where
  bound : ℝ
  old : S → H μ
  obs : H μ
  oldBound : ∀ s, Bdd bound (old s)
  obsBound : Bdd bound obs

namespace Test

def times (t u : Test S μ) : Test S μ where
  bound := t.bound * u.bound
  old s := weight (t.oldBound s) (u.old s)
  obs := weight t.obsBound u.obs
  oldBound s := prod_bdd (weight_prod _ _) (t.oldBound s) (u.oldBound s)
  obsBound := prod_bdd (weight_prod _ _) t.obsBound u.obsBound

theorem old_times (t u : Test S μ) (s : S) :
    Product ((t.times u).old s) (t.old s) (u.old s) := weight_prod _ _

theorem obs_times (t u : Test S μ) :
    Product (t.times u).obs t.obs u.obs := weight_prod _ _

end Test

variable (hx : MeasurePreserving x μ ν) (hy : MeasurePreserving y μ ν)
  (hR : ∀ s, MeasurePreserving (R s) ν ν)

/-- Scalar graph convergence of a single entire face against all the other
nodes. K records the full input, Y the remaining old nodes, and L all the
remaining old and new nodes. Tests in L must separate its conditional means. -/
structure Graph (q : Ultrafilter S) (hY : Y ≤ mo) (hL : L ≤ mo) (hK : K ≤ mo) where
  oldLe : Y ≤ K
  faceLe : mx.comap x ≤ K
  retain : Y ≤ L
  tests : Set (Test S μ)
  closed : ∀ t ∈ tests, ∀ u ∈ tests, t.times u ∈ tests
  other : ∀ t ∈ tests, ∀ s, AEStronglyMeasurable[Y] (t.old s) μ
  obs : ∀ t ∈ tests, AEStronglyMeasurable[L] t.obs μ
  separate : ∀ a b : H μ, (∀ t ∈ tests, ⟪a, t.obs⟫ = ⟪b, t.obs⟫) →
    Q hL a = Q hL b
  limit : ∀ t ∈ tests, ∀ a : H μ, AEStronglyMeasurable[K] a μ → ∀ e : H ν,
    Tendsto (fun s => ⟪a, weight (t.oldBound s) (pull hx (Szemeredi.Backward.U (hR s) e))⟫)
      q (𝓝 ⟪a, weight t.obsBound (pull hy e)⟫)

variable {hx hy hR} {hY : Y ≤ mo} {hL : L ≤ mo} {hK : K ≤ mo}
  (G : Graph hx hy hR q hY hL hK)

variable [IsProbabilityMeasure μ]

def unitVec (μ : Measure Ω) [IsProbabilityMeasure μ] : H μ := Lp.const 2 μ 1

theorem unit_ae : (unitVec μ : Ω → ℝ) =ᵐ[μ] (fun _ => 1) :=
  Lp.coeFn_const 2 μ (1 : ℝ)

theorem unit_base : AEStronglyMeasurable[Y] (unitVec μ) μ :=
  aestronglyMeasurable_const.congr unit_ae.symm

theorem inner_unit_weight {a : H μ} {B : ℝ} (ha : Bdd B a) (b : H μ) :
    ⟪unitVec μ, weight ha b⟫ = ⟪b, a⟫ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [weight_prod ha b, unit_ae (μ := μ)] with z hz ht
  rw [ht, hz, Pi.mul_apply, Real.inner_apply, Real.inner_apply, one_mul, mul_comm]

theorem inner_weights {a b c d e f : H μ} {A B C : ℝ}
    (ha : Bdd A a) (hb : Bdd B b) (hc : Bdd C c)
    (h : Product c a b) (k : Product f d e) :
    ⟪weight ha d, weight hb e⟫ = ⟪unitVec μ, weight hc f⟫ := by
  rw [inner_unit_weight, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [weight_prod ha d, weight_prod hb e, h, k] with z hz ht hu hv
  rw [hz, ht, hu, hv, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply,
    Real.inner_apply, Real.inner_apply]
  ring

namespace Graph

include G

theorem limit_new (t : Test S μ) (ht : t ∈ G.tests) (e : H ν) :
    Tendsto (fun s => ⟪pull hx (Szemeredi.Backward.U (hR s) e), t.old s⟫) q (𝓝 ⟪pull hy e, t.obs⟫) := by
  simpa only [inner_unit_weight] using G.limit t ht (unitVec μ) unit_base e

theorem limit_pair (t u : Test S μ) (ht : t ∈ G.tests) (hu : u ∈ G.tests)
    {e : H ν} {B : ℝ} (he : Bdd B e) (f : H ν) :
    Tendsto (fun s => ⟪weight (t.oldBound s) (pull hx (Szemeredi.Backward.U (hR s) e)),
        weight (u.oldBound s) (pull hx (Szemeredi.Backward.U (hR s) f))⟫)
      q (𝓝 ⟪weight t.obsBound (pull hy e), weight u.obsBound (pull hy f)⟫) := by
  let g := weight he f
  have hg : Product g e f := weight_prod _ _
  have h := G.limit (t.times u) (G.closed t ht u hu) (unitVec μ) unit_base g
  rw [inner_weights _ _ (t.times u).obsBound (t.obs_times u) (pull_prod hy hg)]
  exact h.congr' (Eventually.of_forall fun s =>
    (inner_weights _ _ ((t.times u).oldBound s) (t.old_times u s)
      (pull_prod hx (hg.shift (hR s)))).symm)

variable [IsProbabilityMeasure ν]

theorem limit_old (t : Test S μ) (ht : t ∈ G.tests)
    {a : H μ} (ha : AEStronglyMeasurable[K] a μ) :
    Tendsto (fun s => ⟪a, t.old s⟫) q (𝓝 ⟪a, t.obs⟫) := by
  have h (u : Ω → X) (hu : MeasurePreserving u μ ν) :
      pull hu (unitVec ν) = unitVec μ := by
    apply Lp.ext
    exact ((pull_ae hu _).trans (hu.quasiMeasurePreserving.ae_eq_comp unit_ae)).trans
      unit_ae.symm
  have he (s : S) : Szemeredi.Backward.U (hR s) (unitVec ν) = unitVec ν := by
    apply Lp.ext
    exact ((U_ae (hR s) _).trans
      ((hR s).quasiMeasurePreserving.ae_eq_comp unit_ae)).trans unit_ae.symm
  have hw {b : H μ} {B : ℝ} (hb : Bdd B b) : weight hb (unitVec μ) = b := by
    apply Lp.ext
    filter_upwards [weight_prod hb (unitVec μ), unit_ae (μ := μ)] with x hx' hx''
    rw [hx', Pi.mul_apply, hx'', mul_one]
  simpa only [he, h, hw] using G.limit t ht a ha (unitVec ν)

/-- Other outputs asymptotically use only other old inputs. This preserves
the conditional law of the old node even after conditioning on those outputs. -/
theorem fresh_old {hm : m ≤ mx} (hf : Fresh hx hm hY) :
    Fresh hx hm hL := by
  intro e
  rw [← hf e]
  have hmeas := pull_base hx e
  have hmeas' := Q_base hY (pull hx e)
  have h := G.separate (pull hx e) (Q hY (pull hx e)) (by
    intro t ht
    have h₁ := G.limit_old t ht (hmeas.mono G.faceLe)
    have h₂ := G.limit_old t ht (hmeas'.mono G.oldLe)
    exact tendsto_nhds_unique h₁ (h₂.congr' (Eventually.of_forall
      fun s => innerQ_of_base hY _ (G.other t ht s))))
  rw [Q_fix hL (hmeas'.mono G.retain)] at h
  exact h

end Graph

theorem bdd_norm {a : H μ} {B : ℝ} (ha : Bdd B a) :
    ‖a‖ ≤ B * ‖unitVec μ‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ha, unit_ae (μ := μ)] with ω h₁ h₂
  rw [h₂, norm_one, mul_one]
  exact h₁

namespace Graph
attribute [local instance] Ultrafilter.mul
variable [IsProbabilityMeasure ν]

include G

/-- The convergence of all graph tests implies the output conditional
expectation identity, on the recoverable factor. -/
theorem fresh_recoverable [Semigroup S] {hm : m ≤ mx}
    (hf : Fresh hx hm hY) (hout : m.comap y ≤ L) (hq : q * q = q)
    (hmul : ∀ s t, R (s * t) = R s ∘ R t) (hb : Stable hR q hm)
    {e : H ν} (he : Recoverable (m := m) hR q e) :
    Q hL (pull hy e) = pull hy (Q hm e) := by
  have h := G.separate (pull hy e) (pull hy (Q hm e)) (by
    intro t ht
    have h₁ := (G.limit_new t ht e).sub (G.limit_new t ht (Q hm e))
    have h₂ := (recoverable_commutes hm hR q hq hmul hb he).mul_const
      (t.bound * ‖unitVec μ‖)
    rw [zero_mul] at h₂
    have h₃ : Tendsto (fun s => ⟪pull hx (Szemeredi.Backward.U (hR s) e), t.old s⟫ -
        ⟪pull hx (Szemeredi.Backward.U (hR s) (Q hm e)), t.old s⟫) q (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h₂
      rw [sub_zero, ← innerQ_of_base hY _ (G.other t ht s), hf, ← inner_sub_left,
        ← map_sub, Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [(pull hx).norm_map]
      exact mul_le_mul_of_nonneg_left (bdd_norm (t.oldBound s)) (norm_nonneg _)
    exact sub_eq_zero.mp (tendsto_nhds_unique h₁ h₃))
  rw [Q_fix hL ((pull_sub hy (Q_base hm e)).mono hout)] at h
  exact h

/-- A redraw over the output recoverable label is a truly fresh sample
given the old and new other nodes. -/
theorem fresh_redraw [Semigroup S] {hm : m ≤ mx}
    (hf : Fresh hx hm hY) (hout : m.comap y ≤ L) (hq : q * q = q)
    (hmul : ∀ s t, R (s * t) = R s ∘ R t) (hb : Stable hR q hm)
    {y' : Ω → X} (hy' : MeasurePreserving y' μ ν)
    (hdraw : ∀ a : H ν, Q hL (pull hy' a) =
      Q hL (pull hy (Q (factor_le hR q hm) a))) (a : H ν) :
    Q hL (pull hy' a) = pull hy (Q hm a) := by
  have hrec : Recoverable (m := m) hR q (Q (factor_le hR q hm) a) :=
    (recoverable_iff hR q hm _).mpr (mem_lpMeas_iff_aestronglyMeasurable.mpr (Q_base _ _))
  rw [hdraw, G.fresh_recoverable hf hout hq hmul hb hrec,
    Q_tower hm _ (base_le_factor hR q hm)]

end Graph
end Szemeredi.Moments
end
end

/-! ## MomentsSection -/

section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments

variable {Ω X : Type*} {Y L K : MeasurableSpace Ω} {m C : MeasurableSpace X}
  [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} {x : Ω → X}


variable {S : Type*} {y : Ω → X}
  {R : S → X → X} {q : Ultrafilter S}

variable {hx : MeasurePreserving x μ ν} {hy : MeasurePreserving y μ ν}
  {hR : ∀ s, MeasurePreserving (R s) ν ν} {hY : Y ≤ mo} {hL : L ≤ mo}
  {hK : K ≤ mo} (G : Graph hx hy hR q hY hL hK)

/-! ## Recoverability of sections of a stationary observable

The square of the approximation error is expanded into scalar graph tests.
The input law need only be proper on the face under consideration. -/

namespace Graph

/-- The output variable is approximable by finite sums of fixed bounded face
tests times bounded tests of the other output nodes. -/
def OutputApprox (a : H μ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (B : ℝ) (e : Fin n → H ν) (t : Fin n → Test S μ),
      (∀ i, Bdd B (e i)) ∧ (∀ i, t i ∈ G.tests) ∧ (∀ i, (t i).bound ≤ B) ∧
      ‖a - ∑ i, weight (t i).obsBound (pull hy (e i))‖ < ε

variable [IsProbabilityMeasure μ]

theorem limit_dist {a : H μ} (ha : AEStronglyMeasurable[K] a μ)
    {n : ℕ} {B : ℝ} {e : Fin n → H ν} {t : Fin n → Test S μ}
    (he : ∀ i, Bdd B (e i)) (ht : ∀ i, t i ∈ G.tests) :
    Tendsto (fun s => ‖a - ∑ i, weight ((t i).oldBound s) (pull hx (Szemeredi.Backward.U (hR s) (e i)))‖)
      q (𝓝 ‖a - ∑ i, weight (t i).obsBound (pull hy (e i))‖) := by
  let F (i : Fin n) (s : S) := weight ((t i).oldBound s) (pull hx (Szemeredi.Backward.U (hR s) (e i)))
  let Z (i : Fin n) := weight (t i).obsBound (pull hy (e i))
  have h₁ : Tendsto (fun s => ⟪a, ∑ i, F i s⟫) q (𝓝 ⟪a, ∑ i, Z i⟫) := by
    simp only [inner_sum]
    exact tendsto_finsetSum _ (fun i _ => G.limit _ (ht i) _ ha _)
  have h₂ : Tendsto (fun s => ‖∑ i, F i s‖ ^ 2) q (𝓝 (‖∑ i, Z i‖ ^ 2)) := by
    simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum]
    exact tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ =>
      G.limit_pair _ _ (ht j) (ht i) (he j) (e i)))
  have h : Tendsto (fun s => ‖a - ∑ i, F i s‖ ^ 2) q (𝓝 (‖a - ∑ i, Z i‖ ^ 2)) := by
    simp only [norm_sub_sq_real]
    exact (tendsto_const_nhds.sub (h₁.const_mul 2)).add h₂
  simpa only [Real.sqrt_sq (norm_nonneg _)] using h.sqrt

/-- Projecting a finite-time approximation against any bounded old weight on
the other nodes gives precisely a backward-recovery approximation. -/
theorem recover_section {hm : m ≤ mx} (hf : Fresh hx hm hY) {a : H μ}
    (ha : AEStronglyMeasurable[K] a μ) (hap : G.OutputApprox a)
    {b : H μ} (hb : AEStronglyMeasurable[Y] b μ) {A : ℝ} (hB : Bdd A b) :
    Recoverable (m := m) hR q (collapse hx (weight hB a)) := by
  intro ε hε
  have hA : 0 ≤ A := by
    obtain ⟨z, hz⟩ := (show ∀ᵐ z ∂μ, ‖b z‖ ≤ A from hB).exists
    exact (norm_nonneg _).trans hz
  have hδ : 0 < ε / (A + 1) := by positivity
  obtain ⟨n, B, e, t, he, ht, hb', herr⟩ := hap _ hδ
  let u (i : Fin n) (s : S) := weight hB ((t i).old s)
  let F (i : Fin n) (s : S) := weight ((t i).oldBound s) (pull hx (Szemeredi.Backward.U (hR s) (e i)))
  let z (i : Fin n) (s : S) := collapse hx (weight hB (F i s))
  refine ⟨n, max B (A * B), e, fun i s => collapse hx (u i s), z,
    fun i => (he i).weaken (le_max_left _ _), ?_, ?_⟩
  · intro i s
    have h₀ : Product (u i s) b ((t i).old s) := weight_prod hB _
    have h₁ := prod_bdd h₀ hB (((t i).oldBound s).weaken (hb' i))
    have h₂ := prod_base h₀ hb (G.other _ (ht i) s)
    have h₃ : Product (F i s) ((t i).old s) (pull hx (Szemeredi.Backward.U (hR s) (e i))) := weight_prod _ _
    exact ⟨collapse_base hx hf h₂, (collapse_bdd hx h₁).weaken (le_max_right _ _),
      collapse_prod hx (prod_assoc h₀ h₃ (weight_prod hB _)) h₁⟩
  · filter_upwards [(G.limit_dist ha he ht).eventually (gt_mem_nhds herr)] with s hs
    have h : ‖a - ∑ i, F i s‖ * (A + 1) < ε :=
      (lt_div_iff₀ (show 0 < A + 1 by positivity)).mp hs
    have hz : (∑ i, z i s) = collapse hx (weight hB (∑ i, F i s)) := by
      rw [map_sum, map_sum]
    rw [hz, ← map_sub, ← map_sub]
    refine (collapse_norm _ _).trans_lt ((weight_norm _ _).trans_lt ?_)
    linarith [norm_nonneg (a - ∑ i, F i s)]

/-- In particular, the section lies in the real recoverable factor on the face. -/
theorem section_factor [IsProbabilityMeasure ν] {hm : m ≤ mx} (hf : Fresh hx hm hY)
    {a : H μ} (ha : AEStronglyMeasurable[K] a μ) (hap : G.OutputApprox a)
    {b : H μ} (hb : AEStronglyMeasurable[Y] b μ) {A : ℝ} (hB : Bdd A b) :
    AEStronglyMeasurable[factor hR q hm] (collapse hx (weight hB a)) ν :=
  mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ) |>.mp
    ((recoverable_iff hR q hm _).mp (G.recover_section hf ha hap hb hB))

end Graph
end Szemeredi.Moments
end
end

/-! ## MomentsApprox -/

section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments

variable {Ω X : Type*} {Y L K : MeasurableSpace Ω} {m C : MeasurableSpace X}
  [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} {x : Ω → X}


variable {S : Type*} {y : Ω → X}
  {R : S → X → X} {q : Ultrafilter S}

variable {hx : MeasurePreserving x μ ν} {hy : MeasurePreserving y μ ν}
  {hR : ∀ s, MeasurePreserving (R s) ν ν} {hY : Y ≤ mo} {hL : L ≤ mo}
  {hK : K ≤ mo} (G : Graph hx hy hR q hY hL hK)

/-! ## Closure properties of graph approximations -/

namespace Graph

theorem approx_term {e : H ν} {B : ℝ} (he : Bdd B e) (t : Test S μ) (ht : t ∈ G.tests) :
    G.OutputApprox (weight t.obsBound (pull hy e)) := by
  intro ε hε
  refine ⟨1, max B t.bound, fun _ => e, fun _ => t, fun _ => he.weaken (le_max_left _ _),
    fun _ => ht, fun _ => le_max_right _ _, ?_⟩
  simpa using hε

theorem approx_add {a b : H μ} (ha : G.OutputApprox a) (hb : G.OutputApprox b) :
    G.OutputApprox (a + b) := by
  intro ε hε
  obtain ⟨n, A, e, t, he, ht, hA, h₁⟩ := ha (ε / 2) (half_pos hε)
  obtain ⟨k, B, f, u, hf, hu, hB, h₂⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨n + k, max A B, Fin.append e f, Fin.append t u, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (m := n) (n := k) ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      exact (he j).weaken (le_max_left _ _)
    · intro j
      rw [Fin.append_right]
      exact (hf j).weaken (le_max_right _ _)
  · intro i
    refine Fin.addCases (m := n) (n := k) ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      exact ht j
    · intro j
      rw [Fin.append_right]
      exact hu j
  · intro i
    refine Fin.addCases (m := n) (n := k) ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      exact (hA j).trans (le_max_left _ _)
    · intro j
      rw [Fin.append_right]
      exact (hB j).trans (le_max_right _ _)
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves ε))

theorem approx_smul (c : ℝ) {a : H μ} (ha : G.OutputApprox a) :
    G.OutputApprox (c • a) := by
  intro ε hε
  obtain ⟨n, B, e, t, he, ht, hB, herr⟩ := ha (ε / (‖c‖ + 1)) (by positivity)
  refine ⟨n, max (‖c‖ * B) B, fun i => c • e i, t, ?_, ht, fun i =>
    (hB i).trans (le_max_right _ _), ?_⟩
  · intro i
    filter_upwards [Lp.coeFn_smul c (e i), he i] with z hz he'
    rw [hz, Pi.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left he' (norm_nonneg _)).trans (le_max_left _ _)
  · simp only [map_smul, ← Finset.smul_sum, ← smul_sub, norm_smul]
    have h := (lt_div_iff₀ (show 0 < ‖c‖ + 1 by positivity)).mp herr
    exact lt_of_le_of_lt (by
      rw [mul_comm _ (‖c‖ + 1), add_mul]
      exact le_add_of_nonneg_right (by positivity) : _ ≤
        ‖a - ∑ i, weight (t i).obsBound (pull hy (e i))‖ * (‖c‖ + 1)) h

theorem approx_closed : IsClosed {a : H μ | G.OutputApprox a} := by
  apply isClosed_of_closure_subset
  intro a h ε hε
  obtain ⟨b, hb, hab⟩ := Metric.mem_closure_iff.mp h (ε / 2) (half_pos hε)
  obtain ⟨n, B, e, t, he, ht, hB, herr⟩ := hb (ε / 2) (half_pos hε)
  refine ⟨n, B, e, t, he, ht, hB, ?_⟩
  rw [dist_eq_norm] at hab
  exact (norm_sub_le_norm_sub_add_norm_sub _ b _).trans_lt
    ((add_lt_add hab herr).trans_eq (add_halves ε))

end Graph
end Szemeredi.Moments
end
end

/-! ## MomentsRect -/

section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments

variable {Ω X : Type*} {Y L K : MeasurableSpace Ω} {m C : MeasurableSpace X}
  [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} {x : Ω → X}


variable {S : Type*} {y : Ω → X}
  {R : S → X → X} {q : Ultrafilter S}

variable {hx : MeasurePreserving x μ ν} {hy : MeasurePreserving y μ ν}
  {hR : ∀ s, MeasurePreserving (R s) ν ν} {hY : Y ≤ mo} {hL : L ≤ mo}
  {hK : K ≤ mo}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-! ## Generating the scalar graph identities from rectangle limits -/

open Set

theorem ind_base {D : Set Ω} (hD : MeasurableSet D)
    (h : MeasurableSet[Y] D) (c : ℝ) : AEStronglyMeasurable[Y] (ind μ hD c) μ :=
  ⟨D.indicator (fun _ => c), stronglyMeasurable_const.indicator h, ind_ae hD _⟩

theorem ind_scale {D : Set Ω} (hD : MeasurableSet D) (c : ℝ) :
    ind μ hD c = c • ind μ hD 1 := by
  apply Lp.ext
  filter_upwards [ind_ae (μ := μ) hD c, ind_ae (μ := μ) hD 1,
    Lp.coeFn_smul c (ind μ hD 1)] with z hz ha hb
  rw [hz, hb, Pi.smul_apply, ha]
  by_cases h : z ∈ D <;> simp [h]

theorem ind_inter {D E : Set Ω} (hd : MeasurableSet D) (he : MeasurableSet E) :
    Product (ind μ (hd.inter he) 1) (ind μ hd 1) (ind μ he 1) := by
  filter_upwards [ind_ae (μ := μ) (hd.inter he) 1, ind_ae (μ := μ) hd 1,
    ind_ae (μ := μ) he 1] with z hz ha hb
  rw [hz, Pi.mul_apply, ha, hb]
  by_cases h : z ∈ D <;> by_cases k : z ∈ E <;> simp [h, k]

theorem pull_ind {E : Set X} (he : MeasurableSet E) :
    pull hx (ind ν he 1) = ind μ (he.preimage hx.measurable) 1 := by
  apply Lp.ext
  filter_upwards [pull_ae hx (ind ν he 1),
    hx.quasiMeasurePreserving.ae_eq_comp (ind_ae (μ := ν) he 1),
    ind_ae (μ := μ) (he.preimage hx.measurable) 1] with z hz ha hb
  rw [hz, ha, hb]
  by_cases h : x z ∈ E <;> simp [h]

theorem weight_ind {D E : Set Ω} (hd : MeasurableSet D) (he : MeasurableSet E)
    {b : H μ} {B : ℝ} (hb : Bdd B b) (h : b = ind μ hd 1) :
    weight hb (ind μ he 1) = ind μ (hd.inter he) 1 := by
  exact prod_unique (weight_prod _ _) (by rw [h]; exact ind_inter _ _)

theorem ind_pair {D E : Set Ω} (hd : MeasurableSet D) (he : MeasurableSet E) :
    ⟪ind μ hd 1, ind μ he 1⟫ = μ.real (D ∩ E) :=
  L2.real_inner_indicatorConstLp_one_indicatorConstLp_one hd he

omit [IsProbabilityMeasure ν] in
theorem separate_of_generator (hL : L ≤ mo) {C : Set (Set Ω)}
    (hgen : L = MeasurableSpace.generateFrom C) (hpi : IsPiSystem C) (hu : univ ∈ C)
    {a b : H μ} (ht : ∀ E ∈ C, ∃ he : MeasurableSet E, ⟪a, ind μ he 1⟫ = ⟪b, ind μ he 1⟫) :
    Q hL a = Q hL b := by
  have hi := (Lp.memLp (a-b)).integrable one_le_two
  have h₀ (E) (hE : E ∈ C) : (∫ z in E, (a-b : H μ) z ∂μ) = 0 := by
    obtain ⟨he, h⟩ := ht E hE
    have hk : ⟪ind μ he 1, a-b⟫ = ∫ z in E, (a-b : H μ) z ∂μ :=
      L2.inner_indicatorConstLp_one he (measure_ne_top _ _) _
    rw [← hk, real_inner_comm, inner_sub_left, h, sub_self]
  have hall := Seeds.extend_zero hL hgen hpi hi (by simpa using h₀ _ hu) h₀
  have heq : (0 : Ω → ℝ) =ᵐ[μ] μ[⇑(a-b : H μ)|L] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq hL hi (fun _ _ _ => integrableOn_zero)
    · intro E hE _
      rw [hall E hE]; simp
    · exact aestronglyMeasurable_zero
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact Lp.ext ((Q_ae hL (a-b)).trans (heq.symm.trans (Lp.coeFn_zero ℝ 2 μ).symm))

omit [IsProbabilityMeasure ν] in
theorem subspace_weak (hK : K ≤ mo) {u : S → H μ} {v : H μ}
    {C : ℝ} (hc : 0 < C) (hu : ∀ s, ‖u s‖ ≤ C) (hv : ‖v‖ ≤ C)
    (h : ∀ D : Set Ω, ∀ hd : MeasurableSet[K] D,
      Tendsto (fun s => ⟪ind μ (hK _ hd) 1, u s⟫) q (𝓝 ⟪ind μ (hK _ hd) 1, v⟫))
    {a : H μ} (ha : AEStronglyMeasurable[K] a μ) :
    Tendsto (fun s => ⟪a, u s⟫) q (𝓝 ⟪a, v⟫) := by
  refine Lp.induction_stronglyMeasurable hK (by simp)
    (fun a : H μ => Tendsto (fun s => ⟪a, u s⟫) q (𝓝 ⟪a, v⟫))
    ?_ ?_ ?_ a ha
  · intro c D hD _
    rw [Lp.simpleFunc.coe_indicatorConst]
    change Tendsto (fun s => ⟪ind μ (hK _ hD) c, u s⟫) q (𝓝 ⟪ind μ (hK _ hD) c, v⟫)
    simp only [ind_scale _ c, real_inner_smul_left]
    exact tendsto_const_nhds.mul (h D hD)
  · intro f g hf hg _ _ _ ha hb
    simp only [inner_add_left]
    exact ha.add hb
  · exact (Szemeredi.Graph.closed_weak_test (L := (q : Filter S)) hc hu hv).preimage
      continuous_subtype_val

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem dual_weight {a b : H μ} {B : ℝ} (hb : Bdd B b) (e : H ν) :
    ⟪a, weight hb (pull hx e)⟫ = ⟪e, collapse hx (weight hb a)⟫ := by
  rw [real_inner_comm _ e, inner_collapse, inner_prod (weight_prod _ _) (weight_prod _ _)]

theorem limit_of_indicators (hK : K ≤ mo) (t : Test S μ) (hb : t.bound ≤ 1)
    (h : ∀ D : Set Ω, ∀ hd : MeasurableSet[K] D, ∀ E : Set X, ∀ he : MeasurableSet E,
      Tendsto (fun s => ⟪ind μ (hK _ hd) 1, weight (t.oldBound s)
        (pull hx (Szemeredi.Backward.U (hR s) (ind ν he 1)))⟫) q
        (𝓝 ⟪ind μ (hK _ hd) 1, weight t.obsBound (pull hy (ind ν he 1))⟫))
    {a : H μ} (ha : AEStronglyMeasurable[K] a μ) (e : H ν) :
    Tendsto (fun s => ⟪a, weight (t.oldBound s) (pull hx (Szemeredi.Backward.U (hR s) e))⟫) q
      (𝓝 ⟪a, weight t.obsBound (pull hy e)⟫) := by
  have bound {z : H μ} (hz : Bdd t.bound z) (v : H μ) :
      ‖weight hz v‖ ≤ ‖v‖ :=
    (weight_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hb)
  have left (E : Set X) (he : MeasurableSet E) :
      Tendsto (fun s => ⟪a, weight (t.oldBound s) (pull hx (Szemeredi.Backward.U (hR s) (ind ν he 1)))⟫) q
        (𝓝 ⟪a, weight t.obsBound (pull hy (ind ν he 1))⟫) := by
    refine subspace_weak hK (C := ‖ind ν he 1‖ + 1) (by positivity) ?_ ?_
      (fun D hd => h D hd E he) ha
    · intro s
      refine (bound _ _).trans ?_
      rw [(pull hx).norm_map, (Szemeredi.Backward.U (hR s)).norm_map]
      exact le_add_of_nonneg_right zero_le_one
    · refine (bound _ _).trans ?_
      rw [(pull hy).norm_map]
      exact le_add_of_nonneg_right zero_le_one
  let f (s : S) := collapse (hR s) (collapse hx (weight (t.oldBound s) a))
  let g := collapse hy (weight t.obsBound a)
  have aux (v : H ν) (s : S) : ⟪a, weight (t.oldBound s) (pull hx (Szemeredi.Backward.U (hR s) v))⟫ =
      ⟪v, f s⟫ := by
    rw [dual_weight, real_inner_comm _ v, real_inner_comm _ (Szemeredi.Backward.U (hR s) v)]
    exact (inner_collapse (hR s) _ v).symm
  simp only [aux, dual_weight] at left ⊢
  refine Szemeredi.Graph.all_generator.weak (μ := (⟨ν, inferInstance⟩ : ProbabilityMeasure X))
    (f := f) (g := g) (c := ‖a‖ + 1) (by positivity) ?_ ?_ left e
  · intro s
    exact (collapse_norm _ _).trans ((collapse_norm _ _).trans
      ((bound _ _).trans (le_add_of_nonneg_right zero_le_one)))
  · exact (collapse_norm _ _).trans ((bound _ _).trans (le_add_of_nonneg_right zero_le_one))

end Szemeredi.Moments
end
end

/-! ## MomentsBoxes -/

section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward Set
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments.Grid
open Szemeredi.Graph (Cell FaceAction box)

variable {Ω J X S : Type*} [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {j : J}

/-! ## Finite grids with a distinguished node

Coordinates carry entire faces. The σ-fields below keep the old variables
or both old and new variables at all nodes other than j. -/

structure Box (j : J) (X : Type*) [MeasurableSpace X] where
  val : J → Set X
  meas : ∀ i, MeasurableSet (val i)
  skip : val j = univ

namespace Box

def full (j : J) (X : Type*) [MeasurableSpace X] : Box j X :=
  ⟨fun _ => univ, fun _ => MeasurableSet.univ, rfl⟩

def inter (a b : Box j X) : Box j X :=
  ⟨fun i => a.val i ∩ b.val i, fun i => (a.meas i).inter (b.meas i),
    by simp [a.skip, b.skip]⟩

def shift [Semigroup S] (D : FaceAction S J X) (s : S) (a : Box j X) : Box j X :=
  ⟨fun i => D.act s i ⁻¹' a.val i, fun i => (a.meas i).preimage (D.mp s i).measurable,
    by simp [a.skip]⟩

theorem full_box : box (full j X).val = univ := by
  ext
  simp [box, full]

theorem inter_box (a b : Box j X) : box (a.inter b).val = box a.val ∩ box b.val := by
  ext
  simp [box, inter, forall_and]

theorem mem_boxes (a : Box j X) : box a.val ∈ Szemeredi.Graph.boxes J X :=
  ⟨a.val, a.meas, rfl⟩

theorem measurable [Fintype J] (a : Box j X) : MeasurableSet (box a.val) :=
  Szemeredi.Graph.boxes_gen.meas a.mem_boxes

end Box

abbrev Pair (J X : Type*) := Cell J X × Cell J X

def old (z : Ω → Pair J X) (a : Box j X) : Set Ω :=
  (Prod.fst ∘ z) ⁻¹' box a.val

def both (z : Ω → Pair J X) (a b : Box j X) : Set Ω :=
  old z a ∩ (Prod.snd ∘ z) ⁻¹' box b.val

def pairSets (z : Ω → Pair J X) (j : J) : Set (Set Ω) :=
  {E | ∃ a b : Box j X, E = both z a b}

@[instance_reducible] def oldOthers (z : Ω → Pair J X) (j : J) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom (Set.range (fun a : Box j X => old z a))

@[instance_reducible] def bothOthers (z : Ω → Pair J X) (j : J) : MeasurableSpace Ω :=
  MeasurableSpace.generateFrom (pairSets z j)

@[instance_reducible] def inputs (z : Ω → Pair J X) : MeasurableSpace Ω :=
  MeasurableSpace.comap (Prod.fst ∘ z) inferInstance

def oldAt (z : Ω → Pair J X) (j : J) (t : Ω) := (z t).1 j

def newAt (z : Ω → Pair J X) (j : J) (t : Ω) := (z t).2 j

variable {z : Ω → Pair J X}

omit mo in
theorem old_meas (a : Box j X) : MeasurableSet[oldOthers z j] (old z a) :=
  MeasurableSpace.measurableSet_generateFrom ⟨a, rfl⟩

omit mo in
theorem both_meas (a b : Box j X) : MeasurableSet[bothOthers z j] (both z a b) :=
  MeasurableSpace.measurableSet_generateFrom ⟨a, b, rfl⟩

omit mo in
theorem old_both : oldOthers z j ≤ bothOthers z j := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨a, rfl⟩
  simpa only [both, Box.full_box, preimage_univ, inter_univ] using
    (both_meas (z := z) a (Box.full j X))

omit mo in
theorem oldAt_le : mx.comap (oldAt z j) ≤ inputs z :=
  MeasurableSpace.comap_le_comap_of_eq_comp _ (measurable_pi_apply j) rfl

omit mo in
theorem both_inter (a b c d : Box j X) :
    both z (a.inter c) (b.inter d) = both z a b ∩ both z c d := by
  simp only [both, old, Box.inter_box, preimage_inter]
  exact inter_inter_inter_comm _ _ _ _

omit mo in
theorem pair_pi : IsPiSystem (pairSets z j) := by
  rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ _
  exact ⟨a.inter c, b.inter d, (both_inter _ _ _ _).symm⟩

omit mo in
theorem pair_univ : univ ∈ pairSets z j :=
  ⟨Box.full j X, Box.full j X, by simp [both, old, Box.full_box]⟩

variable [Fintype J]

omit mo in
theorem old_inputs : oldOthers z j ≤ inputs z := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨a, rfl⟩
  exact ⟨_, a.measurable, rfl⟩

omit [Fintype J] in
theorem inputs_le (hz : Measurable z) : inputs z ≤ mo :=
  (measurable_fst.comp hz).comap_le

theorem old_le (hz : Measurable z) : oldOthers z j ≤ mo :=
  old_inputs.trans (inputs_le hz)

theorem both_le (hz : Measurable z) : bothOthers z j ≤ mo := by
  apply MeasurableSpace.generateFrom_le
  rintro _ ⟨a, b, rfl⟩
  exact (a.measurable.preimage (measurable_fst.comp hz)).inter
    (b.measurable.preimage (measurable_snd.comp hz))


variable [Semigroup S] (D : FaceAction S J X)

def atTime (z : Ω → Pair J X) (s : S) (a b : Box j X) : Set Ω :=
  old z (a.inter (b.shift D s))

omit mo [Fintype J] in
theorem atTime_meas (a b : Box j X) (s : S) :
    MeasurableSet[oldOthers z j] (atTime D z s a b) :=
  old_meas _

omit mo [Fintype J] in
theorem atTime_inter (a b c d : Box j X) (s : S) :
    atTime D z s (a.inter c) (b.inter d) = atTime D z s a b ∩ atTime D z s c d := by
  ext t
  simp only [atTime, old, mem_preimage, box, mem_ofPred_eq, Box.inter, Box.shift,
    mem_inter_iff, forall_and]
  tauto

variable (μ) [IsProbabilityMeasure μ] (hz : Measurable z)

def tag (a b : Box j X) : Test S μ where
  bound := 1
  old s := ind μ (old_le hz _ (atTime_meas D a b s)) 1
  obs := ind μ (both_le hz _ (both_meas a b)) 1
  oldBound s := by simpa only [norm_one] using
    (ind_bdd (μ := μ) (old_le hz _ (atTime_meas D a b s)) 1)
  obsBound := by simpa only [norm_one] using
    (ind_bdd (μ := μ) (both_le hz _ (both_meas a b)) 1)

omit [Fintype J] [IsProbabilityMeasure μ] [Semigroup S] in
theorem test_eq {a b : Test S μ} (h : a.bound = b.bound)
    (hu : a.old = b.old) (hv : a.obs = b.obs) : a = b := by
  cases a
  cases b
  simp_all

omit [Fintype J] [Semigroup S] in
theorem ind_congr {A B : Set Ω} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (h : A = B) : ind μ ha 1 = ind μ hb 1 := by
  subst B
  rfl

theorem tag_times (a b c d : Box j X) :
    (tag μ D hz a b).times (tag μ D hz c d) = tag μ D hz (a.inter c) (b.inter d) := by
  apply test_eq
  · simp [Test.times, tag]
  · funext s
    refine (prod_unique (Test.old_times _ _ s)
      (ind_inter (old_le hz _ (atTime_meas D a b s))
        (old_le hz _ (atTime_meas D c d s)))).trans ?_
    exact ind_congr μ _ (old_le hz _ (atTime_meas D (a.inter c) (b.inter d) s))
      (atTime_inter D a b c d s).symm
  · refine (prod_unique (Test.obs_times _ _)
      (ind_inter (both_le hz _ (both_meas a b)) (both_le hz _ (both_meas c d)))).trans ?_
    exact ind_congr μ _ (both_le hz _ (both_meas (a.inter c) (b.inter d)))
      (both_inter a b c d).symm

def family (j : J) : Set (Test S μ) := {t | ∃ a b : Box j X, t = tag μ D hz a b}

theorem family_separate (a b : H μ)
    (h : ∀ t ∈ family μ D hz j, ⟪a, t.obs⟫ = ⟪b, t.obs⟫) :
    Q (both_le (j := j) hz) a = Q (both_le (j := j) hz) b := by
  refine separate_of_generator _ rfl pair_pi pair_univ ?_
  rintro _ ⟨c, d, rfl⟩
  exact ⟨both_le hz _ (both_meas c d), h (tag μ D hz c d) ⟨c, d, rfl⟩⟩

end Szemeredi.Moments.Grid
end
end

/-! ## MomentsConcrete -/

section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward Set TopologicalSpace
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments.Grid
open Szemeredi.Graph (Cell FaceAction box)

variable {Ω J X S : Type*} [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {j : J}

variable [Fintype J] [Semigroup S] [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X]
  {D : FaceAction S J X} {ν : ProbabilityMeasure (Cell J X)}
  {q : Ultrafilter S} {z : Ω → Pair J X}
  (hd : D.consistent ν)
  (hz : MeasurePreserving z μ (Szemeredi.Graph.limit q (D.motion.graph ν) : Measure (Pair J X)))

/-! ## Actual graph limits give the scalar graph used in elimination
We allow extensions of the joint graph by auxiliary randomness for redraws. -/

include hz in
theorem input_mp : MeasurePreserving (Prod.fst ∘ z) μ (ν : Measure (Cell J X)) :=
  (Szemeredi.Graph.limit_fixed q continuous_fst (D.motion.input ν)).comp hz

include hd hz in
theorem old_mp (j : J) : MeasurePreserving (oldAt z j) μ (D.marg j : Measure X) :=
  (hd j).comp (input_mp hz)

include hd hz in
theorem new_mp (j : J) : MeasurePreserving (newAt z j) μ (D.marg j : Measure X) :=
  (Szemeredi.Graph.limit_fixed q ((continuous_apply j).comp continuous_snd)
    (D.graph_mp hd j)).comp hz

include hd hz in
theorem rectangle_limit (a b : Box j X) {A : Set Ω} (ha : MeasurableSet[inputs z] A)
    {B : Set X} (hb : MeasurableSet B) :
    Tendsto (fun s => μ.real (A ∩ (atTime D z s a b ∩ (oldAt z j ⁻¹' (D.act s j ⁻¹' B)))))
      q (𝓝 (μ.real (A ∩ (both z a b ∩ (newAt z j ⁻¹' B))))) := by
  obtain ⟨E, he, rfl⟩ := ha
  have h₁ := Szemeredi.Graph.Test.marginal continuous_fst (D.motion.input ν) he
  have h₂ := (Szemeredi.Graph.Test.marginal continuous_fst (D.motion.input ν) a.measurable).inter
    (D.proper hd _ b.mem_boxes)
  have h₃ := Szemeredi.Graph.Test.marginal ((continuous_apply j).comp continuous_snd)
    (D.graph_mp hd j) hb
  let F : Set (Pair J X) := Prod.fst ⁻¹' E ∩
    (both (id : Pair J X → Pair J X) a b ∩ (newAt id j ⁻¹' B))
  have hF : Szemeredi.Graph.Test (D.motion.graph ν) F := h₁.inter (h₂.inter h₃)
  have hlim := hF.tendsto (Szemeredi.Graph.limit_tendsto q (D.motion.graph ν))
  change Tendsto _ _ (𝓝 (μ.real (z ⁻¹' F)))
  rw [hz.measureReal_preimage hF.measurable.nullMeasurableSet]
  apply hlim.congr'
  refine Eventually.of_forall fun s => ?_
  let G : Set (Cell J X) := (fun x => (x, D.motion.act s x)) ⁻¹' F
  have hg : MeasurableSet G := hF.measurable.preimage (D.motion.mp ν s).measurable
  have heq : (Prod.fst ∘ z) ⁻¹' G =
      (Prod.fst ∘ z) ⁻¹' E ∩ (atTime D z s a b ∩ oldAt z j ⁻¹' (D.act s j ⁻¹' B)) := by
    ext t
    simp only [G, F, both, newAt, oldAt, old, atTime, mem_preimage, mem_inter_iff,
      id_eq, Function.comp_apply, Box.inter_box]
    rfl
  dsimp only
  rw [← heq, (input_mp hz).measureReal_preimage hg.nullMeasurableSet]
  exact ((D.motion.mp ν s).measureReal_preimage hF.measurable.nullMeasurableSet).symm

variable [IsProbabilityMeasure μ]

set_option maxHeartbeats 1000000 in
theorem scalar_limit (a b : Box j X) {f : H μ} (hf : AEStronglyMeasurable[inputs z] f μ)
    (e : H (D.marg j : Measure X)) :
    Tendsto (fun s => ⟪f, weight ((tag μ D hz.measurable a b).oldBound s)
      (pull (old_mp hd hz j) (Szemeredi.Backward.U (D.mp s j) e))⟫) q
      (𝓝 ⟪f, weight (tag μ D hz.measurable a b).obsBound (pull (new_mp hd hz j) e)⟫) := by
  refine limit_of_indicators (hR := fun s => D.mp s j) (inputs_le hz.measurable)
    (tag μ D hz.measurable a b) le_rfl ?_ hf e
  intro A ha B hb
  have ho (s : S) : Szemeredi.Backward.U (D.mp s j) (ind _ hb 1) = ind _ (hb.preimage (D.mp s j).measurable) 1 :=
    pull_ind (hx := D.mp s j) hb
  have h₁ (s : S) : (tag μ D hz.measurable a b).old s =
      ind μ (old_le hz.measurable _ (atTime_meas D a b s)) 1 := rfl
  have h₂ : (tag μ D hz.measurable a b).obs =
      ind μ (both_le hz.measurable _ (both_meas a b)) 1 := rfl
  simp only [ho, pull_ind, weight_ind _ _ _ (h₁ _), weight_ind _ _ _ h₂, ind_pair]
  exact rectangle_limit hd hz a b ha hb

/-- An arbitrary auxiliary extension of the actual finite graph law supplies all
the scalar identities needed at the selected node. -/
def data (j : J) :
    Graph (old_mp hd hz j) (new_mp hd hz j) (fun s => D.mp s j) q
      (old_le (j := j) hz.measurable) (both_le (j := j) hz.measurable)
      (inputs_le hz.measurable) where
  oldLe := old_inputs
  faceLe := oldAt_le
  retain := old_both
  tests := family μ D hz.measurable j
  closed := by
    rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩
    exact ⟨a.inter c, b.inter d, tag_times μ D hz.measurable a b c d⟩
  other := by
    rintro _ ⟨a, b, rfl⟩ s
    exact ind_base (old_le hz.measurable _ (atTime_meas D a b s)) (atTime_meas D a b s) 1
  obs := by
    rintro _ ⟨a, b, rfl⟩
    exact ind_base (both_le hz.measurable _ (both_meas a b)) (both_meas a b) 1
  separate := family_separate μ D hz.measurable
  limit := by
    rintro _ ⟨a, b, rfl⟩ _ hf e
    exact scalar_limit hd hz a b hf e

end Szemeredi.Moments.Grid
end
end

/-! ## MomentsSample -/

section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments

variable {Ω X : Type*} {Y L K : MeasurableSpace Ω} {m C : MeasurableSpace X}
  [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} {x : Ω → X}

/-! ## A fresh node against arbitrary functions of the remaining nodes

Realize the conditional law by a sampler with an independent seed. Agreement
of the conditional expectations for individual face indicators determines
the entire joint law on every event of the conditioning σ-field. -/

variable {W T P : Type*} [MeasurableSpace W] [MeasurableSpace T] [MeasurableSpace P]
  {p : Ω → P} {w : Ω → W} {sample : P × T → X} {τ : Measure T}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure τ]

def seeded (w : Ω → W) (p : Ω → P) (sample : P × T → X) (z : Ω × T) : W × X :=
  (w z.1, sample (p z.1, z.2))

theorem seeded_meas (hw : Measurable w) (hp : Measurable p) (hs : Measurable sample) :
    Measurable (seeded w p sample) :=
  (hw.comp measurable_fst).prodMk (hs.comp ((hp.comp measurable_fst).prodMk measurable_snd))

omit [MeasurableSpace W] in
theorem indicator_bound {A : Set W} (w : W) : ‖A.indicator (1 : W → ℝ) w‖ ≤ 1 := by
  rw [Set.indicator]
  split <;> simp

omit mx [MeasurableSpace W] in
theorem rectangle_indicator (A : Set W) (B : Set X) (w : W) (x : X) :
    (A ×ˢ B).indicator (1 : W × X → ℝ) (w, x) =
      A.indicator (fun _ => B.indicator (1 : X → ℝ) x) w := by
  by_cases hw : w ∈ A <;> by_cases hx : x ∈ B <;> simp [hw, hx]

def sampledMean (τ : Measure T) (w : Ω → W) (p : Ω → P)
    (sample : P × T → X) (f : W × X → ℝ) (z : Ω) : ℝ :=
  ∫ t, f (w z, sample (p z, t)) ∂τ

omit mo in
theorem sampled_meas (hw : Measurable[L] w) (hp : Measurable[L] p)
    (hs : Measurable sample) {f : W × X → ℝ} (hf : Measurable f) :
    StronglyMeasurable[L] (sampledMean τ w p sample f) := by
  let _ : MeasurableSpace Ω := L
  exact (hf.comp (seeded_meas hw hp hs)).stronglyMeasurable.integral_prod_right'

/-- Equality against indicators of the new face alone. -/
def Samples (μ : Measure Ω) (τ : Measure T) (x : Ω → X) (p : Ω → P) (sample : P × T → X) :
    Prop :=
  ∀ B : Set X, MeasurableSet B →
    μ[(fun z => B.indicator (1 : X → ℝ) (x z)) | L] =ᵐ[μ]
      fun z => ∫ t, B.indicator (1 : X → ℝ) (sample (p z, t)) ∂τ

theorem sampled_law (hL : L ≤ mo) (hx : Measurable x) (hw : Measurable[L] w)
    (hp : Measurable[L] p) (hs : Measurable sample)
    (h : Samples (L := L) μ τ x p sample) {E : Set Ω} (hE : MeasurableSet[L] E) :
    (μ.restrict E).map (fun z => (w z, x z)) =
      ((μ.restrict E).prod τ).map (seeded w p sample) := by
  have hw' := hw.mono hL le_rfl
  have hseed := seeded_meas hw' (hp.mono hL le_rfl) hs
  apply Measure.ext_prod
  intro A B ha hb
  let F := (A ×ˢ B).indicator (1 : W × X → ℝ)
  have hF : Measurable F := measurable_const.indicator (ha.prod hb)
  have hreal : ((μ.restrict E).map (fun z => (w z, x z))).real (A ×ˢ B) =
      (((μ.restrict E).prod τ).map (seeded w p sample)).real (A ×ˢ B) := by
    rw [← integral_indicator_one (ha.prod hb), ← integral_indicator_one (ha.prod hb),
      integral_map (hw'.prodMk hx).aemeasurable hF.aestronglyMeasurable,
      integral_map hseed.aemeasurable hF.aestronglyMeasurable,
      integral_prod (fun z => F (seeded w p sample z)) (Integrable.of_bound (hF.comp hseed).aestronglyMeasurable 1
        (Eventually.of_forall fun _ => indicator_bound _))]
    let g (z : Ω) := B.indicator (1 : X → ℝ) (x z)
    let k (z : Ω) := ∫ t, B.indicator (1 : X → ℝ) (sample (p z, t)) ∂τ
    have h₁ (z : Ω) : F (w z, x z) = (w ⁻¹' A).indicator g z := by
      rw [show F _ = _ from rectangle_indicator A B (w z) (x z)]
      by_cases hz : w z ∈ A <;> simp [hz, g]
    have h₂ (z : Ω) : (∫ t, F (seeded w p sample (z, t)) ∂τ) =
        (w ⁻¹' A).indicator k z := by
      by_cases hz : w z ∈ A <;> simp [F, seeded, rectangle_indicator, hz, k]
    change (∫ z in E, F (w z, x z) ∂μ) =
      ∫ z in E, (∫ t, F (seeded w p sample (z, t)) ∂τ) ∂μ
    simp_rw [h₁, h₂]
    rw [setIntegral_indicator (hw' ha), setIntegral_indicator (hw' ha)]
    have hg : Integrable g μ :=
      Integrable.of_bound ((measurable_const.indicator hb).comp hx).aestronglyMeasurable 1
        (Eventually.of_forall fun _ => indicator_bound _)
    rw [← setIntegral_condExp hL hg (hE.inter (hw ha))]
    exact setIntegral_congr_ae (hL _ (hE.inter (hw ha)))
      ((h B hb).mono fun _ hz _ => hz)
  simp only [measureReal_def] at hreal
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans
    ((congrArg ENNReal.ofReal hreal).trans (ENNReal.ofReal_toReal (measure_ne_top _ _)))

/-- A fresh node can be integrated against any fixed bounded joint test,
including tests involving arbitrary remaining-node observations. -/
theorem sampled_condExp (hL : L ≤ mo) (hx : Measurable x) (hw : Measurable[L] w)
    (hp : Measurable[L] p) (hs : Measurable sample)
    (h : Samples (L := L) μ τ x p sample)
    {f : W × X → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ u, ‖f u‖ ≤ B) :
    μ[(fun z => f (w z, x z)) | L] =ᵐ[μ] sampledMean τ w p sample f := by
  have hw' := hw.mono hL le_rfl
  have hseed := seeded_meas hw' (hp.mono hL le_rfl) hs
  have hi (ρ : Measure Ω) [IsFiniteMeasure ρ] :
      Integrable (fun z => f (seeded w p sample z)) (ρ.prod τ) :=
    Integrable.of_bound (hf.comp hseed).aestronglyMeasurable B
      (Eventually.of_forall fun _ => hB _)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hL
    (Integrable.of_bound (hf.comp (hw'.prodMk hx)).aestronglyMeasurable B
      (Eventually.of_forall fun _ => hB _))
    (fun _ _ _ => (hi μ).integral_prod_left.integrableOn) ?_
    (sampled_meas hw hp hs hf).aestronglyMeasurable
  intro E hE _
  change (∫ z in E, ∫ t, f (seeded w p sample (z, t)) ∂τ ∂μ) = _
  rw [← integral_prod _ (hi (μ.restrict E)),
    ← integral_map hseed.aemeasurable hf.aestronglyMeasurable,
    ← sampled_law hL hx hw hp hs h hE,
    integral_map (hw'.prodMk hx).aemeasurable hf.aestronglyMeasurable]


/-- The sampler uses the prescribed conditional law over the parent field.
No regularity assumption on the remaining-node marginal occurs here. -/
def Sampler (ν : Measure X) (τ : Measure T) (parent : X → P) (sample : P × T → X) : Prop :=
  ∀ B : Set X, MeasurableSet B →
    ν[B.indicator (1 : X → ℝ) | m] =ᵐ[ν]
      fun z => ∫ t, B.indicator (1 : X → ℝ) (sample (parent z, t)) ∂τ

variable [IsProbabilityMeasure ν]

omit [MeasurableSpace P] [IsProbabilityMeasure τ] in
theorem samples_of_projection (hL : L ≤ mo) (hm : m ≤ mx)
    {y : Ω → X} (hx : MeasurePreserving x μ ν) (hy : MeasurePreserving y μ ν)
    {parent : X → P} (hk : Sampler (m := m) ν τ parent sample)
    (h : ∀ a : H ν, Q hL (pull hx a) = pull hy (Q hm a)) :
    Samples (L := L) μ τ x (parent ∘ y) sample := by
  intro B hb
  let a := ind ν hb 1
  have ha : (a : X → ℝ) =ᵐ[ν] B.indicator (1 : X → ℝ) := ind_ae hb _
  have h₁ := (pull_ae hx a).trans (hx.quasiMeasurePreserving.ae_eq_comp ha)
  have h₂ := (Q_ae hm a).trans ((condExp_congr_ae ha).trans (hk B hb))
  have h₃ := (condExp_congr_ae (m := L) h₁).symm.trans (Q_ae hL (pull hx a)).symm
  rw [h] at h₃
  exact h₃.trans ((pull_ae hy _).trans (hy.quasiMeasurePreserving.ae_eq_comp h₂))

end Szemeredi.Moments
end
end

/-! ## MomentsMeasurable -/

section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments

variable {Ω X : Type*} {Y L K : MeasurableSpace Ω} {m C : MeasurableSpace X}
  [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} {x : Ω → X}

/-! ## Measurability after integrating out the other coordinates

Project only the entire-face factors of a finite approximation. The section
criterion and freshness imply that this operation cannot increase the L² error.
This proves measurability for the join of the other coordinates and the recoverable
factor, with no assumption of a density for the full joint distribution. -/

variable {hx : MeasurePreserving x μ ν} {hm : m ≤ mx} {hY : Y ≤ mo}

/-- Every section against bounded tests of the other nodes is measurable
in the subfactor C of the face. -/
def Sections (hx : MeasurePreserving x μ ν) (a : H μ) : Prop :=
  ∀ b : H μ, AEStronglyMeasurable[Y] b μ → ∀ B : ℝ, ∀ hB : Bdd B b,
    AEStronglyMeasurable[C] (collapse hx (weight hB a)) ν

theorem sum_base {n : ℕ} {a : Fin n → H μ}
    (h : ∀ i, AEStronglyMeasurable[Y] (a i) μ) :
    AEStronglyMeasurable[Y] (∑ i, a i : H μ) μ :=
  mem_lpMeas_iff_aestronglyMeasurable (𝕜 := ℝ) |>.mp
    ((lpMeas ℝ ℝ Y 2 μ).sum_mem (fun i _ =>
      mem_lpMeas_iff_aestronglyMeasurable.mpr (h i)))

theorem Sections.sum {n : ℕ} {a : Fin n → H μ}
    (h : ∀ i, Sections (Y := Y) (C := C) hx (a i)) :
    Sections (Y := Y) (C := C) hx (∑ i, a i) := by
  intro b hb B hB
  rw [map_sum, map_sum]
  exact sum_base fun i => h i b hb B hB

theorem Sections.test {a : H μ} (h : Sections (Y := Y) (C := C) hx a)
    (hC : C ≤ mx) {b : H μ} (hb : AEStronglyMeasurable[Y] b μ)
    {B : ℝ} (hB : Bdd B b) (e : H ν) :
    ⟪a, weight hB (pull hx e)⟫ = ⟪a, weight hB (pull hx (Q hC e))⟫ := by
  rw [← inner_prod (weight_prod hB a) (weight_prod hB _),
    ← inner_prod (weight_prod hB a) (weight_prod hB _), ← inner_collapse hx,
    ← inner_collapse hx, ← innerQ, Q_fix hC (h b hb B hB)]

variable [IsProbabilityMeasure μ]

theorem sections_product (hf : Fresh hx hm hY) (hmC : m ≤ C) {b : H μ}
    (hb : AEStronglyMeasurable[Y] b μ) {B : ℝ} (hB : Bdd B b)
    {e : H ν} (he : AEStronglyMeasurable[C] e ν) :
    Sections (Y := Y) (C := C) hx (weight hB (pull hx e)) := by
  intro c hc D hD
  have hbc := weight_prod hD b
  have hp := prod_assoc hbc (weight_prod hB (pull hx e)) (weight_prod hD _)
  have hk := collapse_prod hx hp (prod_bdd hbc hD hB)
  exact prod_base hk ((collapse_base hx hf (prod_base hbc hc hb)).mono hmC) he

theorem section_projection (hf : Fresh hx hm hY) (hmC : m ≤ C)
    (hC : C ≤ mx) {a : H μ} (h : Sections (Y := Y) (C := C) hx a)
    {n : ℕ} {b : Fin n → H μ} {B : Fin n → ℝ} (hb : ∀ i, AEStronglyMeasurable[Y] (b i) μ)
    (hB : ∀ i, Bdd (B i) (b i)) (e : Fin n → H ν) :
    ‖a - ∑ i, weight (hB i) (pull hx (Q hC (e i)))‖ ≤
      ‖a - ∑ i, weight (hB i) (pull hx (e i))‖ := by
  let u := ∑ i, weight (hB i) (pull hx (e i))
  let v := ∑ i, weight (hB i) (pull hx (Q hC (e i)))
  have hv : Sections (Y := Y) (C := C) hx v :=
    Sections.sum fun i => sections_product hf hmC (hb i) (hB i) (Q_base hC (e i))
  have heq (t : H μ) (ht : Sections (Y := Y) (C := C) hx t) :
      ⟪t, u⟫ = ⟪t, v⟫ := by
    simp only [u, v, inner_sum]
    exact Finset.sum_congr rfl fun i _ => ht.test hC (hb i) (hB i) (e i)
  have he : ⟪a - v, a - u⟫ = ‖a - v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_right, inner_sub_right (x := a - v) (y := a)
      (z := v), inner_sub_left a v u, inner_sub_left a v v, heq a h, heq v hv]
  have hi := real_inner_le_norm (a - v) (a - u)
  rw [he, sq] at hi
  by_cases h0 : ‖a - v‖ = 0
  · exact h0.le.trans (norm_nonneg _)
  exact le_of_mul_le_mul_left hi (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))


variable {S : Type*} {y : Ω → X}
  {R : S → X → X} {q : Ultrafilter S}

variable {hy : MeasurePreserving y μ ν}
  {hR : ∀ s, MeasurePreserving (R s) ν ν} {hL : L ≤ mo}
  {hK : K ≤ mo} (G : Graph hx hy hR q hY hL hK)


namespace Graph

theorem measurable_remaining [IsProbabilityMeasure ν] (hf : Fresh hx hm hY)
    {a : H μ} (ha : AEStronglyMeasurable[K] a μ) (hap : G.OutputApprox a) :
    AEStronglyMeasurable[Y ⊔ (factor hR q hm).comap x] a μ := by
  have hc : factor hR q hm ≤ mx := factor_le hR q hm
  have hjoin : Y ⊔ (factor hR q hm).comap x ≤ mo :=
    sup_le hY ((MeasurableSpace.comap_mono hc).trans hx.measurable.comap_le)
  have hs : Sections (Y := Y) (C := factor hR q hm) hx a :=
    fun _ hb _ hB => G.section_factor hf ha hap hb hB
  suffices a ∈ closure {v : H μ | AEStronglyMeasurable[Y ⊔ (factor hR q hm).comap x] v μ} by
    rwa [(isClosed_aestronglyMeasurable hjoin).closure_eq] at this
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n, B, e, t, he, ht, _, herr⟩ := hap ε hε
  obtain ⟨s, hs'⟩ := ((G.limit_dist ha he ht).eventually (gt_mem_nhds herr)).exists
  refine ⟨∑ i, weight ((t i).oldBound s) (pull hx (Q hc (Szemeredi.Backward.U (hR s) (e i)))), ?_, ?_⟩
  · exact sum_base fun i => prod_base (weight_prod _ _)
      ((G.other _ (ht i) s).mono le_sup_left)
      ((pull_sub hx (Q_base hc _)).mono le_sup_right)
  · rw [dist_eq_norm]
    exact (section_projection hf (base_le_factor hR q hm) hc hs
      (fun i => G.other _ (ht i) s) (fun i => (t i).oldBound s)
      (fun i => Szemeredi.Backward.U (hR s) (e i))).trans_lt hs'

end Graph
end Szemeredi.Moments
end
end

/-! ## MomentsRedraw -/

section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments

variable {Ω X : Type*} {Y L K : MeasurableSpace Ω} {m C : MeasurableSpace X}
  [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} {x : Ω → X}

/-! ## Redrawing in a singular coupling

The reference identity follows from equality on the recoverable σ-field
and agreement on the other nodes. The support-transfer theorem then applies
to a continuous scalar discrepancy of the paired local observations. -/

variable {Λ : Type*} [mΛ : MeasurableSpace Λ] {ρ : Measure Λ} {u v : Λ → Ω}

/-- Events read identically by two realizations, modulo null sets. -/
@[instance_reducible] def agreement (ρ : Measure Λ) (u v : Λ → Ω) : MeasurableSpace Ω where
  MeasurableSet' A := ∀ᵐ z ∂ρ, u z ∈ A ↔ v z ∈ A
  measurableSet_empty := Eventually.of_forall fun _ => Iff.rfl
  measurableSet_compl _ h := h.mono fun _ hz => not_congr hz
  measurableSet_iUnion f h := by
    filter_upwards [ae_all_iff.mpr h] with z hz
    simp only [Set.mem_iUnion, hz]

theorem agreement_pull (hu : MeasurePreserving u ρ μ) (hv : MeasurePreserving v ρ μ)
    (h : Y ≤ agreement ρ u v) {a : H μ} (ha : AEStronglyMeasurable[Y] a μ) :
    pull hu a = pull hv a := by
  have hcut : ∀ r : ℚ, ∀ᵐ z ∂ρ, (r : ℝ) < ha.mk a (u z) ↔ (r : ℝ) < ha.mk a (v z) :=
    fun r => h _ (ha.stronglyMeasurable_mk.measurable
      (measurableSet_Ioi (a := (r : ℝ))))
  apply Lp.ext
  filter_upwards [(pull_ae hu a).trans (hu.quasiMeasurePreserving.ae_eq_comp ha.ae_eq_mk),
    (pull_ae hv a).trans (hv.quasiMeasurePreserving.ae_eq_comp ha.ae_eq_mk),
    ae_all_iff.mpr hcut] with z h₁ h₂ h₃
  rw [h₁, h₂, Function.comp_apply, Function.comp_apply]
  by_contra he
  rcases lt_or_gt_of_ne he with hlt | hgt
  · obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hlt
    exact hr.not_gt ((h₃ r).mpr hr')
  · obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hgt
    exact hr.not_gt ((h₃ r).mp hr')


variable {S : Type*} {y : Ω → X}
  {R : S → X → X} {q : Ultrafilter S}

variable {hx : MeasurePreserving x μ ν} {hy : MeasurePreserving y μ ν}
  {hR : ∀ s, MeasurePreserving (R s) ν ν} {hY : Y ≤ mo} {hL : L ≤ mo}
  {hK : K ≤ mo} (G : Graph hx hy hR q hY hL hK)

namespace Graph

/-- On a reference graph one may resample the node over its recoverable
factor while fixing the other nodes. -/
theorem reference_redraw [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {hm : m ≤ mx} (hf : Fresh hx hm hY)
    {a : H μ} (ha : AEStronglyMeasurable[K] a μ) (hap : G.OutputApprox a)
    (hu : MeasurePreserving u ρ μ) (hv : MeasurePreserving v ρ μ)
    (h₁ : Y ≤ agreement ρ u v)
    (h₂ : (factor hR q hm).comap x ≤ agreement ρ u v) :
    pull hu a = pull hv a :=
  agreement_pull hu hv (sup_le h₁ h₂) (G.measurable_remaining hf ha hap)

end Graph

open ProbabilityTheory MeasurableSpace Szemeredi.Seeds

set_option maxHeartbeats 600000 in
/-- In the seed model, local marginals suffice for transferring a closed
identity of the local variables. The target graph need not be absolutely
continuous with respect to the reference. -/
theorem redraw_transfer {J I : Type*} [Fintype J] [Fintype I]
    {ω : Measure Λ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ω]
    {M : J → MeasurableSpace Λ} (hM : ∀ j, M j ≤ mΛ)
    (cg : ∀ j, @CountablyGenerated Λ (M j)) (hind : iIndep M ρ)
    (N : I → Set J) (hlaw : ∀ i D, MeasurableSet[localField M (N i)] D → ω D = ρ D)
    {Z : I → Type*} [∀ i, TopologicalSpace (Z i)] [∀ i, SecondCountableTopology (Z i)]
    [∀ i, MeasurableSpace (Z i)] [∀ i, BorelSpace (Z i)]
    (f : ∀ i, Λ → Z i) (hf : ∀ i, Measurable[localField M (N i)] (f i))
    {δ : (∀ i, Z i) → ℝ} (hδ : Continuous δ)
    {a b : H ρ} (hr : a = b)
    (hrep : ∀ᵐ z ∂ρ, a z - b z = δ (fun i => f i z))
    {w : Ω → Λ} (hw : MeasurePreserving w μ ω)
    {c d : H μ} (hout : ∀ᵐ z ∂μ, c z - d z = δ (fun i => f i (w z))) :
    c = d := by
  have hzero : ∀ᵐ z ∂ρ, (fun i => f i z) ∈ {v | δ v = 0} := by
    filter_upwards [hrep] with z hz
    rw [← hz, hr, sub_self]
  have ht := transfer_closed M cg hM hind N hlaw f hf
    (isClosed_eq hδ (continuous_const (y := 0))) hzero
  apply Lp.ext
  filter_upwards [hout, hw.quasiMeasurePreserving.ae ht] with z hz ht'
  exact sub_eq_zero.mp (hz.trans ht')

end Szemeredi.Moments
end
end

/-! ## MomentsEliminate -/

section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments

variable {Ω X : Type*} {Y L K : MeasurableSpace Ω} {m C : MeasurableSpace X}
  [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} {x : Ω → X}


variable {S : Type*} {y : Ω → X}
  {R : S → X → X} {q : Ultrafilter S}

variable {hx : MeasurePreserving x μ ν} {hy : MeasurePreserving y μ ν}
  {hR : ∀ s, MeasurePreserving (R s) ν ν} {hY : Y ≤ mo} {hL : L ≤ mo}
  {hK : K ≤ mo} (G : Graph hx hy hR q hY hL hK)


/-! ## Removing a maximal node

The other nodes may have an arbitrary joint distribution. A redraw over
the recoverable label is enough since it has the fresh conditional law given
L, and the original test agrees with its redrawn version on the output. -/

namespace Graph
attribute [local instance] Ultrafilter.mul

variable [Semigroup S] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {W T P : Type*} [MeasurableSpace W] [MeasurableSpace T] [MeasurableSpace P]
  {parent : X → P} {u v : Ω → W} {sample : P × T → X} {τ : Measure T}
  [IsProbabilityMeasure τ] {hm : m ≤ mx}

include G

theorem eliminate (hf : Fresh hx hm hY) (hout : m.comap y ≤ L) (hq : q * q = q)
    (hmul : ∀ s t, R (s * t) = R s ∘ R t) (hb : Stable hR q hm)
    {y' : Ω → X} (hy' : MeasurePreserving y' μ ν)
    (hdraw : ∀ a : H ν, Q (sup_le hL hy.measurable.comap_le) (pull hy' a) =
      pull hy (Q (factor_le hR q hm) a))
    (hpar : Measurable[m] parent) (hpar₀ : m.comap x ≤ Y)
    (hs : Measurable sample) (hk : Sampler (m := m) ν τ parent sample)
    (hu : Measurable[Y] u) (hv : Measurable[L] v)
    {f : W × X → ℝ} (hF : Measurable f) {B : ℝ} (hB : ∀ z, ‖f z‖ ≤ B)
    (hstationary : ∀ᵐ z ∂μ, f (u z, x z) = f (v z, y z))
    (hredraw : ∀ᵐ z ∂μ, f (v z, y z) = f (v z, y' z)) :
    sampledMean τ u (parent ∘ x) sample f =ᵐ[μ] sampledMean τ v (parent ∘ y) sample f := by
  have hr (a : H ν) : Q hL (pull hy' a) =
      Q hL (pull hy (Q (factor_le hR q hm) a)) := by
    rw [← hdraw, Q_tower hL _ le_sup_left]
  have h₁ := samples_of_projection hL hm hx hx hk (G.fresh_old hf)
  have h₂ := samples_of_projection hL hm hy' hy hk
    (G.fresh_redraw hf hout hq hmul hb hy' hr)
  have hp : Measurable[L] (parent ∘ x) :=
    hpar.comp (measurable_iff_comap_le.mpr (hpar₀.trans G.retain))
  have hp' : Measurable[L] (parent ∘ y) := hpar.comp (measurable_iff_comap_le.mpr hout)
  have hc := condExp_congr_ae (m := L) (EventuallyEq.trans hstationary hredraw)
  exact (sampled_condExp hL hx.measurable (hu.mono G.retain le_rfl) hp hs h₁ hF hB).symm.trans
    (hc.trans (sampled_condExp hL hy'.measurable hv hp' hs h₂ hF hB))

end Graph
end Szemeredi.Moments
end
end

/-! ## MomentsFresh -/

section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments

variable {Ω X : Type*} {Y L K : MeasurableSpace Ω} {m C : MeasurableSpace X}
  [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} {x : Ω → X}


/-! ## Freshness as relative independence
The condition used to eliminate an old node follows from the relative
independence of σ-fields supplied by a hierarchy. -/

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (hx : MeasurePreserving x μ ν) (hm : m ≤ mx)

omit mo in
theorem measurable_generator :
    L = MeasurableSpace.generateFrom {A : Set Ω | MeasurableSet[L] A} :=
  by
    apply le_antisymm
    · intro A ha
      apply MeasurableSpace.measurableSet_generateFrom
      exact ha
    · exact MeasurableSpace.generateFrom_le fun _ h => h

theorem pull_cond (f : H ν) :
    Q ((MeasurableSpace.comap_mono hm).trans hx.measurable.comap_le)
      (pull hx f) = pull hx (Q hm f) := by
  have h := (MeasurableSpace.comap_mono hm).trans hx.measurable.comap_le
  have he : Q h (pull hx f) = Q h (pull hx (Q hm f)) := by
    refine separate_of_generator h measurable_generator
      (fun _ ha _ hb _ => @MeasurableSet.inter Ω (m.comap x) _ _ ha hb)
      (@MeasurableSet.univ Ω (m.comap x)) ?_
    rintro _ ⟨B, hb, rfl⟩
    refine ⟨(hm _ hb).preimage hx.measurable, ?_⟩
    rw [← pull_ind (hx := hx) (hm _ hb), (pull hx).inner_map_map,
      (pull hx).inner_map_map, innerQ_of_base hm _ (ind_base _ hb _)]
  rw [Q_fix _ (pull_sub hx (Q_base hm _))] at he
  exact he

theorem fresh_of_relative (hY : Y ≤ mo)
    (h : Seeds.RelativeTo μ (mx.comap x) Y (m.comap x)) :
    Fresh hx hm hY := by
  let N := (MeasurableSpace.comap_mono hm).trans hx.measurable.comap_le
  have he : (Q hY).comp (pull hx).toContinuousLinearMap =
      (Q N).comp (pull hx).toContinuousLinearMap := by
    apply Szemeredi.Graph.all_generator.ext (μ := (⟨ν, inferInstance⟩ : ProbabilityMeasure X))
    intro A hA
    have ha : MeasurableSet A := hA
    have hs : MeasurableSet[mx.comap x] (x ⁻¹' A) := ⟨A, ha, rfl⟩
    have hb : (pull hx (ind ν ha 1) : Ω → ℝ) =ᵐ[μ] (x ⁻¹' A).indicator (1 : Ω → ℝ) := by
      rw [pull_ind]
      exact ind_ae _ _
    change Q hY (pull hx (ind ν ha 1)) = Q N (pull hx (ind ν ha 1))
    apply Lp.ext
    exact ((Q_ae hY _).trans (condExp_congr_ae hb)).trans
      ((h _ hs).trans ((condExp_congr_ae hb).symm.trans (Q_ae N _).symm))
  intro f
  exact (DFunLike.congr_fun he f).trans (pull_cond hx hm f)

end Szemeredi.Moments
end
end

/-! ## MomentsInitial -/

section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward Set TopologicalSpace
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments.Grid
open Szemeredi.Graph (Cell FaceAction box)

variable {Ω J X S : Type*} [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {j : J}

variable [Fintype J] [Semigroup S] [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  [SecondCountableTopology X] [BorelSpace X]
  {D : FaceAction S J X} {ν : ProbabilityMeasure (Cell J X)}
  {q : Ultrafilter S} {z : Ω → Pair J X}
  (hz : MeasurePreserving z μ (Szemeredi.Graph.limit q (D.motion.graph ν) : Measure (Pair J X)))


/-! ## Starting the moment induction

Only the input cells in the selected list have to be proper. Thus an
arbitrary origin witness is allowed when the origin carries no test. -/

variable {I A : Type*} [Fintype I] [Fintype A] {E : FaceAction S A X}
  {ρ : ProbabilityMeasure (Cell A X)} (hE : E.consistent ρ) (hρ : E.motion.Sends ρ ρ q)

include hz in
theorem projected_stationary (π : A → J)
    (hp : MeasurePreserving (fun c : Cell J X => c ∘ π) (ν : Measure (Cell J X)) (ρ : Measure (Cell A X)))
    (hc : ∀ s a, D.act s (π a) = E.act s a)
    {f : Cell A X → ℝ} (hf : Measurable[((E.proper hE).join hρ).factor] f) :
    ∀ᵐ t ∂μ, f ((z t).1 ∘ π) = f ((z t).2 ∘ π) := by
  have mp := (FaceAction.project (D := D) (E := E) q π hp hc).comp hz
  have hcut : ∀ r : ℚ, ∀ᵐ t ∂μ,
      f ((z t).1 ∘ π) < (r : ℝ) ↔ f ((z t).2 ∘ π) < (r : ℝ) := by
    intro r
    have h := (show ((E.proper hE).join hρ).agreed (f ⁻¹' Iio (r : ℝ)) from
      hf measurableSet_Iio).2
    exact mp.quasiMeasurePreserving.ae h
  filter_upwards [ae_all_iff.mpr hcut] with t ht
  by_contra he
  rcases lt_or_gt_of_ne he with hl | hr
  · obtain ⟨r, h₁, h₂⟩ := exists_rat_btwn hl
    exact h₂.not_gt ((ht r).mp h₁)
  · obtain ⟨r, h₁, h₂⟩ := exists_rat_btwn hr
    exact h₂.not_gt ((ht r).mpr h₁)

include hz in
theorem initial (π : I → A → J)
    (hp : ∀ i, MeasurePreserving (fun c : Cell J X => c ∘ π i) (ν : Measure (Cell J X)) (ρ : Measure (Cell A X)))
    (hc : ∀ i s a, D.act s (π i a) = E.act s a)
    (f : I → Cell A X → ℝ)
    (hf : ∀ i, Measurable[((E.proper hE).join hρ).factor] (f i)) :
    ∀ᵐ t ∂μ, (∏ i, f i ((z t).1 ∘ π i)) = ∏ i, f i ((z t).2 ∘ π i) := by
  filter_upwards [ae_all_iff.mpr fun i =>
    projected_stationary hz hE hρ (π i) (hp i) (hc i) (hf i)] with t ht
  exact Finset.prod_congr rfl fun i _ => ht i

end Szemeredi.Moments.Grid
end
end

/-! ## CapBasic -/

/-! # The rotations and the unit sphere

Coordinates are stored in the order (z,x,y) to make horizontal slices
ordinary product-measure sections. Every matrix formula below is written
in terms of the usual Cartesian coordinates.
-/
section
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
end
end

/-! ## CapSlices -/

/-! # Area of a spherical belt by horizontal sections of a solid cone

At height z the cone for normalized heights in (0,c] cuts out an annulus.
Its planar area is the area of the upper half-ball section at height z/c.
This computes the probability without requiring a formula for the area
of a disk or the volume of a ball.
-/
section
noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped Pointwise ENNReal
namespace Szemeredi.Cap

theorem planeHaar : IsAddHaarMeasure (volume : Measure Plane) := by
  rw [volume_eq_prod]
  infer_instance

attribute [local instance] planeHaar

theorem vecHaar : IsAddHaarMeasure (volume : Measure Vec) := by
  rw [volume_eq_prod]
  infer_instance

attribute [local instance] vecHaar

def solid : Set Vec := {p | sqN p < 1}
def upper : Set Vec := {p | 0 < p.1 ∧ sqN p < 1}
def belt (c : ℝ) : Set Vec := {p | p ∈ upper ∧ p.1 ≤ c * rad p}

theorem solid_open : IsOpen solid := isOpen_lt sqN_cont continuous_const

theorem solid_pos : 0 < volume solid :=
  solid_open.measure_pos volume ⟨0,by norm_num [solid,sqN]⟩

theorem solid_finite : volume solid ≠ ∞ := by
  have h : solid ⊆ Set.Icc ((-1,-1,-1) : Vec) (1,1,1) := fun _ hp => box (le_of_lt hp)
  exact (measure_mono h).trans_lt isCompact_Icc.measure_lt_top |>.ne

theorem upper_meas : MeasurableSet upper :=
  (isOpen_lt continuous_const continuous_fst).measurableSet.inter solid_open.measurableSet

theorem upper_sub : upper ⊆ solid := fun _ h => h.2

theorem belt_meas (c : ℝ) : MeasurableSet (belt c) :=
  upper_meas.inter (isClosed_le continuous_fst (continuous_const.mul rad_cont)).measurableSet

theorem belt_sub (c : ℝ) : belt c ⊆ upper := fun _ h => h.1

theorem finite_sub {U : Set Vec} (h : U ⊆ solid) : volume U ≠ ∞ :=
  ne_top_of_le_ne_top solid_finite (measure_mono h)

/-- Disk indexed by squared radius. -/
def disk (r : ℝ) : Set Plane := {p | p.1^2 + p.2^2 < r}

theorem disk_meas (r : ℝ) : MeasurableSet (disk r) :=
  (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet

theorem disk_mono {r s : ℝ} (h : r ≤ s) : disk r ⊆ disk s := fun _ hr => lt_of_lt_of_le hr h

theorem disk_empty {r : ℝ} (h : r ≤ 0) : disk r = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro p hp
  change p.1^2 + p.2^2 < r at hp
  nlinarith [sq_nonneg p.1,sq_nonneg p.2]

theorem disk_finite {r : ℝ} (h : r ≤ 1) : volume (disk r) ≠ ∞ := by
  have hs : disk r ⊆ Icc ((-1,-1) : Plane) (1,1) := by
    intro p hp
    change p.1^2 + p.2^2 < r at hp
    have hu := bounds (z := p.1) (by nlinarith [sq_nonneg p.2])
    have hv := bounds (z := p.2) (by nlinarith [sq_nonneg p.1])
    exact ⟨⟨hu.1,hv.1⟩,⟨hu.2,hv.2⟩⟩
  exact ((measure_mono hs).trans_lt isCompact_Icc.measure_lt_top).ne

theorem disk_volume {r : ℝ} (hr : 0 ≤ r) :
    volume.real (disk r) = r * volume.real (disk 1) := by
  rcases hr.eq_or_lt with h|h
  · rw [← h,disk_empty le_rfl,measureReal_empty,zero_mul]
  have hs : Real.sqrt r • disk 1 = disk r := by
    ext p
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (Real.sqrt_pos.mpr h).ne']
    change ((Real.sqrt r)⁻¹ * p.1)^2 + ((Real.sqrt r)⁻¹ * p.2)^2 < 1 ↔
      p.1^2 + p.2^2 < r
    rw [mul_pow,mul_pow,← mul_add,inv_pow,Real.sq_sqrt hr,inv_mul_lt_iff₀ h,mul_one]
  rw [← hs,measureReal_def,addHaar_smul_of_nonneg _ (Real.sqrt_nonneg _)]
  rw [show Module.finrank ℝ Plane = 2 by
    rw [Module.finrank_prod,Module.finrank_self],Real.sq_sqrt hr,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hr]
  rfl

def sectionAt (A : Set Vec) (z : ℝ) : Set Plane := Prod.mk z ⁻¹' A

theorem upper_section {z : ℝ} (hz : 0 < z) :
    sectionAt upper z = disk (1-z^2) := by
  ext p
  change (0 < z ∧ p.1^2 + p.2^2 + z^2 < 1) ↔ p.1^2 + p.2^2 < 1-z^2
  rw [lt_sub_iff_add_lt,and_iff_right hz]

theorem upper_empty {z : ℝ} (hz : z ≤ 0) : sectionAt upper z = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => (not_lt.mpr hz) h.1

theorem belt_section {c z : ℝ} (hc : 0 < c) (hz : 0 < z) :
    sectionAt (belt c) z = disk (1-z^2) \ disk ((z/c)^2-z^2) := by
  ext p
  change ((0 < z ∧ p.1^2 + p.2^2 + z^2 < 1) ∧ z ≤ c*rad (z,p)) ↔
    (p.1^2+p.2^2 < 1-z^2 ∧ ¬ p.1^2+p.2^2 < (z/c)^2-z^2)
  rw [and_iff_right hz, ← div_le_iff₀' hc,
    ← sq_le_sq₀ (div_nonneg hz.le hc.le) (show 0 ≤ rad (z,p) from Real.sqrt_nonneg _),
    rad_sq,lt_sub_iff_add_lt,lt_sub_iff_add_lt,not_lt]
  rfl

theorem belt_slice_volume {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) (z : ℝ) :
    volume (sectionAt (belt c) z) = volume (sectionAt upper (c⁻¹ • z)) := by
  rw [smul_eq_mul,← div_eq_inv_mul]
  rcases le_or_gt z 0 with hz|hz
  · have he : sectionAt (belt c) z = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => not_lt.mpr hz h.1.1
    rw [he,upper_empty (div_nonpos_of_nonpos_of_nonneg hz hc.le)]
  have hq : 0 < z / c := div_pos hz hc
  rw [belt_section hc hz,upper_section hq]
  have hle : z ≤ z/c := (le_div_iff₀ hc).mpr (mul_le_of_le_one_right hz.le hc')
  have hs : 0 ≤ (z/c)^2 - z^2 := sub_nonneg.mpr (pow_le_pow_left₀ hz.le hle _)
  rcases le_or_gt ((z/c)^2) 1 with h|h
  · have ha : 0 ≤ 1-z^2 := by linarith
    have hb : (z/c)^2-z^2 ≤ 1-z^2 := by linarith
    have ht : 1-z^2 ≤ 1 := sub_le_self _ (sq_nonneg _)
    have htf := ne_top_of_le_ne_top (disk_finite ht) (measure_mono
      (sdiff_subset : disk (1-z^2) \ disk ((z/c)^2-z^2) ⊆ _))
    apply (ENNReal.toReal_eq_toReal_iff' htf (disk_finite (sub_le_self _ (sq_nonneg _)))).mp
    rw [← measureReal_def,← measureReal_def,measureReal_sdiff (disk_mono hb)
      (disk_meas _) (disk_finite ht),disk_volume ha,disk_volume hs,
      disk_volume (sub_nonneg.mpr h)]
    ring
  · rw [disk_empty (show 1 - (z/c)^2 ≤ 0 by linarith)]
    apply congrArg (fun A : Set Plane => volume A)
    apply Set.eq_empty_of_forall_notMem
    intro p hp
    exact hp.2 (disk_mono (by linarith) hp.1)

theorem belt_volume {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1) :
    volume.real (belt c) = c * volume.real upper := by
  have hm : Measurable (fun z : ℝ => volume (sectionAt upper z)) :=
    measurable_measure_prodMk_left upper_meas
  have hs : Measurable (fun z : ℝ => c⁻¹ • z) := by fun_prop
  have he : volume (belt c) = ENNReal.ofReal c * volume upper := by
    rw [volume_eq_prod ℝ Plane,Measure.prod_apply (belt_meas c),Measure.prod_apply upper_meas]
    change (∫⁻ z, volume (sectionAt (belt c) z)) =
      ENNReal.ofReal c * ∫⁻ z, volume (sectionAt upper z)
    simp_rw [belt_slice_volume hc hc']
    rw [← lintegral_map hm hs,Measure.map_addHaar_smul _ (inv_ne_zero hc.ne'),
      Module.finrank_self,pow_one,inv_inv,abs_of_pos hc,lintegral_smul_measure]
    rfl
  rw [measureReal_def,he,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le]
  rfl

end Szemeredi.Cap
end
end

/-! ## CapFaithful -/

/-! # Faithfulness by reduction modulo five

Multiply the two rotation matrices and their inverses by five. Their
reductions have four distinct image lines. A line is killed only by the
matrix belonging to the inverse letter. This argument uses the original
three-dimensional matrices directly.
-/
section
noncomputable section
namespace Szemeredi.Cap

abbrev Letter := Fin 2 × Bool
abbrev Triple (R : Type*) := R × R × R

def seed (R : Type*) [CommRing R] : Triple R := (0,0,1)

def step {R : Type*} [CommRing R] (a : Letter) (p : Triple R) : Triple R :=
  let s : R := if a.2 then 1 else -1
  if a.1 = 0 then
    (4*s*p.2.2 + 3*p.1, 5*p.2.1, 3*p.2.2 - 4*s*p.1)
  else
    (5*p.1, 3*p.2.1 - 4*s*p.2.2, 4*s*p.2.1 + 3*p.2.2)

def walk (R : Type*) [CommRing R] : List Letter → Triple R
  | [] => seed R
  | a :: l => step a (walk R l)

theorem step_smul {R : Type*} [CommRing R] (a : Letter) (r : R) (p : Triple R) :
    step a (r • p) = r • step a p := by
  by_cases h : a.1 = 0 <;> cases hs : a.2 <;> simp [step,h,hs,Prod.ext_iff] <;>
    refine ⟨?_,?_,?_⟩ <;> ring

def castTriple {R : Type*} [CommRing R] (p : Triple ℤ) : Triple R :=
  ((p.1 : R),(p.2.1 : R),(p.2.2 : R))

theorem walk_cast (R : Type*) [CommRing R] (l : List Letter) :
    castTriple (R := R) (walk ℤ l) = walk R l := by
  induction l with
  | nil => simp [walk,castTriple,seed]
  | cons a l ih =>
    rw [walk,walk,← ih]
    by_cases h : a.1 = 0 <;> cases hs : a.2 <;> simp [step,h,hs,castTriple]

def direction (a : Letter) : Triple (ZMod 5) := step a (seed (ZMod 5))

theorem direction_nonzero : ∀ a : Letter, (direction a).2.2 ≠ 0 := by decide

theorem transfer : ∀ a b : Letter, (a.1 = b.1 → a.2 = b.2) →
    ∃ r : ZMod 5, r ≠ 0 ∧ step a (direction b) = r • direction a := by decide

theorem nonzero_product : ∀ r s : ZMod 5, r ≠ 0 → s ≠ 0 → r*s ≠ 0 := by decide

theorem surviving (a : Letter) (l : List Letter) (h : FreeGroup.IsReduced (a :: l)) :
    ∃ r : ZMod 5, r ≠ 0 ∧ walk (ZMod 5) (a :: l) = r • direction a := by
  induction l generalizing a with
  | nil => exact ⟨1,by decide,by rw [one_smul]; rfl⟩
  | cons b l ih =>
    obtain ⟨hj,hr⟩ := FreeGroup.isReduced_cons_cons.mp h
    obtain ⟨r,hr',he⟩ := ih b hr
    obtain ⟨s,hs,hs'⟩ := transfer a b hj
    exact ⟨r*s,nonzero_product _ _ hr' hs,by rw [walk,he,step_smul,hs',mul_smul]⟩

theorem step_real (a : Letter) (p : Vec) :
    step a p = (5 : ℝ) • rho (FreeGroup.mk [a]) p := by
  rcases a with ⟨i,_|_⟩
  · simp only [rho,FreeGroup.lift_mk,List.map_singleton,List.prod_singleton,
      Bool.cond_false,← rot_neg]
    change step (i,false) p = (5 : ℝ) • spin i (-gamma) p
    by_cases h : i = 0 <;> simp [step,spin,h,cos_gamma,sin_gamma,Prod.ext_iff] <;>
      constructor <;> ring
  · simp only [rho,FreeGroup.lift_mk,List.map_singleton,List.prod_singleton,
      Bool.cond_true]
    change step (i,true) p = (5 : ℝ) • spin i gamma p
    by_cases h : i = 0 <;> simp [step,spin,h,cos_gamma,sin_gamma,Prod.ext_iff] <;>
      constructor <;> ring

theorem walk_real (l : List Letter) :
    walk ℝ l = (5 : ℝ)^l.length • rho (FreeGroup.mk l) (seed ℝ) := by
  induction l with
  | nil =>
    change seed ℝ = (5 : ℝ)^0 • rho 1 (seed ℝ)
    rw [pow_zero,one_smul,map_one,lin_one]
  | cons a l ih =>
    have he : FreeGroup.mk (a :: l) = FreeGroup.mk [a] * FreeGroup.mk l := by rw [FreeGroup.mul_mk]; rfl
    rw [walk,ih,step_smul,step_real,smul_smul,List.length_cons,pow_succ,he,map_mul,lin_mul]

/-- A nonempty reduced word moves the y-axis basis vector. -/
theorem moves_seed (g : F) (hg : g ≠ 1) : rho g (seed ℝ) ≠ seed ℝ := by
  intro h
  have he := walk_real g.toWord
  rw [FreeGroup.mk_toWord,h,← walk_cast] at he
  have hy : (walk ℤ g.toWord).2.2 = (5 : ℤ)^g.toWord.length := by
    have h' := congrArg (fun p : Vec => p.2.2) he
    simp only [castTriple,seed,Prod.smul_snd,smul_eq_mul,mul_one] at h'
    exact_mod_cast h'
  have hw : (walk (ZMod 5) g.toWord).2.2 = 0 := by
    rw [← walk_cast,castTriple]
    simp only [hy,Int.cast_pow]
    rw [show ((5 : ℤ) : ZMod 5) = 0 by decide,zero_pow]
    exact (List.length_pos_of_ne_nil (mt FreeGroup.toWord_eq_nil_iff.mp hg)).ne'
  have hr := FreeGroup.isReduced_toWord (x := g)
  cases hl : g.toWord with
  | nil => exact hg (FreeGroup.toWord_eq_nil_iff.mp hl)
  | cons a l =>
    rw [hl] at hr hw
    obtain ⟨s,hs,he'⟩ := surviving a l hr
    rw [he'] at hw
    exact nonzero_product _ _ hs (direction_nonzero a) hw

theorem faithful : Function.Injective rho := by
  intro a b h
  by_contra hn
  apply moves_seed (a⁻¹*b) (mt inv_mul_eq_one.mp hn)
  rw [map_mul,map_inv,h,inv_mul_cancel,lin_one]

end Szemeredi.Cap
end
end

/-! ## CapDense -/

/-! # Dense rotations about each axis and a dense orbit on the sphere -/
section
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
end
end

/-! ## CapCone -/

/-! # Normalized spherical measure via radial projection of the solid ball -/
section
noncomputable section
open Set MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ENNReal
namespace Szemeredi.Cap

attribute [local instance] planeHaar vecHaar

def closedSolid : PositiveCompacts Vec where
  carrier := {p | sqN p ≤ 1}
  isCompact' := isCompact_Icc.of_isClosed_subset
    (isClosed_le sqN_cont continuous_const) (fun _ h => box h)
  interior_nonempty' := by
    have hs : solid ⊆ {p | sqN p ≤ 1} := fun p h => (show sqN p < 1 from h).le
    exact ⟨0,interior_maximal hs solid_open (show (0 : Vec) ∈ solid by norm_num [solid,sqN])⟩

/-- A linear isometry for the Euclidean quadratic form preserves volume.
Normalize uniqueness of Haar measure on the same closed ball. -/
theorem volume_preserved (T : Lin) (ht : ∀ p, sqN (T p) = sqN p) :
    MeasurePreserving T volume volume := by
  have hm := T.continuous.measurable
  have hs : T ⁻¹' (closedSolid : Set Vec) = (closedSolid : Set Vec) := by
    ext p
    change sqN (T p) ≤ 1 ↔ sqN p ≤ 1
    rw [ht]
  refine ⟨hm,?_⟩
  have he := addHaarMeasure_unique ((volume : Measure Vec).map T) closedSolid
  rw [Measure.map_apply hm closedSolid.isCompact.measurableSet,hs] at he
  exact he.trans (addHaarMeasure_unique volume closedSolid).symm

theorem off_plane : ∀ᵐ p : Vec, p.1 ≠ 0 := by
  have hs : {p : Vec | p.1 = 0} = ({0} : Set ℝ) ×ˢ (Set.univ : Set Plane) := by
    ext p
    simp
  simp only [ae_iff,ne_eq,not_not]
  rw [hs,volume_eq_prod,prod_prod,Real.volume_singleton,zero_mul]

theorem rad_positive : ∀ᵐ p : Vec, 0 < rad p := by
  filter_upwards [off_plane] with p hp
  exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (add_nonneg
    (sq_nonneg _) (sq_nonneg _)) (sq_pos_of_ne_zero hp))

theorem upper_half : volume.real solid = volume.real upper + volume.real upper := by
  let V := (rot 0 Real.pi) ⁻¹' upper
  have hv : MeasurableSet V := upper_meas.preimage (rot 0 Real.pi).continuous.measurable
  have hv' : V ⊆ solid := fun p h => by
    have ht : sqN (rot 0 Real.pi p) < 1 := upper_sub h
    rw [rot_sqN] at ht
    exact ht
  have he (p : Vec) : p ∈ V ↔ p.1 < 0 ∧ sqN p < 1 := by
    change ( (rot 0 Real.pi p).1 > 0 ∧ sqN (rot 0 Real.pi p) < 1 ) ↔ _
    rw [rot_sqN]
    change (0 < (spin 0 Real.pi p).1 ∧ sqN p < 1) ↔ _
    simp [spin]
  have hd : Disjoint upper V :=
    Set.disjoint_left.mpr (fun p hu hl => hu.1.asymm ((he p).mp hl).1)
  have hs : solid =ᵐ[volume] upper ∪ V := by
    filter_upwards [off_plane] with p hp
    apply propext
    change p ∈ solid ↔ p ∈ upper ∨ p ∈ V
    rw [he]
    exact ⟨fun h => (lt_or_gt_of_ne hp).elim (fun h' => Or.inr ⟨h',h⟩)
      (fun h' => Or.inl ⟨h',h⟩),fun h => h.elim And.right And.right⟩
  rw [measureReal_congr hs,measureReal_union hd hv (finite_sub upper_sub) (finite_sub hv')]
  exact congrArg (volume.real upper + ·)
    ((volume_preserved _ (rot_sqN 0 Real.pi)).measureReal_preimage upper_meas.nullMeasurableSet)

def ballLaw : Measure Vec := (volume solid)⁻¹ • volume.restrict solid

instance ballLaw_prob : IsProbabilityMeasure ballLaw := by
  constructor
  rw [ballLaw,Measure.smul_apply,restrict_apply_univ,smul_eq_mul,
    ENNReal.inv_mul_cancel solid_pos.ne' solid_finite]

theorem ball_preserved (T : Lin) (ht : ∀ p, sqN (T p) = sqN p) :
    MeasurePreserving T ballLaw ballLaw := by
  have hs : T ⁻¹' solid = solid := by ext p; simp [solid,ht]
  have h := (volume_preserved T ht).restrict_preimage solid_open.measurableSet
  rw [hs] at h
  exact h.smul_measure _

theorem sqN_smul (a : ℝ) (p : Vec) : sqN (a • p) = a^2 * sqN p := by
  simp [sqN]
  ring

def directionVec (p : Vec) : Vec :=
  if rad p = 0 then north.val else (rad p)⁻¹ • p

def dir (p : Vec) : S := ⟨directionVec p,by
  unfold directionVec
  split
  · exact north.property
  · next h =>
    rw [sqN_smul,inv_pow,← rad_sq,inv_mul_cancel₀ (pow_ne_zero _ h)]⟩

theorem dir_meas : Measurable dir := by
  have hd : Measurable directionVec :=
    Measurable.ite (isClosed_eq rad_cont continuous_const).measurableSet
      measurable_const (rad_cont.measurable.inv.smul measurable_id)
  exact hd.subtype_mk

theorem dir_height {p : Vec} (h : 0 < rad p) : height (dir p) = p.1 / rad p := by
  change (directionVec p).1 = _
  simp [directionVec,h.ne',div_eq_inv_mul]

def sigma : Measure S := ballLaw.map dir

instance sigma_prob : IsProbabilityMeasure sigma := by
  constructor
  rw [sigma,Measure.map_apply dir_meas MeasurableSet.univ,Set.preimage_univ,measure_univ]

/-- All Euclidean orthogonal transformations preserve the direction law. -/
theorem sigma_preserved (T : Lin) (ht : ∀ p, sqN (T p) = sqN p)
    (V : S → S) (hv : ∀ p, (V p).val = T p.val) :
    MeasurePreserving V sigma sigma := by
  have hm : Measurable V := by
    have hv' : Measurable (fun p : S => (V p).val) := by
      simp_rw [hv]
      exact T.continuous.measurable.comp measurable_subtype_coe
    exact hv'.subtype_mk
  have hr : ∀ᵐ p ∂ballLaw, 0 < rad p := ae_smul_measure (ae_restrict_of_ae rad_positive) _
  have he : V ∘ dir =ᵐ[ballLaw] dir ∘ T := by
    filter_upwards [hr] with p hp
    apply Subtype.ext
    rw [Function.comp_apply,Function.comp_apply,hv]
    have he' : rad (T p) = rad p := congrArg Real.sqrt (ht p)
    change T (directionVec p) = directionVec (T p)
    simp [directionVec,he',hp.ne']
  refine ⟨hm,?_⟩
  unfold sigma
  rw [Measure.map_map hm dir_meas,Measure.map_congr he,
    ← Measure.map_map dir_meas T.continuous.measurable,(ball_preserved T ht).map_eq]

theorem act_preserved (g : F) : MeasurePreserving (act g) sigma sigma :=
  sigma_preserved (rho g) (rho_sqN g) (act g) (fun _ => rfl)

theorem turn_preserved (i : Fin 2) (t : ℝ) : MeasurePreserving (turn i t) sigma sigma :=
  sigma_preserved (rot i t) (rot_sqN i t) (turn i t) (fun _ => rfl)

end Szemeredi.Cap
end
end

/-! ## CapRotations -/

/-! # Orientation and density in the rotation group

We use the intrinsic definition of SO(3): linear automorphisms preserving
the Euclidean scalar product and the oriented volume of triples.
Convergence is pointwise on vectors, which in particular controls all
the entries of the matrix by testing the three basis vectors.
-/
section
noncomputable section
open Set
namespace Szemeredi.Cap

def triple (p q r : Vec) :=
  p.1 * (q.2.1*r.2.2 - q.2.2*r.2.1) +
  p.2.1 * (q.2.2*r.1 - q.1*r.2.2) +
  p.2.2 * (q.1*r.2.1 - q.2.1*r.1)

structure Proper (T : Lin) : Prop where
  scalar : ∀ p q, dot (T p) (T q) = dot p q
  oriented : ∀ p q r, triple (T p) (T q) (T r) = triple p q r

theorem Proper.mul {T U : Lin} (h : Proper T) (k : Proper U) : Proper (T*U) := by
  constructor
  · intro p q
    rw [lin_mul,lin_mul,h.scalar,k.scalar]
  · intro p q r
    rw [lin_mul,lin_mul,lin_mul,h.oriented,k.oriented]

theorem Proper.inv {T : Lin} (h : Proper T) : Proper T⁻¹ := by
  constructor
  · intro p q
    rw [← h.scalar (T⁻¹ p),← lin_mul,← lin_mul,mul_inv_cancel,lin_one,lin_one]
  · intro p q r
    rw [← h.oriented (T⁻¹ p),← lin_mul,← lin_mul,← lin_mul,mul_inv_cancel,lin_one,lin_one,lin_one]

theorem Proper.norm {T : Lin} (h : Proper T) (p : Vec) : sqN (T p) = sqN p := by
  rw [← dot_self,h.scalar,dot_self]

theorem rot_proper (i : Fin 2) (t : ℝ) : Proper (rot i t) := by
  refine ⟨rot_dot i t,fun p q r => ?_⟩
  change triple (spin i t p) (spin i t q) (spin i t r) = _
  calc
    _ = (Real.cos t^2 + Real.sin t^2) * triple p q r := by
      by_cases h : i = 0 <;> simp only [spin,h,↓reduceIte,triple] <;> ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq,one_mul]

theorem rho_proper (g : F) : Proper (rho g) := by
  induction g using FreeGroup.induction_on with
  | one => rw [map_one]; exact ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
  | of i => rw [rho_of]; exact rot_proper _ _
  | inv_of i ih => rw [map_inv]; exact ih.inv
  | mul a b ha hb => rw [map_mul]; exact ha.mul hb

def east : Vec := (0,1,0)

theorem z_fixed {T : Lin} (ht : Proper T) (hn : T north.val = north.val) (p : Vec) :
    (T p).1 = p.1 := by
  have h := ht.scalar north.val p
  rw [hn] at h
  simpa [dot,north] using h

theorem basis_fixed {T : Lin} (ht : Proper T) (hn : T north.val = north.val)
    (he : T east = east) : T = 1 := by
  apply ContinuousLinearEquiv.ext
  funext p
  have hx := ht.scalar east p
  have hy := ht.oriented north.val east p
  rw [he] at hx
  rw [he,hn] at hy
  simp [dot,triple,east,north] at hx hy
  exact Prod.ext (z_fixed ht hn p) (Prod.ext hx hy)

theorem stabilizer {T : Lin} (ht : Proper T) (hn : T north.val = north.val) :
    ∃ v, T = rot 1 v := by
  have h := ht.norm east
  rw [sqN,z_fixed ht hn] at h
  have he : (T east).2.1 ^ 2 + (T east).2.2 ^ 2 = 1^2 := by
    simpa [sqN,east] using h
  obtain ⟨v,hx,hy⟩ := angle _ _ _ zero_le_one he
  have hr : rot 1 v east = T east := by
    change spin 1 v east = T east
    apply Prod.ext
    · exact (z_fixed ht hn east).symm
    · simp [spin,east] at hx hy ⊢
      exact Prod.ext hx hy
  refine ⟨v,?_⟩
  symm
  apply inv_mul_eq_one.mp
  apply basis_fixed ((rot_proper _ _).inv.mul ht)
  · have hfix : rot 1 v north.val = north.val := congrArg Subtype.val (turn_z_north v)
    rw [lin_mul,hn]
    exact (rot 1 v).symm_apply_eq.mpr hfix.symm
  · rw [lin_mul,← hr,← lin_mul,inv_mul_cancel,lin_one]

/-- Z-X-Z factorization. -/
theorem euler {T : Lin} (ht : Proper T) :
    ∃ u t v : ℝ, T = rot 1 u * (rot 0 t * rot 1 v) := by
  let p : S := ⟨T north.val,(ht.norm north.val).trans north.property⟩
  obtain ⟨u,hu⟩ := polar p
  let t := Real.arccos (height p)
  let R := rot 1 u * rot 0 t
  have hn : T north.val = R north.val := congrArg Subtype.val hu.symm
  have hfix : (R⁻¹*T) north.val = north.val := by
    rw [lin_mul,hn,← lin_mul,inv_mul_cancel,lin_one]
  obtain ⟨v,hv⟩ := stabilizer
    (((rot_proper 1 u).mul (rot_proper 0 t)).inv.mul ht) hfix
  exact ⟨u,t,v,by rw [← mul_assoc,← hv]; exact (mul_inv_cancel_left R T).symm⟩

/-- Closure in the space of maps with the topology of pointwise convergence. -/
def imageClosure := closure (range (fun g : F => (rho g : Vec → Vec)))

theorem proper_iff_closure (T : Lin) : Proper T ↔ (T : Vec → Vec) ∈ imageClosure := by
  constructor
  · intro ht
    have closed : IsClosed imageClosure := isClosed_closure
    have hinv (g : F) (f : Vec → Vec) (hf : f ∈ imageClosure) :
        (fun p => rho g (f p)) ∈ imageClosure := by
      let L (h : Vec → Vec) := fun p => rho g (h p)
      have hc : Continuous L := continuous_pi (fun p => (rho g).continuous.comp (continuous_apply p))
      have hs : range (fun h : F => (rho h : Vec → Vec)) ⊆ L ⁻¹' imageClosure := by
        rintro _ ⟨h,rfl⟩
        apply subset_closure
        exact ⟨g*h,by simp only [map_mul]; rfl⟩
      exact closure_minimal hs (closed.preimage hc) hf
    have hrotate (i : Fin 2) (t : ℝ) (f : Vec → Vec) (hf : f ∈ imageClosure) :
        (fun p => rot i t (f p)) ∈ imageClosure := by
      let L (a : ℝ) := fun p => rot i a (f p)
      have hc : Continuous L := continuous_pi fun p => spin_angle i (f p)
      have hs : (reachable i : Set ℝ) ⊆ L ⁻¹' imageClosure := by
        rintro a ⟨g,hg⟩
        change (fun p => rot i a (f p)) ∈ imageClosure
        rw [← hg]
        exact hinv g f hf
      exact closure_minimal hs (closed.preimage hc) (dense_axis i t)
    obtain ⟨u,t,v,he⟩ := euler ht
    have hid : (fun p : Vec => p) ∈ imageClosure := subset_closure ⟨1,by simp only [map_one]; rfl⟩
    rw [he]
    exact hrotate 1 u _ (hrotate 0 t _ (hrotate 1 v _ hid))
  · intro hc
    constructor
    · intro p q
      have h : IsClosed {f : Vec → Vec | dot (f p) (f q) = dot p q} :=
        isClosed_eq (by unfold dot; fun_prop) continuous_const
      exact closure_minimal (by rintro _ ⟨g,rfl⟩; exact (rho_proper g).scalar p q) h hc
    · intro p q r
      have h : IsClosed {f : Vec → Vec | triple (f p) (f q) (f r) = triple p q r} :=
        isClosed_eq (by unfold triple; fun_prop) continuous_const
      exact closure_minimal (by rintro _ ⟨g,rfl⟩; exact (rho_proper g).oriented p q r) h hc

end Szemeredi.Cap
end
end
