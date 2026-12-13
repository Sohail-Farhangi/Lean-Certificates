module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.PresentedMonoid.Basic
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Combinatorics.Hindman
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Sublists
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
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
