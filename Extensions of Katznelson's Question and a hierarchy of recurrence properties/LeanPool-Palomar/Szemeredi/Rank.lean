module

public import Szemeredi.Symbols

/-!
# From idempotent recurrence on a single symbolic space to uniform finite rank

This is the compactness argument of Section 3.1. All groups and spaces used
in the recurrence hypothesis are fixed once k is given. The finite words retain
their order.
-/

@[expose] public section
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
