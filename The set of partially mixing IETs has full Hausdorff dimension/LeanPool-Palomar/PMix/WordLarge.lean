module

public import PMix.FlagContinuity
public import PMix.FlagComposition
public import PMix.WalkLaw

/-! # Stationarity under words: a one-sided selection lemma -/
@[expose] public section
noncomputable section
open Matrix Finset MeasureTheory PMix.Window
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {δ : ℝ} {ι : Type*} [Fintype ι]
    {A : ι → Square k} {L : WalkLaw ι (Flag k δ)}
    {μ : Measure (Flag k δ)} [IsProbabilityMeasure μ]

theorem pull_large (hL : L.push μ = μ)
    {s : Set (Flag k δ)} (hs : MeasurableSet s) :
    ∃ i, μ.real s ≤ μ.real (L.move i ⁻¹' s) := by
  have hn : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    have hh := L.sum
    simp [Finset.not_nonempty_iff_eq_empty.mp h] at hh
  by_contra! h
  have he := sum_lt_sum_of_nonempty hn
    (fun i _ ↦ mul_lt_mul_of_pos_left (h i) (L.pos i))
  rw [← sum_mul,L.sum,one_mul,← L.push_real μ hs,hL] at he
  exact lt_irrefl _ he

theorem word_large (hL : L.push μ = μ) (hA : ∀ i, Admissible δ (A i))
    (ha : ∀ i, L.move i = advance (hA i))
    {s : Set (Flag k δ)} (hs : MeasurableSet s) (n : ℕ) :
    ∃ w : List ι, w.length = n ∧ μ.real s ≤ μ.real (advance (Admissible.words hA w) ⁻¹' s) := by
  induction n with
  | zero =>
    refine ⟨[],rfl,le_of_eq ?_⟩
    have he : advance (Admissible.words hA []) = id :=
      funext fun z ↦ advance_one z
    rw [he,Set.preimage_id]
  | succ n ih =>
    obtain ⟨w,hw,hh⟩ := ih
    obtain ⟨i,hi⟩ := pull_large hL (hs.preimage (advance_cont (Admissible.words hA w)).measurable)
    refine ⟨i::w,by simp [hw],hh.trans (hi.trans_eq ?_)⟩
    rw [ha, Set.preimage_preimage]
    have he : (fun z ↦ advance (Admissible.words hA w) (advance (hA i) z)) =
        advance (Admissible.words hA (i::w)) :=
      funext fun z ↦ advance_mul _ _ z
    rw [he]

end PMix.Wedge
