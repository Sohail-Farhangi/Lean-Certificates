module

public import NilBohr.GeneralDensity
public import Mathlib.Order.Filter.Finite

/-!
# Upper densities along arbitrary finite-set sequences

The complement-density property holds for the limsup of relative counts
along every sequence of nonempty finite sets. No Følner assumption is needed
for this counting argument. Consequently it applies, in particular, to the
relative-count limsup along any specified additive or multiplicative Følner
sequence, without introducing or presupposing any amenability theorem.
-/

@[expose] public section
noncomputable section

namespace NilBohr.SequenceDensity

open GeneralDensity

/-- The relative count in one term of a finite-set sequence. -/
def ratio (F : ℕ → Finset ℕ) (A : Set ℕ) (N : ℕ) : ℝ := by
  classical
  exact ((F N).filter fun n => n ∈ A).card / ((F N).card : ℝ)

/-- Upper density along a specified finite-set sequence. -/
def upperDensityAlong (F : ℕ → Finset ℕ) (A : Set ℕ) : ℝ :=
  Filter.limsup (ratio F A) Filter.atTop

theorem ratio_nonneg (F : ℕ → Finset ℕ) (A : Set ℕ) (N : ℕ) :
    0 ≤ ratio F A N := by
  unfold ratio
  positivity

theorem ratio_le_one (F : ℕ → Finset ℕ) (A : Set ℕ) (N : ℕ) :
    ratio F A N ≤ 1 := by
  classical
  by_cases hzero : (F N).card = 0
  · simp [ratio, hzero]
  · have hpos : (0 : ℝ) < (F N).card := by
      exact_mod_cast (Nat.pos_of_ne_zero hzero)
    apply (div_le_iff₀ hpos).mpr
    simpa only [one_mul] using (show
      (((F N).filter fun n => n ∈ A).card : ℝ) ≤ (F N).card by
        exact_mod_cast Finset.card_filter_le (F N) (fun n => n ∈ A))

/-- At every finite nonempty sample, some color complement occupies at
least the fraction `1-1/r`. The selected color may depend on this sample. -/
theorem exists_color_complement_finite_ratio
    (F : Finset ℕ) (hF : F.Nonempty) {r : ℕ} (hr : 0 < r)
    (coloring : ℕ → Fin r) :
    ∃ e : Fin r, 1 - 1 / (r : ℝ) ≤
      ((F.filter fun n => coloring n ≠ e).card : ℝ) / F.card := by
  classical
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hFR : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.mpr hF
  have hnonempty : (Finset.univ : Finset (Fin r)).Nonempty :=
    ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  have havg : (F.card : ℝ) ≤
      (Finset.univ : Finset (Fin r)).card • ((F.card : ℝ) / r) := by
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by field_simp [ne_of_gt hrR])
  obtain ⟨e, _, he⟩ := Finset.exists_card_fiber_le_of_card_le_nsmul
    (s := F) (t := Finset.univ) (f := coloring)
    (b := (F.card : ℝ) / r) hnonempty havg
  refine ⟨e, ?_⟩
  have hpartR : ((F.filter fun n => coloring n = e).card : ℝ) +
      ((F.filter fun n => coloring n ≠ e).card : ℝ) = (F.card : ℝ) := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := F) (fun n => coloring n = e)
  apply (le_div_iff₀ hFR).mpr
  have heq : (1 - 1 / (r : ℝ)) * (F.card : ℝ) =
      (F.card : ℝ) - (F.card : ℝ) / r := by ring
  rw [heq]
  linarith

/-- One fixed color complement has the claimed upper density. Finite
pigeonhole is applied before taking the limsup, so the color is not allowed
to vary with the subsequence index in the conclusion. -/
theorem upperDensityAlong_complementDensityProperty
    (F : ℕ → Finset ℕ) (hF : ∀ N, (F N).Nonempty) :
    ComplementDensityProperty (upperDensityAlong F) := by
  intro r hr coloring
  have hfreq : ∃ᶠ N in Filter.atTop, ∃ e : Fin r,
      1 - 1 / (r : ℝ) ≤ ratio F {n | coloring n ≠ e} N := by
    apply Filter.frequently_atTop.mpr
    intro N
    refine ⟨N, le_rfl, ?_⟩
    simpa only [ratio, Set.mem_ofPred_eq] using
      exists_color_complement_finite_ratio (F N) (hF N) (by omega : 0 < r) coloring
  obtain ⟨e, he⟩ := Filter.frequently_exists.mp hfreq
  refine ⟨e, ?_⟩
  have hbounded : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (ratio F {n | coloring n ≠ e}) :=
    Filter.isBoundedUnder_of ⟨1, ratio_le_one F _⟩
  exact Filter.le_limsup_of_frequently_le he hbounded

/-- The fixed-density recurrence theorem for limsup relative counts along
any sequence of nonempty finite sets. No external density theorem is used. -/
theorem densityLargeFor_sequence_nilBohrRecurrent
    (F : ℕ → Finset ℕ) (hF : ∀ N, (F N).Nonempty)
    {S : Set ℕ} {δ : ℝ} (hδpos : 0 < δ) (hδone : δ < 1)
    (hS : DensityLargeFor (upperDensityAlong F) S δ) : NilBohrRecurrent S :=
  densityLargeFor_nilBohrRecurrent (upperDensityAlong F)
    (upperDensityAlong_complementDensityProperty F hF) hδpos hδone hS

end NilBohr.SequenceDensity
