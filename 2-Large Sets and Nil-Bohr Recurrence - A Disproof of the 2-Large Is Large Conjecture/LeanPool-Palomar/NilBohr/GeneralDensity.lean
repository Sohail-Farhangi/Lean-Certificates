module

public import NilBohr.Theorems

/-!
# The abstract density variant after Theorem 1.8

Only a complement-of-one-color property is needed. Finite subadditivity by
itself is not substituted for that property. This file does not assert the
property for every possible density; the usual upper-density instance is
proved, and other density notions retain an explicit property hypothesis.
-/

@[expose] public section

noncomputable section

namespace NilBohr.GeneralDensity

open scoped BigOperators

/-- For every finite coloring, the complement of some color class has
density at least `1-1/r`. No continuity or additivity assumption is hidden. -/
def ComplementDensityProperty (density : Set ℕ → ℝ) : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ coloring : ℕ → Fin r,
    ∃ e : Fin r, 1 - 1 / (r : ℝ) ≤ density {n | coloring n ≠ e}

/-- Fixed-density Szemeredi-largeness with respect to a specified density
function. Starting points and differences are positive. -/
def DensityLargeFor (density : Set ℕ → ℝ) (S : Set ℕ) (δ : ℝ) : Prop :=
  ∀ A : Set ℕ, δ ≤ density A → ∀ k : ℕ, 2 ≤ k →
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
      ∀ j : ℕ, j < k → a + j * d ∈ A

/-- The usual upper density has the required complement property. -/
theorem upperDensity_complementDensityProperty :
    ComplementDensityProperty upperDensity := by
  intro r hr coloring
  obtain ⟨e, he⟩ := exists_color_complement_upperDensity (by omega : 0 < r) coloring
  exact ⟨e, (upperDensityAtLeast_iff _ _).mp he⟩

/-- The generalized definition specializes to the existing ordinary
upper-density definition, with the limsup equivalence proved explicitly. -/
theorem densityLargeFor_upperDensity_iff (S : Set ℕ) (δ : ℝ) :
    DensityLargeFor upperDensity S δ ↔ DensityLarge S δ := by
  constructor
  · intro h A hA
    exact h A ((upperDensityAtLeast_iff A δ).mp hA)
  · intro h A hA
    exact h A ((upperDensityAtLeast_iff A δ).mpr hA)

/-- The density remark following Theorem 1.8. Every density satisfying the
stated complement property has the same recurrence implication. The main
coloring theorem is proved, not assumed, in this statement. -/
theorem densityLargeFor_nilBohrRecurrent
    (density : Set ℕ → ℝ) (hcomp : ComplementDensityProperty density)
    {S : Set ℕ} {δ : ℝ} (hδpos : 0 < δ) (hδone : δ < 1)
    (hS : DensityLargeFor density S δ) : NilBohrRecurrent S := by
  intro m hm P ε hε
  obtain ⟨r, hr⟩ := exists_nat_gt (1 / (1 - δ))
  have hgap : 0 < 1 - δ := by linarith
  have hrecip : (1 : ℝ) < 1 / (1 - δ) := by
    apply (lt_div_iff₀ hgap).mpr
    linarith
  have hrone : (1 : ℝ) < r := hrecip.trans hr
  have hr2 : 2 ≤ r := by exact_mod_cast hrone
  have hrR : (0 : ℝ) < r := by linarith
  have hδr : δ ≤ 1 - 1 / (r : ℝ) := by
    have hmul := (div_lt_iff₀ hgap).mp hr
    have hone : 1 / (r : ℝ) < 1 - δ := (div_lt_iff₀ hrR).mpr (by nlinarith)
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
  obtain ⟨C, hC, k₀, hk₀, hcolors⟩ :=
    Theorems.polychromaticApproximation r m D hr2 hm hD
  obtain ⟨coloring, hcoloring⟩ := hcolors P hdegree
  obtain ⟨e, he⟩ := hcomp r hr2 coloring
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  let k := max k₀ N
  have hk₀k : k₀ ≤ k := Nat.le_max_left _ _
  have hNk : N ≤ k := Nat.le_max_right _ _
  have hk : 2 ≤ k := hk₀.trans hk₀k
  obtain ⟨a, d, ha, hd, hdS, hAP⟩ := hS {n | coloring n ≠ e} (hδr.trans he) k hk
  have homit : OmitsColor coloring a d k := ⟨e, hAP⟩
  refine ⟨d, hd, hdS, ?_⟩
  intro i
  have hsize : C / ε < (k : ℝ) := hN.trans_le (by exact_mod_cast hNk)
  exact (hcoloring a d k ha hd hk₀k homit i).trans_lt
    (polynomial_decay_lt hC hε hk (P i).degree_pos hsize)

end NilBohr.GeneralDensity
