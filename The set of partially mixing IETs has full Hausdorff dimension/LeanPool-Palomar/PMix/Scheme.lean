module

public import PMix.Coding
public import PMix.SectionMap
public import PMix.EvenReduction
public import PMix.Alignment

/-! # Linking the path and dynamical estimates to Theorem A
The estimates needed from the special induction paths are formulated separately
from the consequences proved here. Nothing postulates that such paths exist.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace PMix

/-- The scalar form of the alignment estimates needed in §§11–15.
One uniform gap from full alignment, with possibly different attainable
near-return masses for different limits of correlations, suffices. -/
structure AlignmentData (T : ℝ → ℝ) : Prop where
  positive : ∃ r : ℝ, 0 < r ∧ AttainsNear T r
  bound : ∃ z : ℝ, z < 1 ∧
    ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
      ∀ x : ℝ, MapClusterPt x atTop (corr T A B) →
        ∃ r : ℝ, r ≤ z ∧ AttainsNear T r ∧ (1-r) * μ.real A * μ.real B ≤ x

theorem AlignmentData.realize {T : ℝ → ℝ} (h : AlignmentData T)
    (ht : MeasurePreserving T μ μ) : simultaneous T := by
  obtain ⟨z,hz,hl⟩ := h.bound
  refine simultaneous_of_alignments ht ?_ h.positive ?_
  · refine ⟨min (1-z) (1/2), lt_min (by linarith) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), pm_iff_cluster.mpr ?_⟩
    intro A B hA hB x hx
    obtain ⟨r,hr,_,he⟩ := hl A B hA hB x hx
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (sub_le_sub_left hr _)) measureReal_nonneg)
      measureReal_nonneg) he
  · intro A B hA hB x hx
    obtain ⟨r,_,hr,he⟩ := hl A B hA hB x hx
    exact ⟨r,hr,he⟩

open PMix.Tree PMix.SectionMap

/-- Data for a single accuracy and a fixed even order. No dimension
inequality, partial mixing or rigidity conclusion is included in the data. -/
structure Scheme (n : ℕ) (A : Type) [Fintype A] [MeasurableSpace A] where
  D : Avoidance A
  E : ℝ
  test : D.Windows E
  G : D.Coding E ((n : ℝ)+1) (Fin (n+2) → ℝ)
  M : Matrix (Fin (n+2)) (Fin (n+2)) ℝ
  invertible : IsUnit M
  col : ∀ j, 0 < ∑ i, M i j
  simplex_mem : ∀ ω ∈ D.survivors, G.code ω ∈ simplex (n+2)
  norm : ∀ ω ∈ D.survivors, Normalized (project M (G.code ω))
  comparison : ∀ ω ∈ D.survivors, AlignmentData (exchange (evenOrder n) (project M (G.code ω)))

theorem Scheme.lower {n : ℕ} {A : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (S : Scheme n A) :
    ENNReal.ofReal (n + 1 - S.G.b / S.G.a) ≤ dimH (lengths (evenOrder n) false simultaneous) := by
  have h := Avoidance.dimH_surviving S.test S.G
  have hincl : S.G.code '' S.D.survivors ⊆ simplex (n+2) := by
    rintro _ ⟨ω,hω,rfl⟩
    exact S.simplex_mem ω hω
  rw [← dimH_project S.invertible S.col hincl] at h
  refine h.trans (dimH_mono ?_)
  rintro _ ⟨_,⟨ω,hω,rfl⟩,rfl⟩
  exact ⟨S.norm ω hω, by simp, (S.comparison ω hω).realize
    (exchange_preserves _ (S.norm ω hω))⟩

/-- A sufficiency criterion, not an assertion of existence. -/
def SmallLossSchemes : Prop :=
  ∀ n : ℕ, 2 ≤ n → Even n → ∀ ε : ℝ, 0 < ε →
    ∃ (m : ℕ) (S : Scheme n (Fin m)), S.G.b / S.G.a < ε

theorem even_of_schemes (h : SmallLossSchemes) : EvenLower := by
  intro n hn he
  let u := dimH (lengths (evenOrder n) false simultaneous)
  by_contra! hlt
  change u < _ at hlt
  have hut : u ≠ ⊤ := (hlt.trans_le le_top).ne
  have hreal := ENNReal.toReal_strict_mono (by finiteness) hlt
  rw [ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one] at hreal
  obtain ⟨m,S,hS⟩ := h n hn he (n + 1 - u.toReal) (sub_pos.mpr hreal)
  have ht : ENNReal.ofReal (n + 1 - S.G.b / S.G.a) ≤ u := S.lower
  have hr := ENNReal.toReal_mono hut ht
  rw [ENNReal.toReal_ofReal (by linarith [ENNReal.toReal_nonneg (a := u)])] at hr
  linarith

theorem theoremA_of_schemes (h : SmallLossSchemes) : TheoremA :=
  theoremA_of_even (even_of_schemes h)

end PMix
