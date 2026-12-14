module

public import NilBohr.MainTheorem

/-!
# The Bohr special case

These theorems cover the conclusions of Theorems 1.4 and 1.5, and a
coefficient-uniform linear-rate coloring consequence. They do not assert the
specific double-exponential dimension estimates discussed in Section 2.
-/

@[expose] public section
noncomputable section

namespace NilBohr

def BohrRecurrent (S : Set ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ α : Fin m → ℝ, ∀ ε : ℝ, 0 < ε →
    ∃ d : ℕ, 0 < d ∧ d ∈ S ∧ ∀ i, integerDistance (α i * (d : ℝ)) < ε

theorem NilBohrRecurrent.bohrRecurrent {S : Set ℕ} (hS : NilBohrRecurrent S) :
    BohrRecurrent S := by
  intro m hm α ε hε
  let P : Fin m → SpecialGP := fun i => .atom (α i) 1 (by decide)
  obtain ⟨d, hd, hdS, hb⟩ := hS m hm P ε hε
  refine ⟨d, hd, hdS, ?_⟩
  intro i
  simpa only [P, SpecialGP.eval, pow_one] using hb i

/-- Theorem 1.5, as a consequence of the proved nil-Bohr theorem. -/
theorem twoLarge_bohrRecurrent {S : Set ℕ} (hS : TwoLarge S) : BohrRecurrent S :=
  (twoLarge_nilBohrRecurrent MainTheorem.polychromaticApproximation hS).bohrRecurrent

/-- The one-dimensional conclusion recorded in Theorem 1.4. -/
theorem twoLarge_one_frequency {S : Set ℕ} (hS : TwoLarge S)
    (α ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℕ, 0 < d ∧ d ∈ S ∧ integerDistance (α * (d : ℝ)) < ε := by
  obtain ⟨d, hd, hdS, hb⟩ := twoLarge_bohrRecurrent hS 1 (by decide) (fun _ => α) ε hε
  exact ⟨d, hd, hdS, hb 0⟩

/-- The linear case has a coefficient-uniform `C/k` approximation rate. -/
theorem uniform_bohr_coloring (r m : ℕ) (hr : 2 ≤ r) (hm : 0 < m) :
    ∃ C > (0 : ℝ), ∃ k₀ : ℕ, 2 ≤ k₀ ∧
      ∀ α : Fin m → ℝ, ∃ c : ℕ → Fin r,
      ∀ a d k : ℕ, 0 < a → 0 < d → k₀ ≤ k → OmitsColor c a d k →
        ∀ i, integerDistance (α i * (d : ℝ)) ≤ C / (k : ℝ) := by
  obtain ⟨C, hC, k₀, hk₀, hc⟩ :=
    MainTheorem.polychromaticApproximation r m 1 hr hm (by decide)
  refine ⟨C, hC, k₀, hk₀, ?_⟩
  intro α
  let P : Fin m → SpecialGP := fun i => .atom (α i) 1 (by decide)
  obtain ⟨c, hcolor⟩ := hc P (by intro i; exact le_rfl)
  refine ⟨c, ?_⟩
  intro a d k ha hd hk homit i
  simpa only [P, SpecialGP.degree, SpecialGP.eval, pow_one] using
    hcolor a d k ha hd hk homit i

/-- A two-color blocking threshold uniform over the frequencies. The
coloring works for all sufficiently long progressions simultaneously. -/
theorem uniform_bohr_blocking (m : ℕ) (hm : 0 < m) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ α : Fin m → ℝ, ∃ c : ℕ → Fin 2,
      ∀ a d k : ℕ, 0 < a → 0 < d → K ≤ k →
        (∀ j : ℕ, j < k → c (a + j * d) = c a) →
          ∀ i, integerDistance (α i * (d : ℝ)) < ε := by
  obtain ⟨C, hC, k₀, hk₀, hc⟩ := uniform_bohr_coloring 2 m (by decide) hm
  obtain ⟨T, hT⟩ := exists_nat_gt (C / ε)
  let K := max k₀ T
  have hkK : k₀ ≤ K := Nat.le_max_left _ _
  have hTK : T ≤ K := Nat.le_max_right _ _
  refine ⟨K, hk₀.trans hkK, ?_⟩
  intro α
  obtain ⟨c, hcolor⟩ := hc α
  refine ⟨c, ?_⟩
  intro a d k ha hd hk hmono i
  have hk2 := hk₀.trans (hkK.trans hk)
  have hsize : C / ε < (k : ℝ) :=
    hT.trans_le (by exact_mod_cast (hTK.trans hk))
  have hdecay : C / (k : ℝ) < ε := by
    simpa only [pow_one] using polynomial_decay_lt hC hε hk2 (by decide : 0 < 1) hsize
  exact (hcolor a d k ha hd (hkK.trans hk) (monochromatic_omitsColor c a d k hmono) i).trans_lt hdecay

end NilBohr
