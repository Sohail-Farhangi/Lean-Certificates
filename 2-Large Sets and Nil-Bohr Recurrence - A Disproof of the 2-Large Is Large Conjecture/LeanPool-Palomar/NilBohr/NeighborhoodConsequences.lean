module

public import NilBohr.Theorems

/-!
# Fixed and shrinking nil-Bohr neighborhoods

Monotonicity of the shrinking neighborhoods and the fixed-neighborhood
extremal-number conclusion stated in the abstract.
-/

@[expose] public section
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
