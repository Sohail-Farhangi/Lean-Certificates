module

public import NilBohr.FurtherQuestions

/-!
# The fixed-length density-to-color implication in the introduction

This isolates the assertion that `(delta,k)`-Szemeredi-largeness implies
`(floor (1/delta),k)`-van der Waerden largeness, including the endpoint
where `1/delta` is an integer.
-/

@[expose] public section
noncomputable section

namespace NilBohr

def DensityLargeAtLength (S : Set ℕ) (δ : ℝ) (k : ℕ) : Prop :=
  ∀ A : Set ℕ, UpperDensityAtLeast A δ →
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
      ∀ j : ℕ, j < k → a + j * d ∈ A

def ColorLargeAtLength (S : Set ℕ) (r k : ℕ) : Prop :=
  ∀ c : ℕ → Fin r,
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ d ∈ S ∧
      ∀ j : ℕ, j < k → c (a + j * d) = c a

theorem densityLargeAtLength_colorLargeAtLength {S : Set ℕ} {δ : ℝ} {r k : ℕ}
    (hr : 0 < r) (hk : 0 < k) (hδr : δ ≤ 1 / (r : ℝ))
    (hS : DensityLargeAtLength S δ k) : ColorLargeAtLength S r k := by
  intro c
  obtain ⟨e, he⟩ := exists_color_upperDensity hr c
  obtain ⟨a, d, ha, hd, hdS, hAP⟩ := hS _ (he.mono hδr)
  have hstart : c a = e := by simpa using hAP 0 hk
  exact ⟨a, d, ha, hd, hdS, fun j hj => (hAP j hj).trans hstart.symm⟩

theorem densityLargeAtLength_floor_reciprocal {S : Set ℕ} {δ : ℝ} {k : ℕ}
    (hδ : 0 < δ) (hδone : δ ≤ 1) (hk : 0 < k)
    (hS : DensityLargeAtLength S δ k) :
    ColorLargeAtLength S (Nat.floor (1 / δ)) k := by
  have hrecip : 1 ≤ 1 / δ := (le_div_iff₀ hδ).mpr (by simpa using hδone)
  have hr : 0 < Nat.floor (1 / δ) := Nat.floor_pos.mpr hrecip
  have hrR : (0 : ℝ) < Nat.floor (1 / δ) := by exact_mod_cast hr
  have hfloor := Nat.floor_le (show 0 ≤ 1 / δ by positivity)
  have hδr : δ ≤ 1 / (Nat.floor (1 / δ) : ℝ) := by
    apply (le_div_iff₀ hrR).mpr
    have h := (le_div_iff₀ hδ).mp hfloor
    nlinarith
  exact densityLargeAtLength_colorLargeAtLength hr hk hδr hS

end NilBohr
