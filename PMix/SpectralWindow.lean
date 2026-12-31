module

public import PMix.SpectralFloor

/-! # Uniform pulse length, including bounded initial scales -/

@[expose] public section
noncomputable section
open MeasureTheory Mixing
namespace PMix.Tower

variable {G H : Type*} [Group G] [IsMulCommutative G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {U : G →* (H ≃ₗᵢ[ℂ] H)}
  {E : Set (RepresentationSpectrum U)} {ν : RepresentationSpectrum U → ℝ}
  {γ : ℕ → G} {S C ω : ℝ}

theorem choose_pulse (hturn : ∀ z ∈ E, ∀ j : ℕ,
    spectralCoefficient U (γ j) z = phase (ν z * j))
    (hclose : ∀ z ∈ E, |ν z - ω| ≤ S⁻¹)
    (hs : 0 < S) (hc : 1 ≤ C) {h : ℕ} (hh : (h:ℝ) ≤ C * S) :
    ∃ M : ℕ, M ≤ h ∧ (h:ℝ) ≤ M * (16*C) ∧ PhaseWindow U γ E M ω := by
  let n := max 1 ⌊S/8⌋₊
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (le_max_left 1 ⌊S/8⌋₊)
  have hsn : S ≤ 16 * n := by
    have hf := Nat.lt_floor_add_one (S/8)
    have hle : (⌊S/8⌋₊ : ℝ) ≤ n := by exact_mod_cast (le_max_right 1 ⌊S/8⌋₊)
    linarith only [hn,hf,hle]
  let M := min h n
  refine ⟨M,min_le_left _ _,?_,?_⟩
  · rcases le_total h n with h₁ | h₁
    · rw [show M = h from min_eq_left h₁]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [hc])
    rw [show M = n from min_eq_right h₁]
    linarith only [hh,mul_le_mul_of_nonneg_left hsn (zero_le_one.trans hc)]
  intro z hz
  by_cases hM : M ≤ 1
  · refine ⟨ω, by norm_num, ?_⟩
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [hturn z hz, show j = 0 by omega, Nat.cast_zero,mul_zero,mul_zero]
  refine ⟨ν z, ?_, fun j _ ↦ hturn z hz j⟩
  have hn' : M ≤ ⌊S/8⌋₊ :=
    (le_max_iff.mp (show M ≤ max 1 ⌊S/8⌋₊ from min_le_right _ _)).resolve_left hM
  have hle := (Nat.cast_le.mpr hn').trans (Nat.floor_le (by positivity : 0 ≤ S/8))
  apply (mul_le_mul hle (hclose z hz) (abs_nonneg _) (by positivity)).trans
  exact le_of_eq (by field_simp)

variable {A : Type*} [Fintype A] {F : ℝ → ℕ → A → A → ℂ} {f : H}
  {bad : ℝ → ℕ → Prop} {p s m K : ℕ} {τ b R D : ℝ}

/-- The small-interval bound including the loss incurred between s and m. -/
theorem spectral_window (L : FloorExpansion (fun j ↦ U (γ j)) ω f (fun a ↦ F ω m a))
    (hE : MeasurableSet E) (hturn : ∀ z ∈ E, ∀ j : ℕ,
      spectralCoefficient U (γ j) z = phase (ν z * j))
    (hrow : ∀ z ∈ E, ∀ J, (∑ v ∈ L.occ J, phase (ν z * v)) =
      (L.height J : ℂ) * F (ν z) m J L.initial / L.initialHeight)
    (hclose : ∀ z ∈ E, |ν z - ω| ≤ S⁻¹)
    (hs : 0 < S) (hc : 1 ≤ C) (hh : ∀ J, (L.height J : ℝ) ≤ C * S)
    (hps : p ≤ s) (hsm : s ≤ m)
    (hfac : ∀ z ∈ E, Factors (F (ν z)) (bad (ν z)) p K (ν z) τ b)
    (hcnt : ∀ z ∈ E, D ≤ violations (bad (ν z)) s m)
    (hR : 0 ≤ R) (hinit : ∀ z ∈ E, AllRows (F (ν z)) s R) :
    (vectorSpectralMeasure U f).real E ≤ 4^(Fintype.card A) *
      (4 * (16*C * (Real.exp (4*b*τ^2 - (4*b*τ^2/K) * D) * R))^2) := by
  refine spectral_floor (P := fun t ↦ F t m) L hE hturn hrow
    (mul_nonneg (Real.exp_pos _).le hR) ?_
    (fun J ↦ choose_pulse hturn hclose hs hc (hh J))
  intro z hz J
  have hF := hfac z hz
  have hq : 0 ≤ 4*b*τ^2/K := div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hF.weight.le) (sq_nonneg _)) (Nat.cast_nonneg _)
  exact (hF.loss hps hsm hR (hinit z hz) J).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (hcnt z hz) hq) _)) hR)

end PMix.Tower
