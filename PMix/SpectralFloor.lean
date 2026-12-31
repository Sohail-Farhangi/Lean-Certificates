module

public import PMix.SpectralPulse
public import PMix.TowerFloor

/-! # From individual pulses to the full floor estimate

Use the existing certificate's vector spectral measure. A crude 4^d
factor when summing d columns is harmless since d is fixed. There is
no loss depending on tower height or on the tested frequency set.
-/

@[expose] public section
noncomputable section
open MeasureTheory Mixing
open scoped ENNReal
namespace PMix.Tower

variable {G H : Type*} [Group G] [IsMulCommutative G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (U : G →* (H ≃ₗᵢ[ℂ] H))

theorem spectral_add_le (x y : H) (E : Set (RepresentationSpectrum U)) :
    (vectorSpectralMeasure U (x+y)).real E ≤
      2 * ((vectorSpectralMeasure U x).real E + (vectorSpectralMeasure U y).real E) := by
  have hh := vectorSpectralMeasure_add_le U x y E
  rw [Measure.smul_apply,smul_eq_mul] at hh
  have ht : (2 : ℝ≥0∞) * (vectorSpectralMeasure U x + vectorSpectralMeasure U y) E ≠ ⊤ :=
    (ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)).ne
  have h := ENNReal.toReal_mono ht hh
  rw [ENNReal.toReal_mul,Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _)
    (measure_ne_top _ _),ENNReal.toReal_ofNat] at h
  exact h

theorem spectral_sum_le {A : Type*} {R : ℝ} (hR : 0 ≤ R)
    (s : Finset A) (f : A → H) (E : Set (RepresentationSpectrum U))
    (hf : ∀ i ∈ s, (vectorSpectralMeasure U (f i)).real E ≤ R) :
    (vectorSpectralMeasure U (∑ i ∈ s, f i)).real E ≤ 4^s.card * R := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.card_empty,pow_zero,one_mul]
    have he : (vectorSpectralMeasure U (0 : H)).real Set.univ = 0 := by
      rw [measureReal_def,vectorSpectralMeasure_mass,norm_zero]
      norm_num
    exact (measureReal_mono (Set.subset_univ E)).trans (he.trans_le hR)
  | @insert i s hi ih =>
    have hl := hf i (Finset.mem_insert_self _ _)
    have ht := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,pow_succ]
    refine (spectral_add_le U _ _ E).trans ?_
    have h₁ : R ≤ 4^s.card * R :=
      le_mul_of_one_le_left hR (one_le_pow₀ (by norm_num))
    linarith only [hl,ht,h₁]

variable {U} {A : Type*} [Fintype A] {P : ℝ → A → A → ℂ}
  {E : Set (RepresentationSpectrum U)} {ν : RepresentationSpectrum U → ℝ}
  {γ : ℕ → G} {f : H} {R ω : ℝ}

omit [IsMulCommutative G] [CompleteSpace H] in
theorem OrthogonalPulse.prefix {x : H} {h n : ℕ} (hp : OrthogonalPulse (fun j ↦ U (γ j)) x h)
    (hn : n ≤ h) : OrthogonalPulse (fun j ↦ U (γ j)) x n :=
  fun i hi j hj ↦ hp i (Finset.range_mono hn hi) j (Finset.range_mono hn hj)

theorem spectral_floor (L : FloorExpansion (fun j ↦ U (γ j)) ω f (P ω))
    (hE : MeasurableSet E) (hturn : ∀ z ∈ E, ∀ j : ℕ,
      spectralCoefficient U (γ j) z = phase (ν z * j))
    (hrow : ∀ z ∈ E, ∀ J, (∑ v ∈ L.occ J, phase (ν z * v)) =
      (L.height J : ℂ) * P (ν z) J L.initial / L.initialHeight)
    (hR : 0 ≤ R) (hsize : ∀ z ∈ E, ∀ J, rowSize (P (ν z) J) ≤ R)
    {B : ℝ} (hM : ∀ J, ∃ M : ℕ, M ≤ L.height J ∧
      (L.height J : ℝ) ≤ M * B ∧ PhaseWindow U γ E M ω) :
    (vectorSpectralMeasure U f).real E ≤
      4^(Fintype.card A) * (4 * (B*R)^2) := by
  rw [L.recover, ← Finset.card_univ]
  refine spectral_sum_le U (by positivity) _ _ _ ?_
  intro J _
  obtain ⟨M,hm,hh,hw⟩ := hM J
  have hp := (L.pulse J).prefix hm
  have ha := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (sq_nonneg _)).trans (L.area J)
  let g := fun j ↦ γ (j + L.offset)
  let q := poly U g (L.occ J) (fun _ ↦ 1)
  have hq : ∀ z ∈ E, ‖q z‖ ≤ (M : ℝ) * (B * R) := by
    intro z hz
    let H : FloorExpansion (fun j ↦ U (γ j)) (ν z) f (P (ν z)) :=
      { L with row := hrow z hz }
    have he : q z = phase (ν z * L.offset) * (∑ v ∈ L.occ J, phase (ν z * v)) := by
      rw [Finset.mul_sum]
      unfold q
      rw [poly_apply]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [one_mul,hturn z hz,Nat.cast_add,mul_add,phase_add,mul_comm]
    rw [he,norm_mul,norm_phase,one_mul, ← mul_assoc]
    exact (H.entry J (hsize z hz J)).trans (mul_le_mul_of_nonneg_right hh hR)
  have ht := hw.reconstructed hE hp ha hq
  simpa only [q,g,poly_op,one_smul] using ht

end PMix.Tower
