module

public import PMix.TowerPulse
public import PMix.TowerMultiplier

/-! # Spectral mass of a bottom pulse

The clock γ can be discrete or continuous; γ j is the group element
translating by j steps of the chosen pulse height. Only its characters on
the tested set must be parametrized, and no choice of a global argument
on the spectrum is required.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory Mixing
namespace PMix.Tower
variable {G H : Type*} [Group G] [IsMulCommutative G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (U : G →* (H ≃ₗᵢ[ℂ] H))

def poly (γ : ℕ → G) (s : Finset ℕ) (c : ℕ → ℂ) : C(RepresentationSpectrum U,ℂ) :=
  ∑ j ∈ s, c j • spectralCoefficient U (γ j)

theorem poly_apply (γ : ℕ → G) (s : Finset ℕ) (c : ℕ → ℂ) (z : RepresentationSpectrum U) :
    poly U γ s c z = ∑ j ∈ s, c j * spectralCoefficient U (γ j) z := by
  simp only [poly,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]

theorem poly_op (γ : ℕ → G) (s : Finset ℕ) (c : ℕ → ℂ) (x : H) :
    spectralCalculus U (poly U γ s c) x = ∑ j ∈ s, c j • U (γ j) x := by
  simp only [poly,map_sum,map_smul,spectralCalculus_spectralCoefficient,
    _root_.sum_apply,_root_.smul_apply]
  rfl

variable {U} {γ : ℕ → G} {h : ℕ} {ω : ℝ} {x : H} {E : Set (RepresentationSpectrum U)}

def PhaseWindow (U : G →* (H ≃ₗᵢ[ℂ] H)) (γ : ℕ → G)
    (E : Set (RepresentationSpectrum U)) (h : ℕ) (ω : ℝ) : Prop :=
  ∀ z ∈ E, ∃ t : ℝ, h * |t-ω| ≤ 1/8 ∧
    ∀ j ∈ range h, spectralCoefficient U (γ j) z = phase (t*j)

theorem PhaseWindow.lower (hw : PhaseWindow U γ E h ω) :
    ∀ z ∈ E, (h : ℝ)/2 ≤ ‖poly U γ (range h) (fun j ↦ phase (-(ω*j))) z‖ := by
  intro z hz
  obtain ⟨t,ht,he⟩ := hw z hz
  rw [poly_apply]
  refine (pulse_lower ht).trans_eq (congrArg norm (sum_congr rfl fun j hj ↦ ?_))
  rw [he j hj, ← phase_add]
  congr 1
  ring

theorem PhaseWindow.bottom (hw : PhaseWindow U γ E h ω)
    (hE : MeasurableSet E) (hp : OrthogonalPulse (fun j ↦ U (γ j)) x h) :
    ((h:ℝ)/2)^2 * (vectorSpectralMeasure U x).real E ≤ (h:ℝ) * ‖x‖^2 := by
  refine (multiplier_lower U x _ hE (by positivity : 0 ≤ (h:ℝ)/2) hw.lower).trans_eq ?_
  rw [poly_op]
  exact hp.energy ω

theorem PhaseWindow.reconstructed (hw : PhaseWindow U γ E h ω)
    (hE : MeasurableSet E) (hp : OrthogonalPulse (fun j ↦ U (γ j)) x h)
    (hb : (h:ℝ) * ‖x‖^2 ≤ 1) {R : ℝ}
    {p : C(RepresentationSpectrum U,ℂ)} (hr : ∀ z ∈ E, ‖p z‖ ≤ h * R) :
    (vectorSpectralMeasure U (spectralCalculus U p x)).real E ≤ 4 * R^2 := by
  have hv := (hw.bottom hE hp).trans hb
  apply (multiplier_upper U x p hE hr).trans
  linarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg R)]

end PMix.Tower
