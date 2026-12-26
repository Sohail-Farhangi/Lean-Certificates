module

public import IET.MassPresentation

/-! # Re-expressing a prefix product on the terminal torus -/

@[expose] public section
noncomputable section
namespace IET.Mass

open IET.Boundary IET.Hierarchy IET.Prefix Mixing

variable {Δ Γ ι : Type*} [AddCommGroup Δ] [AddCommGroup Γ]

/-- Pull a phase back along the projected gain homomorphism. -/
def pullPhase (π : Δ →+ Γ) (ψ : Phase Γ) : Phase Δ := by
  let _ : TopologicalSpace (Multiplicative Γ) := ⊥
  let _ : DiscreteTopology (Multiplicative Γ) := ⟨rfl⟩
  let _ : TopologicalSpace (Multiplicative Δ) := ⊥
  let _ : DiscreteTopology (Multiplicative Δ) := ⟨rfl⟩
  let L : Multiplicative Δ →ₜ* Multiplicative Γ :=
    ⟨π.toMultiplicative, continuous_of_discreteTopology⟩
  exact PontryaginDual.map L ψ

theorem wave_pullPhase (π : Δ →+ Γ) (ψ : Phase Γ) (v : Δ) :
    wave v (pullPhase π ψ) = wave (π v) ψ := rfl

theorem wave_dualLift (D : Γ ≃+ Γ) (χ : Phase Γ) (v : Γ) :
    wave v (dualLift D χ) = wave (D v) χ := rfl

theorem wave_phase_mul (v : Γ) (ψ χ : Phase Γ) :
    wave v (ψ * χ) = wave v ψ * wave v χ :=
  Circle.coe_mul (dualEvaluation (Multiplicative.ofAdd v) ψ)
    (dualEvaluation (Multiplicative.ofAdd v) χ)

theorem dualLift_symm (D : Γ ≃+ Γ) (χ : Phase Γ) :
    dualLift D (dualLift D.symm χ) = χ := by
  let _ : TopologicalSpace (Multiplicative Γ) := ⊥
  apply PontryaginDual.ext
  intro t
  obtain ⟨v, rfl⟩ := Multiplicative.ofAdd.surjective t
  change χ (.ofAdd (D.symm (D v))) = χ (.ofAdd v)
  rw [D.symm_apply_apply]

def inversePhase (D : Γ ≃+ Γ) (ψ χ : Phase Γ) : Phase Γ :=
  dualLift D.symm (ψ⁻¹ * χ)

theorem phase_inverse (D : Γ ≃+ Γ) (ψ χ : Phase Γ) :
    phaseMap D ψ (inversePhase D ψ χ) = χ := by
  rw [phaseMap, inversePhase, dualLift_symm, mul_inv_cancel_left]

def terminalMap (π : Δ →+ Γ) (D : Γ ≃+ Γ) : Δ →+ Γ :=
  D.symm.toAddMonoidHom.comp π

def terminalTwist (π : Δ →+ Γ) (θ : Phase Δ) (D : Γ ≃+ Γ) (ψ : Phase Γ) : Phase Δ :=
  θ * pullPhase (terminalMap π D) ψ⁻¹

theorem phase_terminal (π : Δ →+ Γ) (θ : Phase Δ) (D : Γ ≃+ Γ) (ψ χ : Phase Γ) (v : Δ) :
    phase π θ (inversePhase D ψ χ) (.ofAdd v) =
      phase (terminalMap π D) (terminalTwist π θ D ψ) χ (.ofAdd v) := by
  change wave v θ * wave (π v) (inversePhase D ψ χ) =
    wave v (terminalTwist π θ D ψ) * wave (terminalMap π D v) χ
  rw [inversePhase, wave_dualLift, wave_phase_mul, terminalTwist, wave_phase_mul,
    wave_pullPhase, mul_assoc]
  rfl

theorem product_terminal [DecidableEq ι] (π : Δ →+ Γ) (θ : Phase Δ)
    (D : Γ ≃+ Γ) (ψ χ : Phase Γ) (g : ι → Δ) (f : ι → List ι) :
    product π θ (inversePhase D ψ χ) g f =
      product (terminalMap π D) (terminalTwist π θ D ψ) χ g f := by
  unfold product
  simp only [phase_terminal]

end IET.Mass
end
