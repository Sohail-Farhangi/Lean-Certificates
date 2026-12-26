module

public import IET.MassPhase

/-! # Terminal presentations are consequences of the source data -/

@[expose] public section
noncomputable section
namespace IET.Mass

open IET.Boundary IET.Hierarchy IET.Prefix Filter MeasureTheory

variable {Z Γ α ι : Type*} [AddCommGroup Γ] [Fintype ι] [DecidableEq ι]
  {r : Z → Γ →+ ℝ} {z : Z} {S : Z → Z} {T : Z × Phase Γ → Z × Phase Γ}
  {F : ℕ → Z × Phase Γ → Matrix ι ι ℂ} {H : ℝ}

/-- The bound on a whole parent word in the original clock. -/
def Presentation.Roofs (P : Presentation α r S T F z) (H : ℝ) : Prop :=
  ∀ n i, r z (P.π (gain P.g (towerWords P.f n i))) ≤ P.b n * H

def Presentation.terminal (P : Presentation α r S T F z)
    (hroof : P.Roofs H) (n : ℕ) (U : Z × Phase Γ → Z × Phase Γ)
    (hU : Function.LeftInverse U T) :
    TerminalProduct (α → ℤ) (r (S^[n] z)) H
      (fun χ => F n (U^[n] (S^[n] z, χ))) where
  g := P.g
  words := towerWords P.f n
  w j := P.b n * P.p n j
  v := P.p 0
  b := P.b n
  π := terminalMap P.π (P.D n)
  θ := terminalTwist P.π P.θ (P.D n) (P.ψ n)
  R := (r z).comp P.π
  positive := P.scale n
  letters := P.letters
  clock v := by
    change r z (P.π v) = P.b n * r (S^[n] z) ((P.D n).symm (P.π v))
    rw [P.clock, AddEquiv.apply_symm_apply, mul_div_cancel₀ _ (P.scale n).ne']
  roofs := hroof n
  realize χ := by
    let φ := inversePhase (P.D n) (P.ψ n) χ
    have he : T^[n] (z, φ) = (S^[n] z, χ) := by
      rw [P.phases, phase_inverse]
    rw [← he, hU.iterate n, P.realize, product_terminal]

variable [MeasurableSpace Z] {η : Measure Z}

/-- Pull back a conull set of source presentations. No measurable
choice of these presentations is required. -/
theorem terminal_ae (α : Type*) {S : Z ≃ᵐ Z} (hS : MeasurePreserving S η η)
    (U : Z × Phase Γ → Z × Phase Γ) (hU : Function.LeftInverse U T)
    (hp : ∀ᵐ z ∂η, ∃ P : Presentation α r S T F z, P.Roofs H) (n : ℕ) :
    ∀ᵐ z ∂η, Nonempty
      (TerminalProduct (α → ℤ) (r z) H (fun χ => F n (U^[n] (z, χ)))) := by
  have hS' : MeasurePreserving S.symm η η := MeasurePreserving.symm S hS
  filter_upwards [(hS'.iterate n).quasiMeasurePreserving.ae hp] with z hz
  obtain ⟨P, hP⟩ := hz
  have ht := P.terminal hP n U hU
  have he : Function.LeftInverse S S.symm := S.apply_symm_apply
  rw [he.iterate n z] at ht
  exact ⟨ht⟩

end IET.Mass
end
