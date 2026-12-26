module

public import IET.LocalCells

/-! # The exact terminal fibre norm, valid across measurable time frames -/

@[expose] public section
noncomputable section
namespace IET.Mass

open IET.Boundary IET.Hierarchy Filter MeasureTheory Set
open scoped Topology Matrix

section Past

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] {μ : Measure X} {T : X ≃ᵐ X}
  {F : ℕ → X → Matrix ι ι ℂ} {A : X → Matrix ι ι ℂ}

/-- Output Gram matrix of the product started n steps in the past. -/
def pastGram (T : X ≃ᵐ X) (F : ℕ → X → Matrix ι ι ℂ) (n : ℕ) (x : X) :
    Matrix ι ι ℂ := F n (T.symm^[n] x) * (F n (T.symm^[n] x))ᴴ

theorem pastGram_step (hT : MeasurePreserving T μ μ)
    (hF : ∀ n, ∀ᵐ x ∂μ, F (n + 1) x = A (T^[n] x) * F n x) (n : ℕ) :
    ∀ᵐ x ∂μ, pastGram T F (n + 1) (T x) = A x * pastGram T F n x * (A x)ᴴ := by
  have hT' : MeasurePreserving T.symm μ μ := MeasurePreserving.symm T hT
  have hi : Function.LeftInverse T T.symm := T.apply_symm_apply
  filter_upwards [(hT'.iterate n).quasiMeasurePreserving.ae (hF n)] with x hx
  unfold pastGram
  rw [Function.iterate_succ_apply, T.symm_apply_apply, hx, hi.iterate n x,
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end Past

variable {Z Γ ι α : Type*} [AddCommGroup Γ] [Fintype ι] [DecidableEq ι]
  {m : Measure (Phase Γ)} [IsProbabilityMeasure m] [m.IsMulLeftInvariant]
  {z : Z} {r : Z → Γ →+ ℝ} {H : ℝ} {S : Z → Z}
  {T : Z × Phase Γ → Z × Phase Γ} {F : ℕ → Z × Phase Γ → Matrix ι ι ℂ}

theorem Presentation.terminal_mass (P : Presentation α r S T F z)
    (hroof : P.Roofs H) (n : ℕ) (U : Z × Phase Γ → Z × Phase Γ)
    (hU : Function.LeftInverse U T) (hr : Function.Injective (r (S^[n] z))) :
    (∫ χ, frob (F n (U^[n] (S^[n] z,χ))) ^ 2 ∂m) = Fintype.card ι := by
  let W := P.terminal hroof n U hU
  have hp (i : ι) : 0 < r (S^[n] z) (W.π (P.g i)) := by
    have he := W.letters i
    rw [W.clock] at he
    exact pos_of_mul_pos_right he W.positive.le
  simp_rw [W.realize]
  exact haar_mass_tower W.π W.θ P.g _ hr hp P.widths (P.pos 0) n (P.scale n)

section
variable [MeasurableSpace Z] {η : Measure Z}

theorem terminal_mass_ae (α : Type*) {S : Z ≃ᵐ Z} (hS : MeasurePreserving S η η)
    (U : Z × Phase Γ → Z × Phase Γ) (hU : Function.LeftInverse U T)
    (hp : ∀ᵐ z ∂η, ∃ P : Presentation α r S T F z, P.Roofs H) (n : ℕ) :
    ∀ᵐ z ∂η, (∫ χ, frob (F n (U^[n] (z,χ))) ^ 2 ∂m) = Fintype.card ι := by
  have hS' : MeasurePreserving S.symm η η := MeasurePreserving.symm S hS
  filter_upwards [(hS'.iterate n).quasiMeasurePreserving.ae hp, hp] with z hz h
  obtain ⟨P,hP⟩ := hz
  have he : Function.LeftInverse S S.symm := S.apply_symm_apply
  have hr : Function.Injective (r (S^[n] (S.symm^[n] z))) := by
    rw [he.iterate n z]
    exact h.choose.injective
  have ht := P.terminal_mass (m := m) hP n U hU hr
  rw [he.iterate n z] at ht
  exact ht

end
end IET.Mass
end
