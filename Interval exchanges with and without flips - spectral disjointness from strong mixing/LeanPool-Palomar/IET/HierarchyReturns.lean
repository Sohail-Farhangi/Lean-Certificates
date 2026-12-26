module

public import IET.HierarchyGram

/-!
# From a numerical covariance at marked returns to Fourier transport

The index, phase, and shrinking estimate in the delta argument are
computed here, rather than imposed as extra return assumptions.
-/

@[expose] public section
noncomputable section

namespace IET.Hierarchy

open IET.Boundary IET.Prefix Filter MeasureTheory
open scoped Topology

variable {Γ ι α : Type*} [AddCommGroup Γ] [Fintype ι] [DecidableEq ι]

/-- Data at a sequence of marked returns. The covariance is an a.e.
identity of numerical traces, not a statement about Fourier coefficients.
The clock data express the relation of the marked periods to the initial
periods and the increase of the time scale. -/
structure Marked (g : ι → α → ℤ) (f : ℕ → ι → List ι) (p : ℕ → ι → ℝ)
    (π : (α → ℤ) →+ Γ) (r : Γ →+ ℝ) (θ : Phase (α → ℤ))
    (ν : Measure (Phase Γ)) (J : Phase Γ → Matrix ι ι ℂ) where
  level : ℕ → ℕ
  goes : Tendsto level atTop atTop
  D : ℕ → Γ ≃+ Γ
  t : ℕ → Γ →+ ℝ
  marked : ∀ v, Tendsto (fun n => t n v) atTop (𝓝 (r v))
  b : ℕ → ℝ
  grows : Tendsto b atTop atTop
  clock : ∀ n v, t n v = r (D n v) / b n
  ψ : ℕ → Phase Γ
  initial : Phase Γ → ℂ
  F : ℕ → Phase Γ → ℂ
  integ : Integrable initial ν
  integrable : ∀ n, Integrable (F n) ν
  mass : coefficient ν initial 0 = 1
  returns : Tendsto (fun n => ∫ χ, ‖F n χ - initial χ‖ ∂ν) atTop (𝓝 0)
  covariance : ∀ n, ∀ᵐ χ ∂ν,
    (gram π θ χ g (towerWords f (level n)) (p (level n)) * J χ).trace =
      F n (phaseMap (D n) (ψ n) χ)

variable [Fintype α] [Countable Γ]
  {g : ι → α → ℤ} {f : ℕ → ι → List ι} {p : ℕ → ι → ℝ}
  {π : (α → ℤ) →+ Γ} {r : Γ →+ ℝ} {θ : Phase (α → ℤ)}
  {ν : Measure (Phase Γ)} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  {J : Phase Γ → Matrix ι ι ℂ}

/-- Pull a character through the affine change of torus coordinates and
integrate the prefix Gram identity. -/
def Marked.toReturnData (M : Marked g f p π r θ ν J) (hr : Function.Injective r)
    (hi : ∀ i j, Integrable (fun χ => J χ i j) ν) {C : ℝ}
    (hcone : ∀ n v, approximant g f p n v ≠ 0 → ∀ e, |(v e : ℝ)| ≤ C * |r (π v)|)
    (hlim : ∀ v i j, Tendsto (fun n => approximant g f p n v i j)
      atTop (𝓝 (forwardLimit g f p v i j))) :
    ReturnData π r (forwardLimit g f p) (matrixCoeff ν J) C (twist θ) ν where
  L n := approximant g f p (M.level n)
  cone n := hcone (M.level n)
  limit v i j := (hlim v i j).comp M.goes
  t := M.t
  marked := M.marked
  u v n := (M.D n).symm v
  nonzero v hv n := fun he => hv ((M.D n).symm.injective (he.trans (map_zero _).symm))
  zero n := map_zero _
  shrink v := by
    simp only [M.clock, AddEquiv.apply_symm_apply]
    exact tendsto_const_nhds.div_atTop M.grows
  phase v n := wave ((M.D n).symm v) (M.ψ n)
  unit _ _ := wave_unit _ _
  trivial n := by rw [map_zero, wave_zero]
  f := M.initial
  F := M.F
  integ := M.integ
  integrable := M.integrable
  mass := M.mass
  returns := M.returns
  transport v n := by
    refine affine_trace π (twist θ) _ (approximant_finite g f p (M.level n))
      J hi (M.F n) (M.integrable n) _ (phaseMap_preserving r hr (M.D n) (M.ψ n))
      ?_ v _ _ (fun χ => wave_pull (M.D n) (M.ψ n) χ v)
    simpa only [laurent_approximant] using M.covariance n

end IET.Hierarchy

end
