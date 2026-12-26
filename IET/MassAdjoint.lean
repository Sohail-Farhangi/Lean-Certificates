module

public import IET.MassJoint
public import IET.MassPhase

/-! # Pullback of the adjoint data to split phase coordinates -/

@[expose] public section
noncomputable section
namespace IET.Mass

open IET.Boundary IET.Hierarchy IET.Prefix Filter MeasureTheory
open scoped ComplexConjugate

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι]
  {μ : Measure X} {ν : Measure Y} {e : X → Y}
  {F : ℕ → X → Matrix ι ι ℂ} {G : ℕ → Y → Matrix ι ι ℂ}

/-- Transport the actual L² adjoint vectors by a measure-preserving
parameterization. No injectivity of the parameterization is needed. -/
def AdjointData.pull (D : AdjointData ν G) (he : MeasurePreserving e μ ν)
    (hF : ∀ n, ∀ᵐ x ∂μ, F n x = G n (e x)) : AdjointData μ F := by
  let U : Lp ℂ 2 ν →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ e he
  have hu (f : Lp ℂ 2 ν) : ∀ᵐ x ∂μ, U f x = f (e x) :=
    Lp.coeFn_compMeasurePreserving f he
  refine {
    B := fun n x => D.B n (e x)
    w := D.w
    v := D.v
    b := D.b
    δ := D.δ
    C := D.C
    k := fun i => U (D.k i)
    kn := fun n j => U (D.kn n j)
    pos := D.pos
    widths := D.widths
    lower := D.lower
    ratios := D.ratios
    nonzero := ?_
    identity := ?_
    bound := ?_
    realize := ?_ }
  · obtain ⟨i, hi⟩ := D.nonzero
    exact ⟨i, fun h => hi (U.injective (h.trans (map_zero U).symm))⟩
  · intro n
    filter_upwards [he.quasiMeasurePreserving.ae (D.identity n),
      ae_all_iff.mpr fun i => hu (D.k i), ae_all_iff.mpr fun i => hu (D.kn n i)]
      with x hx hk hkn i
    simp only [hk, hkn, hx]
  · intro n
    simpa only [U.norm_map] using D.bound n
  · intro n
    filter_upwards [hF n, he.quasiMeasurePreserving.ae (D.realize n)] with x hx hy
    exact hx.trans hy

variable {Δ Γ : Type*} [AddCommGroup Δ] [AddCommGroup Γ] [DecidableEq ι]

omit [Fintype ι] in
/-- Splitting a full phase into a fixed twist and a Haar variable
recovers the numerical matrix used in the hierarchy. -/
theorem split_matrix (π : Δ →+ Γ) (θ : Phase Δ) (χ : Phase Γ)
    (g : ι → Δ) (w : ι → List ι) :
    matrix g (twist (θ * pullPhase π χ)) w = product π θ χ g w := by
  have he : twist (θ * pullPhase π χ) =
      fun v => phase π θ χ (.ofAdd v) := by
    funext v
    change wave v (θ * pullPhase π χ) = wave v θ * wave (π v) χ
    rw [wave_phase_mul, wave_pullPhase]
  rw [he]
  rfl

/-- Adapter for the adjoint identity in the coordinates of the full
lattice, prior to the splitting into twist and Haar phase. -/
theorem data_from_full_phase {σ : Measure (Phase Δ)}
    (π : Δ →+ Γ) (θ : X → Phase Δ) (χ : X → Phase Γ)
    (hs : MeasurePreserving (fun x => θ x * pullPhase π (χ x)) μ σ)
    (g : ι → Δ) (words : ℕ → ι → List ι)
    {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) {w : ℕ → ι → ℝ} {v : ι → ℝ}
    {δ : ℝ} (hv : ∀ i, 0 < v i) (hδ : 0 < δ)
    (hw : ∀ n i j, δ * v i ≤ w n j)
    (hF : ∀ n, ∀ᵐ x ∂μ, F n x =
      normalized (product π (θ x) (χ x) g (words n)) (w n) v (b n))
    (hd : ∃ (C : ℝ) (k : ι → Lp ℂ 2 σ) (kn : ℕ → ι → Lp ℂ 2 σ), (∃ i, k i ≠ 0) ∧
      (∀ n, ∀ᵐ ξ ∂σ, ∀ i, k i ξ =
        ∑ j, conj (matrix g (twist ξ) (words n) j i) * kn n j ξ) ∧
      (∀ n, b n * ∑ j, ‖kn n j‖ ^ 2 ≤ C)) :
    Nonempty (AdjointData μ F) := by
  obtain ⟨C, k, kn, hk, he, hkn⟩ := hd
  let B (n : ℕ) (ξ : Phase Δ) := matrix g (twist ξ) (words n)
  let P (n : ℕ) (ξ : Phase Δ) := normalized (B n ξ) (w n) v (b n)
  let D : AdjointData σ P :=
    ⟨B, w, v, b, δ, C, k, kn, hb, hv, hδ, hw, hk, he, hkn, fun _ => .of_forall fun _ => rfl⟩
  refine ⟨D.pull hs ?_⟩
  intro n
  filter_upwards [hF n] with x hx
  simp only [hx, P, B, split_matrix]

end IET.Mass
end
