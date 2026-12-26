module
public import IET.Rajchman
public import IET.Hilbert
public import IET.Haar

/-! # Passing from positive time to the spectral conclusions of Theorem A -/

@[expose] public section

open Filter MeasureTheory Set Mixing TopologicalSpace
open scoped Mixing Topology InnerProductSpace

namespace IET

abbrev Time := Multiplicative ℤ
instance timeCountable : Countable Time := Multiplicative.ofAdd.surjective.countable
abbrev Frequency := DiscreteDual Time

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : H ≃ₗᵢ[ℂ] H)

noncomputable abbrev action : Time →* (H ≃ₗᵢ[ℂ] H) := zpowersHom _ U

omit [CompleteSpace H] in
theorem action_nat (n : ℕ) (y : H) :
    action U (Multiplicative.ofAdd (n : ℤ)) y = (U.toLinearIsometry ^ n) y := by
  rw [action, zpowersHom_apply]
  change (U ^ (n : ℤ)) y = _
  rw [zpow_natCast]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    exact congrArg U ih

omit [CompleteSpace H] in
theorem no_rajchman_of_noDecay (h : NoDecay U.toLinearIsometry)
    (y : H) (hy : Tendsto (fun g => ⟪y, action U g y⟫_ℂ) cofinite (𝓝 0)) : y = 0 := by
  have hi : Function.Injective (fun n : ℕ => Multiplicative.ofAdd (n : ℤ)) :=
    Multiplicative.ofAdd.injective.comp Int.ofNat_injective
  apply h
  refine (hy.comp (Nat.cofinite_eq_atTop ▸ hi.tendsto_cofinite :
    Tendsto (fun n : ℕ => Multiplicative.ofAdd (n : ℤ)) atTop cofinite)).congr'
      (.of_forall fun n => ?_)
  exact congrArg (inner ℂ y) (action_nat U n y)

theorem vector_singular (h : NoDecay U.toLinearIsometry) (y : H)
    {ν : Measure Frequency} [IsFiniteMeasure ν] (hν : Rajchman ν) :
    dualVectorSpectralMeasure (action U) y ⟂ₘ ν :=
  singular_of_no_rajchman_vector _ (no_rajchman_of_noDecay U h) y hν

variable [SeparableSpace H]

theorem maximal_singular (h : NoDecay U.toLinearIsometry)
    {μ ν : Measure Frequency} (hμ : μ ∈ maximalSpectralType (action U))
    [IsFiniteMeasure ν] (hν : Rajchman ν) : μ ⟂ₘ ν :=
  maximal_singular_of_no_rajchman_vector _ (no_rajchman_of_noDecay U h) hμ hν

theorem purely_singular (h : NoDecay U.toLinearIsometry)
    {μ : Measure Frequency} (hμ : μ ∈ maximalSpectralType (action U))
    (ν : Measure Frequency) [IsFiniteMeasure ν] [ν.IsMulLeftInvariant] : μ ⟂ₘ ν :=
  maximal_singular U h hμ (haar_rajchman ν)

theorem disjoint_mixing (h : NoDecay U.toLinearIsometry)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [SeparableSpace K] (V : Time →* (K ≃ₗᵢ[ℂ] K)) (hv : IsStronglyMixing V) :
    SpectrallyDisjoint (action U) V := by
  apply (spectrallyDisjoint_iff_maximalSpectralTypes_mutuallySingular _ _).mpr
  intro μ hμ ν hν
  let _ : IsFiniteMeasure ν := hν.1
  exact maximal_singular U h hμ ((theorem6_1_iii V).mp hv ν hν)

end IET
