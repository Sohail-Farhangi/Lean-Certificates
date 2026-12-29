module

public import RankOne.Gram
public import RankOne.Total
public import RankOne.Extension

/-!
# The unitary equivalence and the orbit basis

The isometry obtained from the Gram matrices has closed range. Totality
on the circle gives surjectivity. Intertwining holds on the generating
family and hence everywhere. Pulling back the Fourier basis proves the
orbit formulation for the very same Koopman operator.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate symmDiff

namespace Recipe.Realization
variable {R : Recipe} (S : R.Realization)

theorem equivalence : ∃ J : meanZero S.μ ≃ₗᵢ[ℂ] K,
    ∀ k (f : meanZero S.μ), J (S.action k f) = mode k (J f) := by
  let u := fun p : ℕ × ℤ ↦ S.family p.1 p.2
  let v := fun p : ℕ × ℤ ↦ mode p.2 (R.target p.1)
  obtain ⟨I,hI⟩ := extend_gram u v S.family_dense (fun i j ↦ S.gram _ _ _ _)
  have hs : Function.Surjective I := by
    apply (LinearMap.range_eq_top (f:=I.toLinearMap)).mp
    apply R.target_dense
    · exact I.isometry.isClosedEmbedding.isClosed_range
    · exact fun s k ↦ ⟨u (s,k),hI (s,k)⟩
  let J := LinearIsometryEquiv.ofSurjective I hs
  have hj (s : ℕ) (k : ℤ) : J (S.family s k) = mode k (R.target s) := hI (s,k)
  refine ⟨J,fun k ↦ ?_⟩
  let A := I.toContinuousLinearMap.comp (S.action k).toLinearIsometry.toContinuousLinearMap
  let B := (mode k).toContinuousLinearMap.comp I.toContinuousLinearMap
  have he : A = B := by
    apply agree_on_family u S.family_dense
    rintro ⟨s,i⟩
    change J (S.action k (S.family s i)) = mode k (J (S.family s i))
    rw [S.action_family,hj,hj,mode_add]
  intro f
  exact DFunLike.congr_fun he f

/-- The inverse image of the constant Fourier function is a bilateral
wandering vector whose translates form a Hilbert basis. -/
theorem orbit_basis (J : meanZero S.μ ≃ₗᵢ[ℂ] K)
    (hJ : ∀ k (f : meanZero S.μ), J (S.action k f) = mode k (J f)) :
    ∃ (f : meanZero S.μ) (b : HilbertBasis ℤ ℂ (meanZero S.μ)),
      ∀ k : ℤ, (S.action 1 ^ k) f = b k := by
  let b : HilbertBasis ℤ ℂ (meanZero S.μ) :=
    .ofRepr (J.trans (@fourierBasis 1 _).repr)
  refine ⟨J.symm (@fourierBasis 1 _ 0),b,fun k ↦ ?_⟩
  apply J.injective
  rw [S.action_zpow,hJ,J.apply_symm_apply,mode_fourier]
  change _ = J (J.symm (@fourierBasis 1 _ k))
  rw [J.apply_symm_apply]

end Recipe.Realization
end RankOne
