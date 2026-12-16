module
public import Katznelson.Stage

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

open scoped RealInnerProductSpace
open Submodule Module

variable {n d : ℕ} {Y : Type} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]

/-- Projection trace computed by summing Parseval in two orders. -/
theorem axes_trace (K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ∑ i, ‖K.orthogonalProjectionOnto (EuclideanSpace.basisFun (Fin n) ℝ i)‖ ^ 2 =
      (finrank ℝ K : ℝ) := by
  let b := stdOrthonormalBasis ℝ K
  let a := EuclideanSpace.basisFun (Fin n) ℝ
  calc
    _ = ∑ i, ∑ j, ‖inner ℝ (b j) (K.orthogonalProjectionOnto (a i))‖ ^ 2 :=
      sum_congr rfl (fun i _ => (b.sum_sq_norm_inner_right _).symm)
    _ = ∑ j, ∑ i, ‖inner ℝ (b j : EuclideanSpace ℝ (Fin n)) (a i)‖ ^ 2 := by
      simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
      rw [sum_comm]
    _ = ∑ _j : Fin (finrank ℝ K), (1:ℝ) := by
      apply sum_congr rfl
      intro j _
      rw [a.sum_sq_norm_inner_left,Submodule.norm_coe,b.orthonormal.1 j,one_pow]
    _ = _ := by simp

theorem axis_kernel_strict (F : (Fin n → ℝ) →ₗ[ℝ] Y)
    (hd : finrank ℝ Y ≤ d) {ν : ℝ} (hν : 0 < ν) (hn : (d:ℝ) < (n:ℝ)*ν^2) :
    ∃ i : Fin n, ∃ u : Fin n → ℝ, F u = 0 ∧
      ∀ j, |u j - (lead (some i) j : ℝ)| < ν := by
  let E := EuclideanSpace ℝ (Fin n)
  let G : E →ₗ[ℝ] Y := F.comp (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
  let K := (LinearMap.ker G)ᗮ
  have hb : finrank ℝ K ≤ d := by
    have hr := (LinearMap.range G).finrank_le.trans hd
    have hs := G.finrank_range_add_finrank_ker
    have hh := (LinearMap.ker G).finrank_add_finrank_orthogonal
    unfold K
    omega
  let a := EuclideanSpace.basisFun (Fin n) ℝ
  have h : ∃ i, ‖K.orthogonalProjectionOnto (a i)‖ ^ 2 < ν ^ 2 := by
    by_contra! hh
    have he := sum_le_sum (s := univ) (fun i _ => hh i)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    have ha : (finrank ℝ K:ℝ) ≤ d := by exact_mod_cast hb
    exact hn.not_ge (he.trans ((axes_trace K).le.trans ha))
  obtain ⟨i,hi⟩ := h
  refine ⟨i, (a i - K.starProjection (a i)).ofLp, ?_,?_⟩
  · change a i - K.starProjection (a i) ∈ LinearMap.ker G
    simp [K]
  intro j
  have he : (a i).ofLp j = (lead (some i) j : ℝ) := by
    simp [a,EuclideanSpace.basisFun_apply,EuclideanSpace.single,lead,eq_comm]
  have hu := PiLp.norm_apply_le (K.starProjection (a i)) j
  rw [Submodule.starProjection_apply,Submodule.norm_coe,Real.norm_eq_abs] at hu
  rw [← he,PiLp.sub_apply,sub_right_comm,sub_self,zero_sub,abs_neg]
  exact hu.trans_lt (by nlinarith [norm_nonneg (K.orthogonalProjectionOnto (a i))])

theorem axis_kernel (F : (Fin n → ℝ) →ₗ[ℝ] Y)
    (hd : finrank ℝ Y ≤ d) {ν : ℝ} (hν : 0 < ν) (hn : (d:ℝ) < (n:ℝ)*ν^2) :
    ∃ i : Fin n, ∃ u : Fin n → ℝ, F u = 0 ∧
      ∀ j, |u j - (lead (some i) j : ℝ)| ≤ ν := by
  obtain ⟨i,u,hu,he⟩ := axis_kernel_strict F hd hν hn
  exact ⟨i,u,hu,fun j => (he j).le⟩

end Katznelson.FiniteRotation
end
