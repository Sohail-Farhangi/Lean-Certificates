module

public import RankOne.Total
public import Mathlib.Dynamics.Ergodic.Ergodic

/-!
# Invariant functions are constant

A fixed mean-zero vector is orthogonal to all the differences. Totality
forces it to vanish. Applying this to centered indicators proves
ergodicity for the shift.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate symmDiff

namespace Recipe.Realization
variable {R : Recipe} (S : R.Realization)

lemma fixed_zero {g : Hilb S.μ} (hm : g ∈ meanZero S.μ) (he : S.U 1 g = g) :
    g = 0 := by
  apply S.total hm
  intro s k
  rw [delta,map_sub,inner_sub_left,← U_add,add_comm k 1,S.U_add 1 k,sub_eq_zero]
  simpa only [he] using ((S.U 1).inner_map_map (S.U k (S.vec s)) g).symm

lemma fixed_constant {g : Hilb S.μ} (he : S.U 1 g = g) :
    g = ⟪ones S.μ,g⟫_ℂ • ones S.μ := by
  have ho : ⟪ones S.μ,ones S.μ⟫_ℂ = 1 := by
    rw [ones,ind_ind,Set.inter_self,probReal_univ,Complex.ofReal_one]
  apply sub_eq_zero.mp
  apply S.fixed_zero
  · rw [mem_zero,inner_sub_right,inner_smul_right,ho,mul_one,sub_self]
  · rw [map_sub,map_smul,S.U_ones,he]

theorem ergodic : Ergodic move S.μ := by
  refine Ergodic.of_preimage_eq (show MeasurePreserving move S.μ S.μ from S.pres 1) ?_
  intro A ha hi
  have e : shift (-1) ⁻¹' A = A := by
    ext x
    have h : shift (-1) x ∈ move ⁻¹' A ↔ shift (-1) x ∈ A := by rw [hi]
    change shift 1 (shift (-1) x) ∈ A ↔ shift (-1) x ∈ A at h
    rw [shift_right] at h
    exact h.symm
  let c := ⟪ones S.μ,ind S.μ ha⟫_ℂ
  have he : S.U 1 (ind S.μ ha) = ind S.μ ha := by
    rw [U_ind]
    exact ind_congr _ e
  have h : ∀ᵐ x ∂S.μ, A.indicator (fun _ ↦ (1:ℂ)) x = c := by
    have hv := ind_ae S.μ ha
    rw [S.fixed_constant he] at hv
    filter_upwards [hv,Lp.coeFn_smul c (ones S.μ),ones_ae S.μ] with x hx h1 h2
    change (c • ones S.μ : Hilb S.μ) x = _ at hx
    rw [← hx,h1,Pi.smul_apply,h2,smul_eq_mul,mul_one]
  rw [eventuallyEmptyOrUniv_iff]
  by_cases hc : c = 0
  · right
    filter_upwards [h] with x hx
    intro ha
    rw [Set.indicator_of_mem ha,hc] at hx
    exact one_ne_zero hx
  · left
    filter_upwards [h] with x hx
    by_contra ha
    rw [Set.indicator_of_notMem ha] at hx
    exact hc hx.symm

end Recipe.Realization
end RankOne
