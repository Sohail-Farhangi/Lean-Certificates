module
public import Katznelson.MatchHaar

/-! Normalized real lines through a pure quaternion. Two distinct parameters cannot put the same point on the transverse part of a wall. -/
@[expose] public section
noncomputable section
namespace Katznelson.Pairing
open Finset MeasureTheory Spacer
open scoped ENNReal Quaternion

variable (u : ℍ) (φ : ℍ →ₗ[ℝ] ℝ)

theorem tilt_ne (hu : u.re = 0) (n : ℕ) : 1 + (n:ℝ) • u ≠ (0:ℍ) := by
  intro h
  have a := congrArg (fun p : ℍ => p.re) h
  simp [hu] at a

def tilt (hu : u.re = 0) (n : ℕ) : Spin :=
  ⟨‖1 + (n:ℝ) • u‖⁻¹ • (1 + (n:ℝ) • u),by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (tilt_ne u hu n))⟩

def edge (u : ℍ) (φ : ℍ →ₗ[ℝ] ℝ) :=
  {x : Spin | φ x.val = 0 ∧ φ (u*x.val) ≠ 0}

theorem edge_meas : MeasurableSet (edge u φ) := by
  have h := φ.continuous_of_finiteDimensional
  exact (isClosed_eq (h.comp continuous_subtype_val) continuous_const).measurableSet.inter
    (isClosed_eq (h.comp (continuous_const.mul continuous_subtype_val)) continuous_const).measurableSet.compl

theorem edge_step (hu : u.re = 0) (hs : u*u = -1) (n : ℕ) (x : Spin)
    (hx : tilt u hu n * x ∈ edge u φ) : φ x.val + n * φ (u*x.val) = 0 ∧ φ (u*x.val) ≠ 0 := by
  let c := ‖1 + (n:ℝ) • u‖⁻¹
  have hc : c ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (tilt_ne u hu n))
  change φ ((c • (1 + (n:ℝ) • u))*x.val) = 0 ∧
    φ (u*((c • (1 + (n:ℝ) • u))*x.val)) ≠ 0 at hx
  rw [smul_mul_assoc,add_mul,one_mul,smul_mul_assoc,map_smul,map_add,map_smul,
    smul_eq_mul,smul_eq_mul,mul_eq_zero] at hx
  have he := hx.1.resolve_left hc
  refine ⟨he,fun h => hx.2 ?_⟩
  rw [h,mul_zero,add_zero] at he
  rw [mul_smul_comm,mul_add,mul_smul_comm,← mul_assoc u u,hs,neg_one_mul,
    map_smul,map_add,map_smul,map_neg,h,he]
  simp


theorem edge_null (hu : u.re = 0) (hs : u*u = -1) : law (edge u φ) = 0 := by
  by_contra he
  have hp : 0 < law.real (edge u φ) := ENNReal.toReal_pos he (by finiteness)
  obtain ⟨N,hN⟩ := exists_nat_gt (1/law.real (edge u φ))
  let E := fun n => (fun x => tilt u hu n * x) ⁻¹' edge u φ
  have hd : (↑(range N) : Set ℕ).PairwiseDisjoint E := by
    rw [Set.pairwiseDisjoint_iff]
    rintro m _ n _ ⟨x,hx,hy⟩
    obtain ⟨hm,hnz⟩ := edge_step u φ hu hs m x hx
    obtain ⟨hn,_⟩ := edge_step u φ hu hs n x hy
    exact_mod_cast mul_right_cancel₀ hnz (add_left_cancel (hm.trans hn.symm))
  have hm (n : ℕ) : MeasurableSet (E n) :=
    (edge_meas u φ).preimage (measurePreserving_mul_left law _).measurable
  have hμ (n : ℕ) : law.real (E n) = law.real (edge u φ) :=
    congrArg ENNReal.toReal ((measurePreserving_mul_left law (tilt u hu n)).measure_preimage
      (edge_meas u φ).nullMeasurableSet)
  have hb : law.real (⋃ n ∈ range N, E n) ≤ 1 := by simp
  rw [measureReal_biUnion_finset hd (fun n _ => hm n)] at hb
  simp only [hμ,sum_const,card_range,nsmul_eq_mul] at hb
  exact (not_lt.mpr hb) ((div_lt_iff₀ hp).mp hN)

end Katznelson.Pairing
end
