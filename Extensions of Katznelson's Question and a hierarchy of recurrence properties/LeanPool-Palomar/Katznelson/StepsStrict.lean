module
public import Katznelson.ShearMiss

@[expose] public section
noncomputable section
namespace Katznelson.Steps
open Function Set Filter Topology

theorem strict (s : ℕ) : {D | PointTest (s+1) D} ⊂ {D | PointTest s D} := by
  refine ⟨fun D h M hm => h M ?_,fun h => ?_⟩
  · rw [Subgroup.lowerCentralSeries_succ,hm]
    simp
  exact Skew.impossible s _ (h (band_passes s irrational_sqrt_two))

theorem band_eq (k : ℕ) (α : ℝ) :
    band k α = {n : ℕ | 0 < n ∧ Int.fract ((n:ℝ)^k*α) ∈ Icc (1/4:ℝ) (3/4)} := by
  ext n
  let t := (n:ℝ)^k*α
  have zero (m : ℤ) : (↑(m:ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).mpr ⟨m,by simp⟩
  have he : (↑t : UnitAddCircle) = ↑(Int.fract t) := by
    rw [Int.fract,AddCircle.coe_sub,zero,sub_zero]
  change 0 < n ∧ 1/4 ≤ ‖(↑t : UnitAddCircle)‖ ↔ 0 < n ∧ Int.fract t ∈ Icc (1/4:ℝ) (3/4)
  rw [he,mem_Icc]
  have h0 := Int.fract_nonneg t
  have h1 := Int.fract_lt_one t
  by_cases ha : Int.fract t ≤ 1/2
  · rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
      (by rw [abs_of_nonneg h0,abs_one]; exact ha),abs_of_nonneg h0]
    exact and_congr_right' (and_iff_left (by linarith : Int.fract t ≤ 3/4)).symm
  have hj : (↑(Int.fract t) : UnitAddCircle) = ↑(Int.fract t-1) := by
    have hz : (↑(1:ℝ) : UnitAddCircle) = 0 := by simpa only [Int.cast_one] using zero 1
    rw [AddCircle.coe_sub,hz,sub_zero]
  rw [hj,(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
    (by rw [abs_one,abs_of_neg (by linarith)]; linarith),abs_of_neg (by linarith)]
  exact and_congr_right' (by constructor;intro;constructor <;> linarith;intro hh;linarith [hh.2])

end Katznelson.Steps
end
