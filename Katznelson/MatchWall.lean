module
public import Katznelson.MatchTilt

/-! Haar gives no mass to any nontrivial real linear equation on the unit quaternions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Pairing
open Finset MeasureTheory Spacer
open scoped ENNReal Quaternion

def east : ℍ := ⟨0,1,0,0⟩
def north : ℍ := ⟨0,0,0,1⟩

theorem basis (y : ℍ) :
    y.re • (1:ℍ) + y.imI • east + y.imJ • J + y.imK • north = y := by
  ext <;> simp [east,J,north]

theorem spans (φ : ℍ →ₗ[ℝ] ℝ) {x : Spin} (hx : φ x.val = 0)
    (ha : φ (east*x.val) = 0) (hb : φ (J*x.val) = 0) (hc : φ (north*x.val) = 0)
    (y : ℍ) : φ y = 0 := by
  have h : x.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  let z := y * x.val⁻¹
  have hz : z*x.val = y := by simp [z,h]
  rw [← hz,← basis z,add_mul,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,
    smul_mul_assoc,smul_mul_assoc,one_mul]
  simp only [map_add,map_smul,hx,ha,hb,hc,smul_zero,add_zero]

theorem flat_null (φ : ℍ →ₗ[ℝ] ℝ) (h : ∃ y, φ y ≠ 0) :
    law {x : Spin | φ x.val = 0} = 0 := by
  obtain ⟨y,hy⟩ := h
  have he : law (edge east φ) = 0 := edge_null _ _ rfl (by ext <;> norm_num [east])
  have hj : law (edge J φ) = 0 := edge_null _ _ rfl (by ext <;> norm_num [J])
  have hn : law (edge north φ) = 0 := edge_null _ _ rfl (by ext <;> norm_num [north])
  refine measure_mono_null ?_ (measure_union_null he (measure_union_null hj hn))
  intro x hx
  by_cases ha : φ (east*x.val) = 0
  · by_cases hb : φ (J*x.val) = 0
    · exact Or.inr (Or.inr ⟨hx,fun hc => hy (spans φ hx ha hb hc y)⟩)
    exact Or.inr (Or.inl ⟨hx,hb⟩)
  exact Or.inl ⟨hx,ha⟩

end Katznelson.Pairing
end
