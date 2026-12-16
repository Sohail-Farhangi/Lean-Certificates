module
public import Katznelson.SwitchEligible

/-! Common denominators, an arbitrary family of spectral bounds, and a fee budget chosen before the high-dimensional map. -/
@[expose] public section
noncomputable section
namespace Katznelson.Switches
open Finset Palette Probes Spin FiniteRotation
open scoped Real ComplexConjugate

variable {I : Type} [Fintype I]
theorem denominator (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ J : ℕ, B < J ∧ 6 ≤ J ∧ π ≤ J ∧ 1/(J:ℝ) ≤ δ := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (max (max (B:ℝ) 6) (max π (1/δ)))
  rw [max_lt_iff,max_lt_iff,max_lt_iff] at hJ
  have hb : B < J := by exact_mod_cast hJ.1.1
  have : 0 < J := by omega
  exact ⟨J,hb,by exact_mod_cast hJ.1.2.le,hJ.2.1.le,
    (div_le_iff₀ (by positivity : (0:ℝ) < J)).mpr (by
      rw [mul_comm]; exact ((div_lt_iff₀ hδ).mp hJ.2.2).le)⟩

theorem accuracy [Nonempty I] (β : I → ℝ) (h : ∀ i, 0 < β i) :
    ∃ T : ℕ, 0 < T ∧ ∀ i, 1/(T:ℝ) ≤ β i := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ β univ_nonempty
  obtain ⟨T,hT,_,_,ht⟩ := denominator 0 (h i)
  exact ⟨T,hT,fun j => ht.trans (hi j (mem_univ _))⟩

theorem allot (B : I → ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ ν : ℝ, 0 < ν ∧ 2*π*ν ≤ η ∧ ∀ i, 2*π*(B i*ν) ≤ η := by
  let M := ∑ i, B i
  let ν := η / (2*π*((M:ℝ)+1))
  have hv : 0 < ν := by unfold ν; positivity
  have he : 2*π*(((M:ℝ)+1)*ν) = η := by
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity : 2*π*((M:ℝ)+1) ≠ 0)]
  refine ⟨ν,hv,?_,?_⟩
  · apply le_trans _ he.le
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hv.le (by simp)) (by positivity)
  intro i
  have hm : B i ≤ M := single_le_sum (f:=B) (fun _ _ => Nat.zero_le _) (mem_univ i)
  apply le_trans _ he.le
  have hu : (B i:ℝ) ≤ M := by exact_mod_cast hm
  gcongr
  linarith

theorem factor {η : ℝ} (h : 0 < η) (z : ℝ) :
    ∃ A : ℕ, 0 < A ∧ z ≤ η*A := by
  obtain ⟨A,hA⟩ := exists_nat_gt (max 0 (z/η))
  rw [max_lt_iff] at hA
  exact ⟨A,by exact_mod_cast hA.1,by rw [mul_comm]; exact ((div_lt_iff₀ h).mp hA.2).le⟩

end Katznelson.Switches
end
