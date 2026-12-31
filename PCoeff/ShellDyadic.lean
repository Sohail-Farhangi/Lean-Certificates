module

public import PCoeff.JointMeasure

/-! # The unique representative of each positive dyadic orbit -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Shell
open Radial Sector MeasureTheory.Measure Module
open scoped Matrix Classical
variable {k : ℕ} {s t : ℝ} {x y : Space k}
  {G F : Set (Space k × Space k)} {P Q : Space k × Space k → ℝ}
  {L M : Space k →ₗ[ℝ] ℝ} {H : Space k →ₗ[ℝ] Space k}
  {U V X Y : Set (Space k)} {m : ℝ}


theorem choose (hs : 0 < s) : ∃ n : ℤ, 2^n * s ∈ Ioc (1:ℝ) 2 := by
  obtain ⟨n,hl,hu⟩ := exists_mem_Ioc_zpow hs (by norm_num : (1:ℝ) < 2)
  refine ⟨-n,?_⟩
  rw [zpow_neg,mem_Ioc,lt_inv_mul_iff₀ (by positivity : (0:ℝ)<2^n),
    inv_mul_le_iff₀ (by positivity : (0:ℝ)<2^n),mul_one,← zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0)]
  exact ⟨hl,hu⟩

theorem unique {a b : ℤ} (hs : 0 < s)
    (ha : 2^a * s ∈ Ioc (1:ℝ) 2) (hb : 2^b * s ∈ Ioc (1:ℝ) 2) :
    a = b := by
  have h : StrictMono (fun i : ℤ ↦ 2^i * s) :=
    fun i j hij ↦ mul_lt_mul_of_pos_right
      (zpow_lt_zpow_right₀ (by norm_num : (1:ℝ) < 2) hij) hs
  have h₁ (i j : ℤ) (hi : 1 < 2^i * s) (hj : 2^j * s ≤ 2) : j ≤ i := by
    have he : 2^j * s < 2^(i+1) * s := by
      rw [zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0)]
      linarith
    have hh := h.lt_iff_lt.mp he
    omega
  exact le_antisymm (h₁ b a hb.1 ha.2) (h₁ a b ha.1 hb.2)

end Shell
end PMix.Fixed
