module

public import PCoeff.LiftsNear
public import PCoeff.ClosePairs

/-! # The close-pair condition for projective branches -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {P : Law ι} {Q : Law κ} {y : ι → Space d} {t : κ → ℝ} {r s R A J τ : ℝ}


variable {C S b : ℝ} {c : Space d} {D : ι → ι → ℝ}

structure Branch (y : ι → Space d) (c : Space d) (D : ι → ι → ℝ)
    (C S b : ℝ) where
  mat : Space d →ₗ[ℝ] Space d
  pts : ι → Space d
  scale : ι → ℝ
  volume : MeasurePreserving mat MeasureTheory.volume MeasureTheory.volume
  bound : ∀ x, ‖mat x‖ ≤ C*S*‖x‖
  thin : ‖mat c‖ ≤ C*S*b
  map : ∀ i, mat (y i) = -(scale i • pts i)
  size : ∀ i, scale i ∈ Set.Icc (S/C) (C*S)
  near : ∀ i j, D i j ≠ 0 → ‖pts i-pts j‖ ≤ b

def tubeFactor (d : ℕ) (C R : ℝ) := tubeCost d (2*C^2) (errors C) (C*R)

omit [Fintype ι] in
theorem Branch.tubes (M : Branch y c D C S b) (hd : 1 ≤ d)
    (hC : 0 < C) (hS : 0 < S) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (hR : 0 ≤ R) (hr : r ≤ b) (h : ∀ i, ‖c‖ + ‖y i‖ + 2*r + 1 ≤ R)
    (hu : ∀ i j, D i j ∈ Set.Icc (0:ℝ) 1) (hs : ∀ i j, D i j = D j i) :
    Tubes D y c R (tubeFactor d C R * S^d*b^(d-1)) r := by
  refine ⟨hu,hs,h,?_⟩
  intro z
  have hE : 0 ≤ errors C := by unfold errors; positivity
  by_cases hz : ‖z‖ ≤ R
  · have hx : ‖M.mat z‖ ≤ C*R*S :=
      (M.bound z).trans ((mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ C*S)).trans_eq
        (by ring))
    obtain ⟨E,hm,hf,hv,he⟩ := tube_cover hd hb hS
      (by positivity : 0 ≤ 2*C^2) hE (mul_nonneg hC.le hR) M.volume z hx
    refine ⟨E,hm,hf,hv,?_⟩
    intro i j z' a a' hij ha ha' hi hj
    have h₁ := scale_mem hS hC ha (M.size i)
    have h₂ := scale_mem hS hC ha' (M.size j)
    exact he z' _ (scale_quot hS hC h₁ h₂) (compare_lifts hS hC h₁ h₂
      (lift_near hS hC hr M.bound M.thin (M.map i) ha.1 hi)
      (lift_near hS hC hr M.bound M.thin (M.map j) ha'.1 hj) (M.near i j hij))
  have h₀ := hb.1
  refine ⟨∅,MeasurableSet.empty,by simp,?_,?_⟩
  · rw [measureReal_empty]
    unfold tubeFactor tubeCost
    positivity
  intro i j z' a a' _ ha _ hi _
  exact (hz (by linarith [tubes_norm ha.1 hi,h i])).elim

end Radial

end PMix.Fixed
