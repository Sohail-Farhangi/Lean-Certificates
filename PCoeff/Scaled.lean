module

public import PCoeff.Branch
public import PCoeff.Box

/-! # Stability of the projective estimate under radial sampling -/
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


variable {c : Space d} {D : ι → ι → ℝ} {C S b H U : ℝ} {m : ℕ}

def Branch.scaled (M : Branch y c D C S b) (hC : 0 < C) (hS : 0 < S)
    (l : Fin m) :
    Branch (thicken y (@time m)) (time l • c) (fun i j ↦ D i.1 j.1) (2*C) S b where
  mat := M.mat
  pts i := M.pts i.1
  scale i := time i.2 * M.scale i.1
  volume := M.volume
  bound x := (M.bound x).trans (by
    have h := norm_nonneg x
    nlinarith only [mul_nonneg (mul_pos hC hS).le h])
  thin := by
    have hl := time_mem l
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hl.1)]
    exact (mul_le_mul hl.2 M.thin (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  map i := by rw [thicken,map_smul,M.map,smul_neg,smul_smul]
  size i := by
    have ht := time_mem i.2
    have hs := M.size i.1
    have hp := (div_pos hS hC).le.trans hs.1
    exact ⟨(div_le_div_of_nonneg_left hS.le hC (by linarith : C ≤ 2*C)).trans
      (hs.1.trans (le_mul_of_one_le_left hp ht.1)),
      (mul_le_mul ht.2 hs.2 hp (by norm_num)).trans_eq (by ring)⟩
  near i j h := M.near _ _ h

end Radial

end PMix.Fixed
