module

public import PCoeff.HingeSeed

/-! # The suspension data after scaling the remaining directions -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

open Radial
variable {u δ : ℝ}


structure Narrow (p : Rows (Fin k)) (i j w : Fin k) (z : Fin k → ℝ) (s d : ℝ) : Prop where
  inside : z ∈ interior (cone p)
  sign : 0 < ∑ m, z m
  cap : total p z < 1 / 2
  floor : d < z i
  short : |z j| ≤ s
  rest : ∀ m, m ≠ i → m ≠ j → m ≠ w → height p z m ≤ s

theorem Fan.shrink (L : Fan p i j w) (hu : 0 < d) (hs : s ∈ Ioc (0:ℝ) 1)
    (hz : z ∈ nursery p i j w d) : Narrow p i j w (pinch i w s z) s d := by
  obtain ⟨hz,hi,hw,h₀,h₁,h₂,h₃,h₄⟩ := hz
  have hp := hs.1
  have hn := sub_nonneg.mpr hs.2
  have he := in_cone L.toLoop (hu.trans hi).le hw.le
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [pinch_eq]
    exact inside_plus (inside_smul hz hp) (cone_smul he hn)
  · rw [pinch_eq]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,sum_select L.ne]
    exact add_pos_of_pos_of_nonneg (mul_pos hp h₁) (mul_nonneg hn h₀.le)
  · rw [pinch_eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    linarith only [mul_lt_mul_of_pos_left h₃ hp,mul_le_mul_of_nonneg_left h₄.le hn]
  · simpa [pinch_at] using hi
  · rw [pinch_at,ite_eq_right (by simp [L.apart.1.symm,L.apart.2.symm]),
      abs_mul,abs_of_pos hp]
    exact mul_le_of_le_one_right hp.le h₂.le
  intro m hm hj hn'
  change row p _ _ ≤ _
  rw [pinch_eq,map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul]
  change s * height p z m + (1-s)*height p _ m ≤ _
  rw [L.idle hm hj hn',mul_zero,add_zero]
  exact mul_le_of_le_one_right hp.le
    ((height_le (interior_subset hz) m).trans (by linarith))

end Hinge

end Prism
end PMix.Fixed
