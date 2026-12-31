module

public import PCoeff.TorusApprox
public import PCoeff.TorusRoom

/-! # A single approximation budget works at every scale -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Torus
open PMix.Rauzy PMix.Fixed.Order Suspend PMix.Fixed.Clock Edge Matrix Finset
open scoped Matrix Classical
variable {k m n N : ℕ} {p : Rows (Fin k)} {a b i : Fin k} {A : List (Fin k)}
  {x y z v : Fin k → ℝ} {r s t : ℝ} {u w : List (Fin k)}

variable (h : Axis p a b A A)


theorem budget {δ r : ℝ} (hd : 0 < δ) (hr : r < 1) :
    ∃ N : ℕ, 0 < N ∧ (4:ℝ) ≤ N * ((1-r)*δ) := by
  have hh := mul_pos (sub_pos.mpr hr) hd
  obtain ⟨N,hN⟩ := exists_nat_gt (4/((1-r)*δ))
  rw [div_lt_iff₀ hh] at hN
  refine ⟨N,Nat.pos_of_ne_zero fun h ↦ ?_,hN.le⟩
  norm_num [h] at hN

include h

theorem near {δ : ℝ} (hx : ∀ i, 0 < x i) (ht : ∑ i, x i = t)
    (hd : ∀ i, δ*t ≤ x i) (hr : r < 1)
    (hn : 0 < N) (hb : (4:ℝ) ≤ N * ((1-r)*δ)) :
    ∃ m n : ℕ, 0 < m+n ∧ m+n ≤ N ∧
      ∀ i, 2*|gap a b A m n x| ≤ (1-r)*x i := by
  obtain ⟨m,n,hl,hk,he⟩ := approx (period_pos hx A b) (period_pos hx A a) hn
  refine ⟨m,n,hl,hk,fun i ↦ ?_⟩
  rw [full h] at ht
  have ht' : 0 < t := ht ▸ add_pos (period_pos hx A a) (hx b)
  have hp : period A b x + period A a x ≤ 2*t := by
    unfold period at ht ⊢
    linarith only [hx a,hx b,ht]
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have h' : (1-r)*(δ*t) ≤ (1-r)*x i :=
    mul_le_mul_of_nonneg_left (hd i) (sub_nonneg.mpr hr.le)
  linarith only [hp,mul_le_mul_of_nonneg_right hb ht'.le,
    mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg N)]

end Torus

end PMix.Fixed
